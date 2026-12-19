-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.DecoderChannel
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.FilteredBounds
public import PassiveMemory.Proofs.GaussFilter
public import PassiveMemory.Proofs.Reference
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Window and commutator bounds for the operator Fourier transform -/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### Elementary facts on Heisenberg evolution and the filter -/

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution is continuous in time. -/
theorem cw_heis_continuous (H S : E →L[ℂ] E) : Continuous (heis H S) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hl : Continuous fun t : ℝ => ((t : ℂ) * Complex.I) • H :=
    (Complex.continuous_ofReal.mul continuous_const).smul continuous_const
  have hr : Continuous fun t : ℝ => (-((t : ℂ) * Complex.I)) • H :=
    (Complex.continuous_ofReal.mul continuous_const).neg.smul continuous_const
  exact ((NormedSpace.exp_continuous.comp hl).mul continuous_const).mul
    (NormedSpace.exp_continuous.comp hr)

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution is linear in the evolved operator. -/
theorem cw_heis_smul (H S : E →L[ℂ] E) (c : ℂ) (t : ℝ) : heis H (c • S) t = c • heis H S t := by
  unfold heis
  rw [mul_smul_comm, smul_mul_assoc]

omit [FiniteDimensional ℂ E] in
/-- For a self-adjoint generator, the adjoint of an evolved operator is the evolved adjoint. -/
theorem cw_star_heis {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (S : E →L[ℂ] E) (t : ℝ) :
    star (heis H S t) = heis H (star S) t := by
  have h1 : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal]
  unfold heis
  simp only [star_mul, NormedSpace.star_exp, star_smul, hH.star_eq, star_neg, h1, neg_neg,
    mul_assoc]

omit [FiniteDimensional ℂ E] in
/-- A bandwidth condition is preserved under scalar multiples. -/
theorem cw_band_smul {H₀ A : E →L[ℂ] E} {B : ℝ} (h : HasBandwidth H₀ A B) (c : ℂ) :
    HasBandwidth H₀ (c • A) B := by
  intro t
  rw [mul_smul_comm, smul_mul_assoc, h t, smul_zero]

/-- The phase `e^{-iωt}` is continuous in `t`. -/
theorem cw_phase_continuous (ω : ℝ) :
    Continuous fun t : ℝ => Complex.exp (-((ω : ℂ) * t * Complex.I)) := by
  fun_prop

/-- The phase `e^{-iωt}` has modulus one. -/
theorem cw_phase_norm (ω t : ℝ) : ‖Complex.exp (-((ω : ℂ) * t * Complex.I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

omit [FiniteDimensional ℂ E] in
/-- The adjoint commutes with the Bochner integral of operators. -/
theorem cw_star_integral (G : ℝ → E →L[ℂ] E) : star (∫ t, G t) = ∫ t, star (G t) := by
  have h := (starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)).integral_comp_comm (μ := volume) G
  simpa only [starL'_apply] using h.symm

omit [FiniteDimensional ℂ E] in
/-- The adjoint of the operator Fourier transform is the transform of the adjoint with the
conjugate phase. -/
theorem cw_star_oft {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (β : ℝ) (A : E →L[ℂ] E) (ω : ℝ) :
    star (oft β H A ω) = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
      ∫ t : ℝ, (star (Complex.exp (-((ω : ℂ) * t * Complex.I))) * (ckgFilter β t : ℂ)) •
        heis H (star A) t := by
  have hr : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  unfold oft filtTransform
  rw [star_smul, cw_star_integral, star_inv₀, hr]
  congr 1
  refine congrArg _ (funext fun t => ?_)
  rw [star_smul, cw_star_heis hH, star_mul', hr]

omit [FiniteDimensional ℂ E] in
/-- The filtered integrand is integrable. -/
theorem cw_integrable {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (S : E →L[ℂ] E) {β : ℝ}
    (hβ : 0 < β) (e : ℝ → ℂ) (he : Continuous e) (he1 : ∀ t, ‖e t‖ = 1) :
    Integrable fun t : ℝ => (e t * (ckgFilter β t : ℂ)) • heis H S t := by
  have hf : ∀ t, 0 < ckgFilter β t := gaussFilter_pos β hβ
  have hfc : Continuous fun t => ckgFilter β t := gaussFilter_continuous β
  have hfi : Integrable fun t => ckgFilter β t := gaussFilter_integrable β hβ
  have hc : Continuous fun t : ℝ => (e t * (ckgFilter β t : ℂ)) • heis H S t :=
    (he.mul (Complex.continuous_ofReal.comp hfc)).smul (cw_heis_continuous H S)
  refine (hfi.mul_const ‖S‖).mono' hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_smul, norm_mul, he1, one_mul, Complex.norm_real, Real.norm_of_nonneg (hf t).le,
    norm_heis_eq hH]

/-- A linear image of a filtered transform is bounded by `(2π)^{-1/2} (a + b β) ∫ f` when the
linear image of the evolved operator is bounded by `a + b |t|`. -/
theorem cw_oft_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (Λ : (E →L[ℂ] E) →ₗ[ℂ] Y) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (S : E →L[ℂ] E)
    {β : ℝ} (hβ : 0 < β) (e : ℝ → ℂ) (he : Continuous e) (he1 : ∀ t, ‖e t‖ = 1) {a b : ℝ}
    (hb : 0 ≤ b) (hΛ : ∀ t, ‖Λ (heis H S t)‖ ≤ a + b * |t|) :
    ‖Λ (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
        ∫ t : ℝ, (e t * (ckgFilter β t : ℂ)) • heis H S t)‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * ((a + b * β) * ∫ t, ckgFilter β t) := by
  have hf : ∀ t, 0 < ckgFilter β t := gaussFilter_pos β hβ
  have hfi : Integrable fun t => ckgFilter β t := gaussFilter_integrable β hβ
  have hfa : Integrable fun t => |t| * ckgFilter β t := gaussFilter_abs_integrable β hβ
  have hmom : ∫ t, |t| * ckgFilter β t ≤ β * ∫ t, ckgFilter β t :=
    gaussFilter_abs_moment_le β hβ
  have hGi := cw_integrable hH S hβ e he he1
  have hcomm := (LinearMap.toContinuousLinearMap Λ).integral_comp_comm hGi
  simp only [LinearMap.coe_toContinuousLinearMap'] at hcomm
  have hnorm : ∀ t, ‖Λ ((e t * (ckgFilter β t : ℂ)) • heis H S t)‖ =
      ckgFilter β t * ‖Λ (heis H S t)‖ := by
    intro t
    rw [map_smul, norm_smul, norm_mul, he1, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (hf t).le]
  have hgi : Integrable fun t => a * ckgFilter β t + b * (|t| * ckgFilter β t) :=
    (hfi.const_mul a).add (hfa.const_mul b)
  have hle : ‖∫ t, Λ ((e t * (ckgFilter β t : ℂ)) • heis H S t)‖ ≤
      ∫ t, (a * ckgFilter β t + b * (|t| * ckgFilter β t)) := by
    refine norm_integral_le_of_norm_le hgi (ae_of_all _ fun t => ?_)
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left (hΛ t) (hf t).le).trans (le_of_eq (by ring))
  rw [integral_add (hfi.const_mul a) (hfa.const_mul b), integral_const_mul,
    integral_const_mul] at hle
  rw [map_smul, norm_smul, ← hcomm, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left (hle.trans ?_) (inv_nonneg.2 (Real.sqrt_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hmom hb]

/-! ### Bounds at a fixed time -/

/-- The window bound for the evolved operator at a fixed time, for any norm of `A`. -/
theorem cw_window_t (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hAband : HasBandwidth H₀ A B) (t j : ℝ) (hj : 0 ≤ j) :
    ‖(1 - specProj (H₀ + V) ((j + 3) * lam * n)) * heis (H₀ + V) A t *
        specProj (H₀ + V) (j * lam * n)‖ ≤ 2 * ‖A‖ * Real.exp (-(eta lam B) * n) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp [heis]
  have hpos : 0 < ‖A‖ := norm_pos_iff.2 hA
  set S : E →L[ℂ] E := ((‖A‖⁻¹ : ℝ) : ℂ) • A with hSdef
  have hAS : A = ((‖A‖ : ℝ) : ℂ) • S := by
    rw [hSdef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
      one_smul]
  have hSn : ‖S‖ = 1 := by
    rw [hSdef, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have key := lemma_5_1_a_proof H₀ V S hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband
    (cw_band_smul hAband _) hSn.le t j hj
  have heq : heis (H₀ + V) A t = ((‖A‖ : ℝ) : ℂ) • heis (H₀ + V) S t := by
    rw [← cw_heis_smul, ← hAS]
  rw [heq, mul_smul_comm, smul_mul_assoc, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
  have := mul_le_mul_of_nonneg_left key hpos.le
  linarith

/-- The commutator bound on `E ⊗ R` for the evolved operator at a fixed time, for any norm of
the evolved operator. -/
theorem cw_comm_t (H₀ V S₀ : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S₀ B) (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDS : (D * S₀.rTensor R - S₀.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (t j : ℝ) (hj₀ : 0 ≤ j) (hj : j ≤ 12) :
    ‖(D * (heis (H₀ + V) S₀ t).rTensor R - (heis (H₀ + V) S₀ t).rTensor R * D) *
        (specProj (H₀ + V) (j * lam * n)).rTensor R‖ ≤
      ‖S₀‖ * ((6 + 4 * ε * n * |t|) * Real.exp (-(eta lam B) * n)) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  rcases eq_or_ne S₀ 0 with rfl | hS₀
  · simp [heis]
    exact le_of_eq ContinuousLinearMap.opNorm_zero
  have hpos : 0 < ‖S₀‖ := norm_pos_iff.2 hS₀
  set S : E →L[ℂ] E := ((‖S₀‖⁻¹ : ℝ) : ℂ) • S₀ with hSdef
  have hSS : S₀ = ((‖S₀‖ : ℝ) : ℂ) • S := by
    rw [hSdef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
      one_smul]
  have hSn : ‖S‖ = 1 := by
    rw [hSdef, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
      inv_mul_cancel₀ hpos.ne']
  let φ := referenceLift (E := E) R
  have hφ : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hH₀' : IsSelfAdjoint (H₀.rTensor R) := hH₀.map φ
  have hV' : IsSelfAdjoint (V.rTensor R) := hV.map φ
  have hVn' : ‖V.rTensor R‖ ≤ ε * n := (ContinuousLinearMap.norm_rTensor_le R V).trans hVn
  have hband' := HasBandwidth.rTensor R hband hH₀
  have hSb' := HasBandwidth.rTensor R (cw_band_smul hSband (((‖S₀‖⁻¹ : ℝ) : ℂ))) hH₀
  have hSn' : ‖S.rTensor R‖ ≤ 1 := (ContinuousLinearMap.norm_rTensor_le R S).trans hSn.le
  have hDS' : (D * S.rTensor R - S.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0 := by
    rw [hSdef, ContinuousLinearMap.rTensor_smul, h3_comm_smul, hDS, smul_zero]
  rw [specProj_rTensor R hH₀] at hDV hDS'
  have key := lemma_5_1_b_proof (H₀.rTensor R) (V.rTensor R) (S.rTensor R) D hH₀' hV' n hn B lam
    ε hB hlam hBn hVn' hε hband' hSb' hSn' hD hDH₀ hDV hDS' t j hj₀ hj
  have heq : heis (H₀ + V) S₀ t = ((‖S₀‖ : ℝ) : ℂ) • heis (H₀ + V) S t := by
    rw [← cw_heis_smul, ← hSS]
  have hmap : (heis (H₀ + V) S t).rTensor R =
      heis (H₀.rTensor R + V.rTensor R) (S.rTensor R) t := by
    have h := h3_heis_map φ hφ (H₀ + V) S t
    rw [map_add] at h
    exact h
  have hQ : (specProj (H₀ + V) (j * lam * n)).rTensor R =
      specProj (H₀.rTensor R + V.rTensor R) (j * lam * n) := by
    rw [specProj_rTensor R (hH₀.add hV), ContinuousLinearMap.rTensor_add]
  rw [heq, ContinuousLinearMap.rTensor_smul, hmap, hQ, h3_comm_smul]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left key (norm_nonneg _)

/-! ### Bounds for the filtered transform -/

/-- The commutator bound on `E ⊗ R` for a filtered transform with any unimodular phase. -/
theorem cw_comm_op (H₀ V S₀ : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hβ : 0 < β)
    (hSband : HasBandwidth H₀ S₀ B) (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDS : (D * S₀.rTensor R - S₀.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (e : ℝ → ℂ) (he : Continuous e) (he1 : ∀ t, ‖e t‖ = 1) (X : E →L[ℂ] E)
    (hX : X = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
      ∫ t : ℝ, (e t * (ckgFilter β t : ℂ)) • heis (H₀ + V) S₀ t)
    (j : ℝ) (hj₀ : 0 ≤ j) (hj : j ≤ 12) :
    ‖(D * X.rTensor R - X.rTensor R * D) * (specProj (H₀ + V) (j * lam * n)).rTensor R‖ ≤
      ‖S₀‖ * (∫ t, ckgFilter β t) * (Real.sqrt (2 * Real.pi))⁻¹ * (6 + 4 * ε * n * β) *
        Real.exp (-(eta lam B) * n) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hε0 : 0 ≤ ε := h3_eps_nonneg V hn hVn
  have hεn : 0 ≤ ε * n := mul_nonneg hε0 (Nat.cast_nonneg n)
  have hI : 0 ≤ ∫ t, ckgFilter β t := integral_nonneg fun t => (gaussFilter_pos β hβ t).le
  have h6 : 0 ≤ 6 + 4 * ε * n * β := by nlinarith [mul_nonneg hεn hβ.le]
  have hM : 0 ≤ ‖S₀‖ * (∫ t, ckgFilter β t) * (Real.sqrt (2 * Real.pi))⁻¹ *
      (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hI)
      (inv_nonneg.2 (Real.sqrt_nonneg _))) h6) (Real.exp_pos _).le
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  let Λ : (E →L[ℂ] E) →ₗ[ℂ] (E ⊗[ℂ] R) :=
    { toFun := fun Y => ((D * Y.rTensor R - Y.rTensor R * D) *
        (specProj (H₀ + V) (j * lam * n)).rTensor R) u
      map_add' := fun Y Z => by
        simp only [ContinuousLinearMap.rTensor_add]
        rw [mul_add, add_mul, add_sub_add_comm, add_mul]
        rfl
      map_smul' := fun c Y => by
        simp only [ContinuousLinearMap.rTensor_smul, RingHom.id_apply]
        rw [h3_comm_smul]
        rfl }
  have hΛt : ∀ t, ‖Λ (heis (H₀ + V) S₀ t)‖ ≤
      ‖S₀‖ * 6 * Real.exp (-(eta lam B) * n) * ‖u‖ +
        ‖S₀‖ * 4 * (ε * n) * Real.exp (-(eta lam B) * n) * ‖u‖ * |t| := by
    intro t
    have h1 := cw_comm_t H₀ V S₀ hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hSband R D hD
      hDH₀ hDV hDS t j hj₀ hj
    calc ‖Λ (heis (H₀ + V) S₀ t)‖ ≤
        ‖(D * (heis (H₀ + V) S₀ t).rTensor R - (heis (H₀ + V) S₀ t).rTensor R * D) *
          (specProj (H₀ + V) (j * lam * n)).rTensor R‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm ((D * (heis (H₀ + V) S₀ t).rTensor R -
            (heis (H₀ + V) S₀ t).rTensor R * D) * (specProj (H₀ + V) (j * lam * n)).rTensor R) u
      _ ≤ ‖S₀‖ * ((6 + 4 * ε * n * |t|) * Real.exp (-(eta lam B) * n)) * ‖u‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := by ring
  have hb : 0 ≤ ‖S₀‖ * 4 * (ε * n) * Real.exp (-(eta lam B) * n) * ‖u‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (by norm_num)) hεn)
      (Real.exp_pos _).le) (norm_nonneg _)
  have key := cw_oft_le Λ (hH₀.add hV) S₀ hβ e he he1 hb hΛt
  rw [← hX] at key
  calc ‖((D * X.rTensor R - X.rTensor R * D) * (specProj (H₀ + V) (j * lam * n)).rTensor R) u‖
        = ‖Λ X‖ := rfl
    _ ≤ _ := key
    _ = _ := by ring

/-- **Lemma 5.3(b)** (window and commutator), abstract form: let `H₀`, `V` be as in Lemma 5.1 and
`A` with `A`, `A†` of `H₀`-bandwidth `B`. For every real `j ≥ 0` and `ω`,
`‖(I - Q_{(j+3)λ}) Â(ω) Q_{jλ}‖ ≤ 2 ‖A‖ ‖f‖₁ (2π)^{-1/2} e^{-η n}`; and for `D` on `E ⊗ R` with the
hypotheses of Lemma 5.1(b) (for `S = A` and `S = A†`), every `0 ≤ j ≤ 12` and `ω`,
`‖[D, Â(ω)] Q_{jλ}‖` and `‖[D, Â(ω)†] Q_{jλ}‖` are at most
`‖A‖ ‖f‖₁ (2π)^{-1/2} (6 + 4 ε n β) e^{-η n}`. -/
theorem lemma_5_3_b_proof (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hβ : 0 < β)
    (hAband : HasBandwidth H₀ A B) (hAdband : HasBandwidth H₀ (star A) B) :
    (∀ j ω : ℝ, 0 ≤ j →
      ‖(1 - specProj (H₀ + V) ((j + 3) * lam * n)) * oft β (H₀ + V) A ω *
          specProj (H₀ + V) (j * lam * n)‖ ≤
        2 * ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(eta lam B) * n)) ∧
    ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)), ‖D‖ ≤ 1 → D * H₀.rTensor R = H₀.rTensor R * D →
      (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0 →
      (D * A.rTensor R - A.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0 →
      (D * (star A).rTensor R - (star A).rTensor R * D) *
        (specProj H₀ (16 * lam * n)).rTensor R = 0 →
      ∀ j ω : ℝ, 0 ≤ j → j ≤ 12 →
        ‖(D * (oft β (H₀ + V) A ω).rTensor R - (oft β (H₀ + V) A ω).rTensor R * D) *
            (specProj (H₀ + V) (j * lam * n)).rTensor R‖ ≤
          ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
            (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) ∧
        ‖(D * (star (oft β (H₀ + V) A ω)).rTensor R -
              (star (oft β (H₀ + V) A ω)).rTensor R * D) *
            (specProj (H₀ + V) (j * lam * n)).rTensor R‖ ≤
          ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
            (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) := by
  have hH : IsSelfAdjoint (H₀ + V) := hH₀.add hV
  have hf : ∀ t, 0 < ckgFilter β t := gaussFilter_pos β hβ
  have hfabs : (∫ t : ℝ, |ckgFilter β t|) = ∫ t, ckgFilter β t :=
    integral_congr_ae (ae_of_all _ fun t => abs_of_pos (hf t))
  rw [hfabs]
  constructor
  · intro j ω hj
    let L := 1 - specProj (H₀ + V) ((j + 3) * lam * n)
    let Q := specProj (H₀ + V) (j * lam * n)
    let Λ : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) := LinearMap.mulLeft ℂ L ∘ₗ LinearMap.mulRight ℂ Q
    have hΛ : ∀ Y, Λ Y = L * Y * Q := fun Y => by simp [Λ, mul_assoc]
    have hΛt : ∀ t, ‖Λ (heis (H₀ + V) A t)‖ ≤ 2 * ‖A‖ * Real.exp (-(eta lam B) * n) + 0 * |t| := by
      intro t
      rw [hΛ, zero_mul, add_zero]
      exact cw_window_t H₀ V A hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hAband t j hj
    have key := cw_oft_le Λ hH A hβ _ (cw_phase_continuous ω) (cw_phase_norm ω) le_rfl hΛt
    rw [hΛ] at key
    calc _ = ‖L * oft β (H₀ + V) A ω * Q‖ := rfl
      _ ≤ _ := key
      _ = _ := by ring
  · intro R _ _ _ D hD hDH₀ hDV hDA hDAd j ω hj₀ hj
    constructor
    · exact cw_comm_op H₀ V A hH₀ hV n hn B lam ε β hB hlam hBn hVn hε hband hβ hAband R D hD
        hDH₀ hDV hDA _ (cw_phase_continuous ω) (cw_phase_norm ω) _ rfl j hj₀ hj
    · have h := cw_comm_op H₀ V (star A) hH₀ hV n hn B lam ε β hB hlam hBn hVn hε hband hβ hAdband
        R D hD hDH₀ hDV hDAd (fun t => star (Complex.exp (-((ω : ℂ) * t * Complex.I))))
        (cw_phase_continuous ω).star (fun t => by rw [norm_star, cw_phase_norm])
        _ (cw_star_oft hH β A ω) j hj₀ hj
      rwa [norm_star] at h

end PassiveMemory
