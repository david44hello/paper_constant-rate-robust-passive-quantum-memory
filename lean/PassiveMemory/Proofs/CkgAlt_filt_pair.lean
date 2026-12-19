-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The commutator of one filtered product -/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The map `X ↦ (D φ(X) - φ(X) D) Q` is a continuous linear map on the operators of `E`. -/
theorem afp_exists_clm (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G) :
    ∃ Λ : (E →L[ℂ] E) →L[ℂ] (G →L[ℂ] G), ∀ X, Λ X = (D * φ X - φ X * D) * Q := by
  let L : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G) :=
    { toFun := fun X => (D * φ X - φ X * D) * Q
      map_add' := fun X Y => by
        simp only [map_add]
        noncomm_ring
      map_smul' := fun c X => by
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub, sub_mul, RingHom.id_apply] }
  exact ⟨LinearMap.toContinuousLinearMap L, fun X => rfl⟩

omit [FiniteDimensional ℂ E] in
/-- One pair of filtered integrands: the image of `(a_s F(s))† (a_u F(u))` with `|a_t| = f(t)` is
bounded by `f(s) f(u)` times the bound on the image of `F(s)† F(u)`. -/
theorem afp_pair_norm (Λ : (E →L[ℂ] E) →L[ℂ] (G →L[ℂ] G)) {β : ℝ} (hβ : 0 < β)
    (F : ℝ → E →L[ℂ] E) (ω : ℝ) (B : ℝ → ℝ → ℝ)
    (hB : ∀ s u, ‖Λ (star (F s) * F u)‖ ≤ B s u) (s u : ℝ) :
    ‖Λ (star ((Complex.exp (-((ω : ℂ) * s * Complex.I)) * (ckgFilter β s : ℂ)) • F s) *
        ((Complex.exp (-((ω : ℂ) * u * Complex.I)) * (ckgFilter β u : ℂ)) • F u))‖ ≤
      ckgFilter β s * ckgFilter β u * B s u := by
  have hs := cp_filter_pos β hβ s
  have hu := cp_filter_pos β hβ u
  rw [star_smul, smul_mul_smul_comm, map_smul, norm_smul]
  simp only [norm_mul, norm_star, cp_kernel_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, abs_of_pos hu]
  exact mul_le_mul_of_nonneg_left (hB s u) (mul_nonneg hs.le hu.le)

omit [FiniteDimensional ℂ E] in
/-- The inner integral: the image of `(a_s F(s))† ∫ a_u F(u) du` is bounded by
`f(s) ((m + l|s|) ∫ f + l ∫ |u| f)`. -/
theorem afp_inner (Λ : (E →L[ℂ] E) →L[ℂ] (G →L[ℂ] G)) {β : ℝ} (hβ : 0 < β)
    (F : ℝ → E →L[ℂ] E) (hFc : Continuous F) {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {m l : ℝ}
    (hpair : ∀ s u : ℝ, ‖Λ (star (F s) * F u)‖ ≤ m + l * (|s| + |u|)) (ω s : ℝ) :
    ‖Λ (star ((Complex.exp (-((ω : ℂ) * s * Complex.I)) * (ckgFilter β s : ℂ)) • F s) *
        ∫ u : ℝ, (Complex.exp (-((ω : ℂ) * u * Complex.I)) * (ckgFilter β u : ℂ)) • F u)‖ ≤
      ckgFilter β s * ((m + l * |s|) * (∫ u, ckgFilter β u) + l * ∫ u, |u| * ckgFilter β u) := by
  have hgi := cp_integrand_integrable β hβ hFc.aestronglyMeasurable hM ω
  have hfi : Integrable fun t => ckgFilter β t := gaussFilter_integrable β hβ
  have hfa : Integrable fun t => |t| * ckgFilter β t := gaussFilter_abs_integrable β hβ
  set X := star ((Complex.exp (-((ω : ℂ) * s * Complex.I)) * (ckgFilter β s : ℂ)) • F s) with hX
  have hcomm := (Λ.comp (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) X)).integral_comp_comm hgi
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] at hcomm
  rw [← hcomm]
  have hbi : Integrable fun u => ckgFilter β s *
      ((m + l * |s|) * ckgFilter β u + l * (|u| * ckgFilter β u)) :=
    ((hfi.const_mul _).add (hfa.const_mul l)).const_mul _
  refine (norm_integral_le_of_norm_le hbi (ae_of_all _ fun u => ?_)).trans (le_of_eq ?_)
  · refine (afp_pair_norm Λ hβ F ω _ hpair s u).trans (le_of_eq ?_)
    ring
  · rw [integral_const_mul, integral_add (hfi.const_mul _) (hfa.const_mul l), integral_const_mul,
      integral_const_mul]

omit [FiniteDimensional ℂ E] in
/-- The double integral: the image of `(∫ a_s F(s) ds)† (∫ a_u F(u) du)` is bounded by
`m (∫ f)² + 2 l (∫ f) (∫ |s| f)`. -/
theorem afp_outer (Λ : (E →L[ℂ] E) →L[ℂ] (G →L[ℂ] G)) {β : ℝ} (hβ : 0 < β)
    (F : ℝ → E →L[ℂ] E) (hFc : Continuous F) {M : ℝ} (hM : ∀ s, ‖F s‖ ≤ M) {m l : ℝ}
    (hpair : ∀ s u : ℝ, ‖Λ (star (F s) * F u)‖ ≤ m + l * (|s| + |u|)) (ω : ℝ) :
    ‖Λ (star (∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t) *
        ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t)‖ ≤
      m * (∫ t, ckgFilter β t) ^ 2 +
        2 * l * (∫ t, ckgFilter β t) * ∫ t, |t| * ckgFilter β t := by
  have hgi := cp_integrand_integrable β hβ hFc.aestronglyMeasurable hM ω
  have hfi : Integrable fun t => ckgFilter β t := gaussFilter_integrable β hβ
  have hfa : Integrable fun t => |t| * ckgFilter β t := gaussFilter_abs_integrable β hβ
  set g : ℝ → E →L[ℂ] E :=
    fun t => (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t with hg
  set N := ∫ t, ckgFilter β t with hN
  set A := ∫ t, |t| * ckgFilter β t with hA
  have hsi : Integrable fun t => star (g t) := by
    have h := (starL' ℝ : (E →L[ℂ] E) ≃L[ℝ] (E →L[ℂ] E)).toContinuousLinearMap.integrable_comp hgi
    simpa only [ContinuousLinearEquiv.coe_coe, starL'_apply] using h
  have hcomm := (Λ.comp ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (∫ t, g t))).integral_comp_comm
    hsi
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply'] at hcomm
  rw [cw_star_integral, ← hcomm]
  have hbi : Integrable fun s => (m * N + l * A) * ckgFilter β s + l * N * (|s| * ckgFilter β s) :=
    (hfi.const_mul _).add (hfa.const_mul _)
  refine (norm_integral_le_of_norm_le hbi (ae_of_all _ fun s => ?_)).trans (le_of_eq ?_)
  · refine (afp_inner Λ hβ F hFc hM hpair ω s).trans (le_of_eq ?_)
    ring
  · rw [integral_add (hfi.const_mul _) (hfa.const_mul _), integral_const_mul, integral_const_mul]
    ring

/-- The normalisation `(2π)^{-1/2}` contributes `‖c̄ c‖ = (2π)^{-1}`. -/
theorem afp_norm_const :
    ‖star ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The final arithmetic: if `N = √(√(2π) β)` and `A ≤ β N`, then
`(2π)^{-1} (m N² + 2 l N A) ≤ β (m + 2 l β)`. -/
theorem afp_arith {β m l N A : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hN : N = Real.sqrt (Real.sqrt (2 * Real.pi) * β)) (hA : A ≤ β * N) :
    (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * (m * N ^ 2 + 2 * l * N * A) ≤
      β * (m + 2 * l * β) := by
  have hN0 : 0 ≤ N := hN ▸ Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.one_le_pi_div_two])
  have hN2 : N ^ 2 = Real.sqrt (2 * Real.pi) * β := by
    rw [hN, Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) hβ.le)]
  have hx0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hx1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hxs : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
    inv_mul_cancel₀ (by positivity)
  have hmB : 0 ≤ m + 2 * l * β := add_nonneg hm (mul_nonneg (mul_nonneg zero_le_two hl) hβ.le)
  have hbound : m * N ^ 2 + 2 * l * N * A ≤ N ^ 2 * (m + 2 * l * β) := by
    have h2 := mul_le_mul_of_nonneg_left hA (mul_nonneg (mul_nonneg zero_le_two hl) hN0)
    have h3 : N ^ 2 * (m + 2 * l * β) = m * N ^ 2 + 2 * l * N * (β * N) := by ring
    rw [h3]
    linarith
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * (m * N ^ 2 + 2 * l * N * A)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * (N ^ 2 * (m + 2 * l * β)) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg hx0 hx0)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
          (β * (m + 2 * l * β)) := by rw [hN2]; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (β * (m + 2 * l * β)) := by rw [hxs, mul_one]
    _ ≤ β * (m + 2 * l * β) := mul_le_of_le_one_left (mul_nonneg hβ.le hmB) hx1

/-- The commutator of one filtered product (paper: "expanding both Fourier integrals"):
`Ŷ(ω)† Ŷ(ω) = (2π)^{-1} ∫∫ e^{iω(s - u)} f(s) f(u) F(s)† F(u) ds du` for `Ŷ = filtTransform β F`.
Since `X ↦ (D φ(X) - φ(X) D) Q` is continuous and linear, its value is bounded by
`(2π)^{-1} ∫∫ |f(s) f(u)| (m + l(|s| + |u|)) = (‖f‖₁²/(2π)) (m + 2 l ∫|s||f|/‖f‖₁)
≤ (β/√(2π)) (m + 2 l β) ≤ β (m + 2 l β)` (`gaussFilter_integral`, `gaussFilter_abs_moment_le`). -/
theorem d56_filt_pair_pf (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G) (β : ℝ)
    (hβ : 0 < β) (F : ℝ → E →L[ℂ] E) (hFc : Continuous F) (hFb : ∃ M : ℝ, ∀ s, ‖F s‖ ≤ M)
    (m l : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hpair : ∀ s u : ℝ,
      ‖(D * φ (star (F s) * F u) - φ (star (F s) * F u) * D) * Q‖ ≤ m + l * (|s| + |u|))
    (ω : ℝ) :
    ‖(D * φ (star (filtTransform β F ω) * filtTransform β F ω) -
          φ (star (filtTransform β F ω) * filtTransform β F ω) * D) * Q‖ ≤
      β * (m + 2 * l * β) := by
  obtain ⟨M, hM⟩ := hFb
  obtain ⟨Λ, hΛ⟩ := afp_exists_clm φ D Q
  simp only [← hΛ] at hpair ⊢
  have hY : filtTransform β F ω = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
      ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t := rfl
  rw [hY, star_smul, smul_mul_smul_comm, map_smul, norm_smul, afp_norm_const]
  refine (mul_le_mul_of_nonneg_left (afp_outer Λ hβ F hFc hM hpair ω)
    (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _)))).trans ?_
  exact afp_arith hβ hm hl (gaussFilter_integral β hβ) (gaussFilter_abs_moment_le β hβ)

end PassiveMemory
