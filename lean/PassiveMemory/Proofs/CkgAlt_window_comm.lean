-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NoncommRing

/-! # The commutator of the evolved cut-off operator -/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution is additive in time: `e^{itH} S(s) e^{-itH} = S(s + t)`. -/
theorem awc_heis_heis (H S : E →L[ℂ] E) (s t : ℝ) : heis H (heis H S s) t = heis H S (s + t) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hl : ((((s + t : ℝ) : ℂ) * Complex.I) • H) = ((t : ℂ) * Complex.I) • H + ((s : ℂ) * Complex.I) • H := by
    rw [← add_smul]; congr 1; push_cast; ring
  have hr : ((-(((s + t : ℝ) : ℂ) * Complex.I)) • H) =
      (-((s : ℂ) * Complex.I)) • H + (-((t : ℂ) * Complex.I)) • H := by
    rw [← add_smul]; congr 1; push_cast; ring
  have hcl : Commute (((t : ℂ) * Complex.I) • H) (((s : ℂ) * Complex.I) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  have hcr : Commute ((-((s : ℂ) * Complex.I)) • H) ((-((t : ℂ) * Complex.I)) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  unfold heis
  rw [hl, hr, NormedSpace.exp_add_of_commute hcl, NormedSpace.exp_add_of_commute hcr]
  simp only [mul_assoc]

omit [FiniteDimensional ℂ E] in
/-- For a self-adjoint generator, `e^{-itH} e^{itH} = 1`. -/
theorem awc_exp_cancel (H : E →L[ℂ] E) (t : ℝ) :
    NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H) * NormedSpace.exp (((t : ℂ) * Complex.I) • H) = 1 := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hc : Commute ((-((t : ℂ) * Complex.I)) • H) (((t : ℂ) * Complex.I) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution of `X† X` is `X(t)† X(t)`. -/
theorem awc_heis_star_mul {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (X : E →L[ℂ] E) (t : ℝ) :
    heis H (star X * X) t = star (heis H X t) * heis H X t := by
  rw [cw_star_heis hH]
  unfold heis
  have h := awc_exp_cancel H t
  calc NormedSpace.exp (((t : ℂ) * Complex.I) • H) * (star X * X) *
        NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H)
      = NormedSpace.exp (((t : ℂ) * Complex.I) • H) * star X *
          (NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H) *
            NormedSpace.exp (((t : ℂ) * Complex.I) • H)) * X *
          NormedSpace.exp ((-((t : ℂ) * Complex.I)) • H) := by
        rw [h, mul_one, mul_assoc _ (star X) X]
    _ = _ := by simp only [mul_assoc]

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution at time `t` as a linear map. -/
noncomputable def awc_heisL (H : E →L[ℂ] E) (t : ℝ) : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun X := heis H X t
  map_add' X Y := by unfold heis; rw [mul_add, add_mul]
  map_smul' c X := cw_heis_smul H X c t

/-- The map `X ↦ [D, φ(X)] Q` is linear. -/
noncomputable def awc_commL (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G) :
    (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G) where
  toFun X := (D * φ X - φ X * D) * Q
  map_add' X Y := by rw [map_add]; noncomm_ring
  map_smul' c X := by
    rw [map_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc]

/-- Heisenberg evolution commutes with the filtered transform: `e^{itH} Â(ω) e^{-itH}` is the
filtered transform of `s ↦ A(s + t)`. -/
theorem awc_heis_oft {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) {β : ℝ} (hβ : 0 < β)
    (t ω : ℝ) :
    heis H (oft β H A ω) t = filtTransform β (fun s => heis H A (s + t)) ω := by
  have hi := cw_integrable hH A hβ (fun s : ℝ => Complex.exp (-((ω : ℂ) * s * Complex.I)))
    (cw_phase_continuous ω) (cw_phase_norm ω)
  have hcomm := (LinearMap.toContinuousLinearMap (awc_heisL H t)).integral_comp_comm hi
  simp only [LinearMap.coe_toContinuousLinearMap'] at hcomm
  unfold oft filtTransform
  rw [cw_heis_smul]
  congr 1
  change awc_heisL H t _ = _
  rw [← hcomm]
  refine congrArg _ (funext fun s => ?_)
  change heis H _ t = _
  rw [cw_heis_smul, awc_heis_heis]

/-- A continuous function weighted by a window `1_{[-W, W]} γ` with `0 ≤ γ ≤ 1` measurable is
integrable. -/
theorem awc_window_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {γ : ℝ → ℝ}
    (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (W : ℝ) {M : ℝ → F} (hM : Continuous M) :
    Integrable fun ω : ℝ => ((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) • M ω := by
  have hg : Integrable (Set.indicator (Set.Icc (-W) W) fun ω => ‖M ω‖) :=
    (integrable_indicator_iff measurableSet_Icc).2 hM.norm.integrableOn_Icc
  have hmeas : AEStronglyMeasurable
      (fun ω : ℝ => ((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) • M ω) volume :=
    (Complex.measurable_ofReal.comp (hγm.indicator measurableSet_Icc)).aestronglyMeasurable.smul
      hM.aestronglyMeasurable
  refine hg.mono' hmeas (ae_of_all _ fun ω => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hω : ω ∈ Set.Icc (-W) W
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, abs_of_nonneg (hγ ω).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hγ ω).2
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, abs_zero, zero_mul]

/-- A vector weighted by a window `1_{[-W, W]} γ` with `0 ≤ γ ≤ 1` is bounded by the windowed
bound. -/
theorem awc_window_pointwise {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {γ : ℝ → ℝ}
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (W ω : ℝ) {Z : F} {c : ℝ} (hZ : ‖Z‖ ≤ c) :
    ‖((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) • Z‖ ≤
      Set.indicator (Set.Icc (-W) W) (fun _ => c) ω := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hω : ω ∈ Set.Icc (-W) W
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, abs_of_nonneg (hγ ω).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hγ ω).2).trans hZ
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, abs_zero, zero_mul]

/-- The commutator of the evolved cut-off operator `K_W(t)`: `e^{itH} (·) e^{-itH}` is a continuous
linear map, so `K_W(t) = Σ_a ∫ γ_W(ω) e^{itH} Â^a(ω)† Â^a(ω) e^{-itH} dω`, and
`e^{itH} Â(ω)† Â(ω) e^{-itH} = Ŷ(ω)† Ŷ(ω)` with `Ŷ(ω) = e^{itH} Â(ω) e^{-itH} =
filtTransform β (s ↦ heis H A (s + t)) ω` (`heis H (heis H A s) t = heis H A (s + t)`). The commutator
map passes through the sum and the `ω`-integral; with `0 ≤ γ_W ≤ 1` supported in `[-W, W]` and
hypothesis `hc` the bound is `Σ_a 2W c_a`. (`ω ↦ Â(ω)` is continuous, so the integrand is
integrable on `[-W, W]`.) -/
theorem d56_window_comm_pf {ι : Type*} [Fintype ι] (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G))
    (D Q : G →L[ℂ] G) (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E)
    (W : ℝ) (hW : 0 ≤ W) (t : ℝ) (c : ι → ℝ)
    (hc : ∀ a ω,
      ‖(D * φ (star (filtTransform β (fun s => heis H (A a) (s + t)) ω) *
            filtTransform β (fun s => heis H (A a) (s + t)) ω) -
          φ (star (filtTransform β (fun s => heis H (A a) (s + t)) ω) *
            filtTransform β (fun s => heis H (A a) (s + t)) ω) * D) * Q‖ ≤ c a) :
    ‖(D * φ (heis H (ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A) t) -
          φ (heis H (ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A) t) * D) * Q‖ ≤
      2 * W * ∑ a, c a := by
  let Ψ := LinearMap.toContinuousLinearMap ((awc_commL φ D Q).comp (awc_heisL H t))
  have hΨ : ∀ X, Ψ X = (D * φ (heis H X t) - φ (heis H X t) * D) * Q := by
    intro X
    simp only [Ψ, LinearMap.coe_toContinuousLinearMap']
    rfl
  have hint : ∀ a, Integrable fun ω : ℝ => ((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) •
      (star (oft β H (A a) ω) * oft β H (A a) ω) := fun a =>
    awc_window_integrable hγm hγ W
      ((cm_continuous_oft hH (A a) hβ).star.mul (cm_continuous_oft hH (A a) hβ))
  have hstep : ∀ a ω, Ψ (((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) •
      (star (oft β H (A a) ω) * oft β H (A a) ω)) =
      ((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) •
        ((D * φ (star (filtTransform β (fun s => heis H (A a) (s + t)) ω) *
            filtTransform β (fun s => heis H (A a) (s + t)) ω) -
          φ (star (filtTransform β (fun s => heis H (A a) (s + t)) ω) *
            filtTransform β (fun s => heis H (A a) (s + t)) ω) * D) * Q) := by
    intro a ω
    rw [map_smul, hΨ, awc_heis_star_mul hH, awc_heis_oft hH _ hβ]
  have hK : (D * φ (heis H (ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A) t) -
      φ (heis H (ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A) t) * D) * Q =
      ∑ a, ∫ ω : ℝ, Ψ (((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) •
        (star (oft β H (A a) ω) * oft β H (A a) ω)) := by
    rw [← hΨ]
    unfold ckgK
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => (Ψ.integral_comp_comm (hint a)).symm
  rw [hK]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hg : Integrable (Set.indicator (Set.Icc (-W) W) fun _ : ℝ => c a) :=
    (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun ω => ?_)).trans (le_of_eq ?_)
  · rw [hstep]
    exact awc_window_pointwise hγ W ω (hc a ω)
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      smul_eq_mul]
    ring

end PassiveMemory
