-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Proofs.GaussFilter
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The norm of the anticommutator operator of the CKG samplers

For `β > 0`, a measurable weight `0 ≤ γ ≤ 1` and jump operators with `Σ_a ‖A^a‖² ≤ 1`, the operator
`K = Σ_a ∫ γ(ω) Â^a(ω)† Â^a(ω) dω` satisfies `‖K‖ ≤ 1`.

For every vector `v`, `⟨v, K v⟩ = Σ_a ∫ γ(ω) ‖Â^a(ω) v‖² dω` is real and nonnegative. By `γ ≤ 1` it is at
most `Σ_a ⟨v, (∫ Â^a(ω)† Â^a(ω) dω) v⟩`, and Plancherel gives
`‖∫ Â(ω)† Â(ω) dω‖ = ‖∫ f(t)² A(t)† A(t) dt‖ ≤ ‖A‖² ∫ f² = ‖A‖²`. Hence `0 ≤ K ≤ 1` in the Loewner
order, and a positive element of a C⋆-algebra below `1` has norm at most `1`.
-/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution is continuous in time. -/
theorem j1_continuous_heis (H S : E →L[ℂ] E) : Continuous fun t : ℝ => heis H S t := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  unfold heis
  fun_prop

/-- Plancherel bound: `ω ↦ Â(ω)† Â(ω)` is integrable and `‖∫ Â(ω)† Â(ω) dω‖ ≤ ‖A‖²`. -/
theorem j1_plancherel {β : ℝ} (hβ : 0 < β) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (A : E →L[ℂ] E) :
    Integrable (fun ω => star (oft β H A ω) * oft β H A ω) ∧
      ‖∫ ω, star (oft β H A ω) * oft β H A ω‖ ≤ ‖A‖ ^ 2 := by
  obtain ⟨hint, heq⟩ := lemma_5_3_a_api β hβ (heis H A)
    (j1_continuous_heis H A).aestronglyMeasurable ⟨‖A‖, fun t => (norm_heis_eq hH A t).le⟩
  refine ⟨hint, ?_⟩
  have hf2 : Integrable fun t => ckgFilter β t ^ 2 := gaussFilter_sq_integrable β hβ
  have hf2' : ∫ t, ckgFilter β t ^ 2 = 1 := gaussFilter_sq_integral β hβ
  change ‖∫ ω, star (filtTransform β (heis H A) ω) * filtTransform β (heis H A) ω‖ ≤ _
  rw [heq]
  refine (norm_integral_le_of_norm_le (hf2.mul_const (‖A‖ ^ 2)) (ae_of_all _ fun t => ?_)).trans ?_
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      CStarRing.norm_star_mul_self, norm_heis_eq hH, sq (‖A‖)]
  · rw [integral_mul_const, hf2', one_mul]

omit [FiniteDimensional ℂ E] in
/-- `⟪x, (c Y† Y) x⟫ = c ‖Y x‖²`. -/
theorem j1_inner_smul_star_mul (Y : E →L[ℂ] E) (x : E) (c : ℝ) :
    ⟪x, ((c : ℂ) • (star Y * Y)) x⟫_ℂ = ((c * ‖Y x‖ ^ 2 : ℝ) : ℂ) := by
  rw [smul_apply, inner_smul_right, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

omit [FiniteDimensional ℂ E] in
/-- The quadratic form of a weighted integral of `Y(ω)† Y(ω)`:
`⟪x, (∫ c(ω) Y(ω)† Y(ω) dω) x⟫ = ∫ c(ω) ‖Y(ω) x‖² dω`, with an integrable right-hand side. -/
theorem j1_form_integral {Y : ℝ → E →L[ℂ] E} (c : ℝ → ℝ)
    (hc : Integrable fun ω => (c ω : ℂ) • (star (Y ω) * Y ω)) (x : E) :
    Integrable (fun ω => c ω * ‖Y ω x‖ ^ 2) ∧
      ⟪x, (∫ ω, (c ω : ℂ) • (star (Y ω) * Y ω)) x⟫_ℂ = ((∫ ω, c ω * ‖Y ω x‖ ^ 2 : ℝ) : ℂ) := by
  let L : (E →L[ℂ] E) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ E x)
  have hL : ∀ T : E →L[ℂ] E, L T = ⟪x, T x⟫_ℂ := fun T => by
    simp [L, innerSL_apply_apply]
  have hpt : ∀ ω, L ((c ω : ℂ) • (star (Y ω) * Y ω)) = ((c ω * ‖Y ω x‖ ^ 2 : ℝ) : ℂ) :=
    fun ω => (hL _).trans (j1_inner_smul_star_mul (Y ω) x (c ω))
  have hint : Integrable fun ω => ((c ω * ‖Y ω x‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [hpt] using L.integrable_comp hc
  refine ⟨?_, ?_⟩
  · have hre := hint.re
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
    exact hre
  rw [← hL, ← L.integral_comp_comm hc, ← integral_complex_ofReal]
  simp only [hpt]

/-- For one jump operator, `⟪x, (∫ γ(ω) Â(ω)† Â(ω) dω) x⟫` is a real number in `[0, ‖A‖² ‖x‖²]`. -/
theorem j1_term {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ} (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E)
    (x : E) :
    ∃ r : ℝ, ⟪x, (∫ ω, (γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω)) x⟫_ℂ = r ∧ 0 ≤ r ∧
      r ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨hint, hnorm⟩ := j1_plancherel hβ hH A
  have hγc : AEStronglyMeasurable (fun ω => (γ ω : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp hγm).aestronglyMeasurable
  have hw : Integrable fun ω => (γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω) := by
    refine hint.norm.mono' (hγc.smul hint.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hγ ω).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hγ ω).2
  have h1 : Integrable fun ω => ((1 : ℝ) : ℂ) • (star (oft β H A ω) * oft β H A ω) := by
    simpa using hint
  obtain ⟨hiγ, heqγ⟩ := j1_form_integral γ hw x
  obtain ⟨hi1, heq1⟩ := j1_form_integral (fun _ => (1 : ℝ)) h1 x
  refine ⟨_, heqγ, integral_nonneg fun ω => mul_nonneg (hγ ω).1 (sq_nonneg _), ?_⟩
  have hle : ∫ ω, γ ω * ‖oft β H A ω x‖ ^ 2 ≤ ∫ ω, (1 : ℝ) * ‖oft β H A ω x‖ ^ 2 :=
    integral_mono hiγ hi1 fun ω => mul_le_mul_of_nonneg_right (hγ ω).2 (sq_nonneg _)
  refine hle.trans ?_
  have hM : ⟪x, (∫ ω, star (oft β H A ω) * oft β H A ω) x⟫_ℂ =
      ((∫ ω, (1 : ℝ) * ‖oft β H A ω x‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_one, one_smul] using heq1
  have hs := norm_inner_le_norm (𝕜 := ℂ) x ((∫ ω, star (oft β H A ω) * oft β H A ω) x)
  rw [hM, Complex.norm_real, Real.norm_eq_abs] at hs
  calc ∫ ω, (1 : ℝ) * ‖oft β H A ω x‖ ^ 2
      ≤ ‖x‖ * ‖(∫ ω, star (oft β H A ω) * oft β H A ω) x‖ := (le_abs_self _).trans hs
    _ ≤ ‖x‖ * (‖∫ ω, star (oft β H A ω) * oft β H A ω‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖x‖ * (‖A‖ ^ 2 * ‖x‖) := by gcongr
    _ = ‖A‖ ^ 2 * ‖x‖ ^ 2 := by ring

/-- The quadratic form of `K`: `⟪x, K x⟫` is a real number in `[0, ‖x‖²]`. -/
theorem j1_K_form {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ}
    (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (A : ι → E →L[ℂ] E) (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) (x : E) :
    ∃ r : ℝ, ⟪x, ckgK β γ H A x⟫_ℂ = r ∧ 0 ≤ r ∧ r ≤ ‖x‖ ^ 2 := by
  choose r hr h0 h1 using fun a => j1_term hβ hγm hγ hH (A a) x
  refine ⟨∑ a, r a, ?_, Finset.sum_nonneg fun a _ => h0 a, ?_⟩
  · rw [ckgK, sum_apply, inner_sum]
    push_cast
    exact Finset.sum_congr rfl fun a _ => hr a
  · calc ∑ a, r a ≤ ∑ a, ‖A a‖ ^ 2 * ‖x‖ ^ 2 := Finset.sum_le_sum fun a _ => h1 a
      _ = (∑ a, ‖A a‖ ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖x‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hA

omit [FiniteDimensional ℂ E] in
/-- An operator whose quadratic form takes real values in `[0, ‖x‖²]` has norm at most one:
it lies between `0` and `1` in the Loewner order. -/
theorem j1_norm_le_one_of_form {T : E →L[ℂ] E}
    (hT : ∀ x, ∃ r : ℝ, ⟪x, T x⟫_ℂ = r ∧ 0 ≤ r ∧ r ≤ ‖x‖ ^ 2) : ‖T‖ ≤ 1 := by
  have hflip : ∀ x, ∃ r : ℝ, ⟪T x, x⟫_ℂ = r ∧ 0 ≤ r ∧ r ≤ ‖x‖ ^ 2 := fun x => by
    obtain ⟨r, hr, h0, h1⟩ := hT x
    exact ⟨r, by rw [← inner_conj_symm, hr, Complex.conj_ofReal], h0, h1⟩
  have h0 : 0 ≤ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    obtain ⟨r, hr, h0, -⟩ := hflip x
    rw [hr]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact ⟨trivial, h0⟩
  have h1 : T ≤ 1 := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    obtain ⟨r, hr, -, h1⟩ := hflip x
    have hx : ⟪(1 - T) x, x⟫_ℂ = ((‖x‖ ^ 2 - r : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left,
        inner_self_eq_norm_sq_to_K, hr, RCLike.ofReal_eq_complex_ofReal]
      push_cast
      ring
    rw [hx]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact ⟨trivial, by linarith⟩
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg T h0).mpr h1

/-- `‖K‖ ≤ 1` for `K = Σ_a ∫ γ(ω) Â^a(ω)† Â^a(ω) dω`, when `β > 0`, `γ` is measurable with
`0 ≤ γ ≤ 1`, `H` is self-adjoint and `Σ_a ‖A^a‖² ≤ 1`. -/
theorem d56_K_norm_pf {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ)
    (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (A : ι → E →L[ℂ] E) (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) : ‖ckgK β γ H A‖ ≤ 1 :=
  j1_norm_le_one_of_form (j1_K_form hβ hγm hγ hH A hA)

end PassiveMemory
