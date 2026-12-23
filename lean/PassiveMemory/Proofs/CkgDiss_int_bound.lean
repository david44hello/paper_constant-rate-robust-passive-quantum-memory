-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating a pointwise bound against a nonnegative weight

If `‖Y_a(ω)‖ ≤ k₁ g_a(ω) + k₂ g_a(ω)^{1/2}` for every `ω`, with `k₁, k₂ ≥ 0`, and the weighted
integrals `∫ γ g_a` and `∫ γ g_a^{1/2}` are integrable and bounded by `m₁` and `m₂`, then
`‖Σ_a ∫ γ Y_a‖ ≤ Σ_a (k₁ m₁ + k₂ m₂)`.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- The pointwise bound multiplied by the weight `γ(ω) ≥ 0`. -/
theorem k9_pointwise (γ : ℝ → ℝ) (Y : ℝ → G →L[ℂ] G) (g : ℝ → ℝ) (k₁ k₂ ω : ℝ)
    (hγ : 0 ≤ γ ω)
    (hpt : ‖Y ω‖ ≤ k₁ * g ω ^ (1 : ℝ) + k₂ * g ω ^ (1 / 2 : ℝ)) :
    ‖(γ ω : ℂ) • Y ω‖ ≤
      k₁ * (γ ω * g ω ^ (1 : ℝ)) + k₂ * (γ ω * g ω ^ (1 / 2 : ℝ)) := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hγ]
  calc γ ω * ‖Y ω‖ ≤ γ ω * (k₁ * g ω ^ (1 : ℝ) + k₂ * g ω ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpt hγ
    _ = k₁ * (γ ω * g ω ^ (1 : ℝ)) + k₂ * (γ ω * g ω ^ (1 / 2 : ℝ)) := by ring

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- One term: `‖∫ γ Y‖ ≤ k₁ m₁ + k₂ m₂`, by comparison with the integrable bound
`k₁ (γ g) + k₂ (γ g^{1/2})`. -/
theorem k9_term_le (γ : ℝ → ℝ) (hγ0 : ∀ ω, 0 ≤ γ ω) (Y : ℝ → G →L[ℂ] G) (g : ℝ → ℝ)
    (k₁ k₂ m₁ m₂ : ℝ)
    (hg₁ : Integrable (fun ω => γ ω * g ω ^ (1 : ℝ)))
    (hg₂ : Integrable (fun ω => γ ω * g ω ^ (1 / 2 : ℝ)))
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hpt : ∀ ω, ‖Y ω‖ ≤ k₁ * g ω ^ (1 : ℝ) + k₂ * g ω ^ (1 / 2 : ℝ))
    (hm₁ : ∫ ω, γ ω * g ω ^ (1 : ℝ) ≤ m₁)
    (hm₂ : ∫ ω, γ ω * g ω ^ (1 / 2 : ℝ) ≤ m₂) :
    ‖∫ ω, (γ ω : ℂ) • Y ω‖ ≤ k₁ * m₁ + k₂ * m₂ := by
  have hint₁ := hg₁.const_mul k₁
  have hint₂ := hg₂.const_mul k₂
  refine (norm_integral_le_of_norm_le (hint₁.add hint₂)
    (Filter.Eventually.of_forall fun ω => k9_pointwise γ Y g k₁ k₂ ω (hγ0 ω) (hpt ω))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hint₁ hint₂, integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hm₁ hk₁) (mul_le_mul_of_nonneg_left hm₂ hk₂)

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- Integrating a pointwise bound `‖Y_a(ω)‖ ≤ k₁ g_a(ω) + k₂ g_a(ω)^{1/2}` against `γ ≥ 0`:
`‖Σ_a ∫ γ Y_a‖ ≤ Σ_a (k₁ m₁ + k₂ m₂)` whenever `∫ γ g_a ≤ m₁` and `∫ γ g_a^{1/2} ≤ m₂`.
The triangle inequality for the sum, then the comparison of each integral with the integrable
bound `k₁ (γ g_a) + k₂ (γ g_a^{1/2})`. -/
theorem d55_int_bound_pf {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (hγ0 : ∀ ω, 0 ≤ γ ω)
    (Y : ι → ℝ → G →L[ℂ] G) (g : ι → ℝ → ℝ) (k₁ k₂ m₁ m₂ : ι → ℝ)
    (hY : ∀ a, Integrable (fun ω => (γ ω : ℂ) • Y a ω))
    (hg₁ : ∀ a, Integrable (fun ω => γ ω * g a ω ^ (1 : ℝ)))
    (hg₂ : ∀ a, Integrable (fun ω => γ ω * g a ω ^ (1 / 2 : ℝ)))
    (hk₁ : ∀ a, 0 ≤ k₁ a) (hk₂ : ∀ a, 0 ≤ k₂ a)
    (hpt : ∀ a ω, ‖Y a ω‖ ≤ k₁ a * g a ω ^ (1 : ℝ) + k₂ a * g a ω ^ (1 / 2 : ℝ))
    (hm₁ : ∀ a, ∫ ω, γ ω * g a ω ^ (1 : ℝ) ≤ m₁ a)
    (hm₂ : ∀ a, ∫ ω, γ ω * g a ω ^ (1 / 2 : ℝ) ≤ m₂ a) :
    ‖∑ a, ∫ ω, (γ ω : ℂ) • Y a ω‖ ≤ ∑ a, (k₁ a * m₁ a + k₂ a * m₂ a) := by
  -- the integrability of `γ Y_a` is not needed: the comparison bound is integrable
  have _hY := hY
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  exact k9_term_le γ hγ0 (Y a) (g a) (k₁ a) (k₂ a) (m₁ a) (m₂ a) (hg₁ a) (hg₂ a) (hk₁ a)
    (hk₂ a) (hpt a) (hm₁ a) (hm₂ a)

end PassiveMemory
