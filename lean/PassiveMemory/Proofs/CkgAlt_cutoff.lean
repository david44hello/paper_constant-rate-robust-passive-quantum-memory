-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Proofs.CkgPlancherel
public import PassiveMemory.Proofs.CkgWindows
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.GaussFilter
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frequency cut-off of the transition operator -/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-! ### Scalar facts -/

/-- The square of the `L¹` norm of the Gaussian filter is `√(2π) β`. -/
theorem aco_filter_l1 {β : ℝ} (hβ : 0 < β) :
    (∫ t : ℝ, |ckgFilter β t|) ^ 2 = Real.sqrt (2 * Real.pi) * β := by
  have h : (fun t => |ckgFilter β t|) =
      fun t => Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (Real.pi / 2)) :=
    funext fun t => abs_of_pos (gaussFilter_pos β hβ t)
  rw [h, gaussFilter_integral β hβ,
    Real.sq_sqrt (mul_pos (Real.sqrt_pos.mpr (by positivity)) hβ).le]

/-- For `β > 0`, `(β/√(2π)) √(π/(β²/2)) = 1`. -/
theorem aco_coef {β : ℝ} (hβ : 0 < β) :
    β / Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / (β ^ 2 / 2)) = 1 := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.pi / (β ^ 2 / 2) = (Real.sqrt (2 * Real.pi) / β) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), div_div_eq_mul_div, mul_comm Real.pi 2]
  rw [h1, Real.sqrt_sq (div_pos hs hβ).le, div_mul_div_comm, mul_comm β,
    div_self (mul_pos hs hβ).ne']

/-- The shifted half-line Gaussian `1{x > W} e^{-b(x - W)²}` has integral `√(π/b)/2`. -/
theorem aco_half_integral (b W : ℝ) :
    ∫ x : ℝ, Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-b * (x - W) ^ 2)) x =
      Real.sqrt (Real.pi / b) / 2 := by
  have h : (Set.indicator (Set.Ioi W) fun x : ℝ => Real.exp (-b * (x - W) ^ 2)) =
      fun x => Set.indicator (Set.Ioi 0) (fun u : ℝ => Real.exp (-b * u ^ 2)) (x - W) := by
    funext x
    simp only [Set.indicator_apply, Set.mem_Ioi, sub_pos]
  rw [h, integral_sub_right_eq_self (Set.indicator (Set.Ioi (0 : ℝ))
      fun u : ℝ => Real.exp (-b * u ^ 2)) W,
    integral_indicator measurableSet_Ioi, integral_gaussian_Ioi]

/-- With `ψ(x) = 1{x > W} e^{-(β²/2)(x - W)²}`, the function `(β/√(2π)) (ψ(ω) + ψ(-ω))` is
integrable with integral `1`. -/
theorem aco_psi_integral {β : ℝ} (hβ : 0 < β) (W : ℝ) :
    Integrable (fun ω : ℝ => β / Real.sqrt (2 * Real.pi) *
        (Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2)) ω +
          Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2)) (-ω))) ∧
      ∫ ω : ℝ, β / Real.sqrt (2 * Real.pi) *
        (Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2)) ω +
          Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2)) (-ω)) =
        1 := by
  have hb : 0 < β ^ 2 / 2 := by positivity
  have hi : Integrable
      (Set.indicator (Set.Ioi W) fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb).comp_sub_right W).indicator measurableSet_Ioi
  have hi' := hi.comp_neg
  refine ⟨(hi.add hi').const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hi hi',
    integral_neg_eq_self (Set.indicator (Set.Ioi W)
      fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2)) volume,
    aco_half_integral, add_halves]
  exact aco_coef hβ

/-- For `|ω| > W`, `e^{-b(|ω| - W)²} ≤ ψ(ω) + ψ(-ω)` with `ψ(x) = 1{x > W} e^{-b(x - W)²}`. -/
theorem aco_abs_le_psi (b W ω : ℝ) (hω : W < |ω|) :
    Real.exp (-b * (|ω| - W) ^ 2) ≤
      Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-b * (x - W) ^ 2)) ω +
        Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-b * (x - W) ^ 2)) (-ω) := by
  have h0 : ∀ x, 0 ≤ Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-b * (x - W) ^ 2)) x :=
    fun x => Set.indicator_nonneg (fun y _ => (Real.exp_pos _).le) x
  rcases le_or_gt 0 ω with h | h
  · rw [abs_of_nonneg h] at hω ⊢
    rw [Set.indicator_of_mem (show ω ∈ Set.Ioi W from hω)]
    exact le_add_of_nonneg_right (h0 _)
  · rw [abs_of_neg h] at hω ⊢
    rw [Set.indicator_of_mem (show -ω ∈ Set.Ioi W from hω)]
    exact le_add_of_nonneg_left (h0 _)

/-- If `0 ≤ x ≤ a ‖f‖₁ (2π)^{-1/2} e^{-(β²/4)(|ω| - m)²}` with `m ≤ W < |ω|`, then
`x² ≤ a² e^{-β²(W - m)²/2} (β/√(2π)) e^{-(β²/2)(|ω| - W)²}`. -/
theorem aco_sq_bound {β : ℝ} (hβ : 0 < β) (x a m W ω : ℝ) (hx0 : 0 ≤ x) (hmW : m ≤ W)
    (hω : W < |ω|)
    (hx : x ≤ a * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2))) :
    x * x ≤ a ^ 2 * Real.exp (-(β ^ 2 * (W - m) ^ 2 / 2)) *
      (β / Real.sqrt (2 * Real.pi) * Real.exp (-(β ^ 2 / 2) * (|ω| - W) ^ 2)) := by
  set S := ∫ t : ℝ, |ckgFilter β t| with hSdef
  have hS2 : S ^ 2 = Real.sqrt (2 * Real.pi) * β := aco_filter_l1 hβ
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have key : Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2)) * Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2)) ≤
      Real.exp (-(β ^ 2 * (W - m) ^ 2 / 2)) * Real.exp (-(β ^ 2 / 2) * (|ω| - W) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hmW)) (sub_nonneg.mpr hω.le)]
  have hcoef : S ^ 2 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 = β / Real.sqrt (2 * Real.pi) := by
    rw [hS2]
    calc Real.sqrt (2 * Real.pi) * β * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2
        = β * (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.sqrt (2 * Real.pi))⁻¹ := by ring
      _ = β / Real.sqrt (2 * Real.pi) := by rw [mul_inv_cancel₀ hs, mul_one, div_eq_mul_inv]
  have hpos : 0 ≤ a ^ 2 * (β / Real.sqrt (2 * Real.pi)) :=
    mul_nonneg (sq_nonneg a) (div_nonneg hβ.le (Real.sqrt_nonneg _))
  calc x * x ≤ (a * S * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2))) *
        (a * S * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2))) :=
        mul_self_le_mul_self hx0 hx
    _ = a ^ 2 * (S ^ 2 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2) *
        (Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2)) * Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2))) := by
        ring
    _ = a ^ 2 * (β / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2)) * Real.exp (-(β ^ 2 / 4 * (|ω| - m) ^ 2))) := by
        rw [hcoef]
    _ ≤ a ^ 2 * (β / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-(β ^ 2 * (W - m) ^ 2 / 2)) * Real.exp (-(β ^ 2 / 2) * (|ω| - W) ^ 2)) :=
        mul_le_mul_of_nonneg_left key hpos
    _ = _ := by ring

/-! ### Operator facts -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- Multiplying an integrable operator-valued function by a measurable weight with `|g| ≤ 1`
keeps it integrable. -/
theorem aco_weighted_integrable {F : ℝ → E →L[ℂ] E} (hF : Integrable F) {g : ℝ → ℝ}
    (hgm : Measurable g) (hg : ∀ ω, |g ω| ≤ 1) : Integrable (fun ω => (g ω : ℂ) • F ω) := by
  refine hF.norm.mono'
    ((Complex.continuous_ofReal.measurable.comp hgm).aestronglyMeasurable.smul
      hF.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [norm_smul]
  have h1 : ‖(g ω : ℂ)‖ ≤ 1 := by simpa using hg ω
  exact mul_le_of_le_one_left (norm_nonneg _) h1

omit [FiniteDimensional ℂ E] in
/-- Pointwise, the difference of the two weighted integrands is bounded by
`‖A‖² e^{-β²(W - 2‖H‖)²/2} (β/√(2π)) (ψ(ω) + ψ(-ω))`. -/
theorem aco_point (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1)
    (H A : E →L[ℂ] E) (W : ℝ) (hW : 2 * ‖H‖ ≤ W)
    (htail : ∀ ω, 2 * ‖H‖ < |ω| → ‖oft β H A ω‖ ≤ ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) *
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(β ^ 2 / 4 * (|ω| - 2 * ‖H‖) ^ 2))) (ω : ℝ) :
    ‖(γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω) -
        ((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) • (star (oft β H A ω) * oft β H A ω)‖ ≤
      ‖A‖ ^ 2 * Real.exp (-(β ^ 2 * (W - 2 * ‖H‖) ^ 2 / 2)) *
        (β / Real.sqrt (2 * Real.pi) *
          (Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2)) ω +
            Set.indicator (Set.Ioi W) (fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2))
              (-ω))) := by
  have h0 : ∀ x, 0 ≤ Set.indicator (Set.Ioi W)
      (fun x : ℝ => Real.exp (-(β ^ 2 / 2) * (x - W) ^ 2)) x :=
    fun x => Set.indicator_nonneg (fun y _ => (Real.exp_pos _).le) x
  have hc0 : 0 ≤ ‖A‖ ^ 2 * Real.exp (-(β ^ 2 * (W - 2 * ‖H‖) ^ 2 / 2)) :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hq0 : 0 ≤ β / Real.sqrt (2 * Real.pi) := div_nonneg hβ.le (Real.sqrt_nonneg _)
  by_cases hω : |ω| ≤ W
  · have hm : ω ∈ Set.Icc (-W) W := abs_le.mp hω
    rw [Set.indicator_of_mem hm, sub_self, norm_zero]
    exact mul_nonneg hc0 (mul_nonneg hq0 (add_nonneg (h0 _) (h0 _)))
  · have hlt : W < |ω| := not_le.mp hω
    have hz : Set.indicator (Set.Icc (-W) W) γ ω = 0 :=
      Set.indicator_of_notMem (fun hm : ω ∈ Set.Icc (-W) W => hω (abs_le.mpr hm)) γ
    rw [hz, Complex.ofReal_zero, zero_smul, sub_zero, norm_smul, CStarRing.norm_star_mul_self]
    have hγ1 : ‖(γ ω : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg (hγ ω).1] using (hγ ω).2
    have hX := aco_sq_bound hβ ‖oft β H A ω‖ ‖A‖ (2 * ‖H‖) W ω (norm_nonneg _) hW hlt
      (htail ω (by linarith))
    calc ‖(γ ω : ℂ)‖ * (‖oft β H A ω‖ * ‖oft β H A ω‖)
        ≤ 1 * (‖oft β H A ω‖ * ‖oft β H A ω‖) :=
          mul_le_mul_of_nonneg_right hγ1 (mul_self_nonneg _)
      _ = ‖oft β H A ω‖ * ‖oft β H A ω‖ := one_mul _
      _ ≤ _ := hX
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (aco_abs_le_psi (β ^ 2 / 2) W ω hlt) hq0) hc0

/-- The cut-off bound for one jump operator: the two weighted integrals differ in norm by at most
`‖A‖² e^{-β²(W - 2‖H‖)²/2}`. -/
theorem aco_term_bound (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (A : E →L[ℂ] E)
    (W : ℝ) (hW : 2 * ‖H‖ ≤ W)
    (htail : ∀ ω, 2 * ‖H‖ < |ω| → ‖oft β H A ω‖ ≤ ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) *
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(β ^ 2 / 4 * (|ω| - 2 * ‖H‖) ^ 2))) :
    ‖(∫ ω : ℝ, (γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω)) -
        ∫ ω : ℝ, ((Set.indicator (Set.Icc (-W) W) γ ω : ℝ) : ℂ) •
          (star (oft β H A ω) * oft β H A ω)‖ ≤
      ‖A‖ ^ 2 * Real.exp (-(β ^ 2 * (W - 2 * ‖H‖) ^ 2 / 2)) := by
  have hP : Integrable (fun ω => star (oft β H A ω) * oft β H A ω) :=
    (lemma_5_3_a_proof β hβ (heis H A) (cw_heis_continuous H A).aestronglyMeasurable
      ⟨‖A‖, fun t => (norm_heis_eq hH A t).le⟩).1
  have h1 := aco_weighted_integrable hP hγm
    (fun ω => by rw [abs_of_nonneg (hγ ω).1]; exact (hγ ω).2)
  have h2 := aco_weighted_integrable hP (hγm.indicator measurableSet_Icc) (g := Set.indicator
    (Set.Icc (-W) W) γ) (fun ω => by
      by_cases hm : ω ∈ Set.Icc (-W) W
      · rw [Set.indicator_of_mem hm, abs_of_nonneg (hγ ω).1]; exact (hγ ω).2
      · rw [Set.indicator_of_notMem hm, abs_zero]; exact zero_le_one)
  obtain ⟨hgi, hgv⟩ := aco_psi_integral hβ W
  rw [← integral_sub h1 h2]
  refine (norm_integral_le_of_norm_le (hgi.const_mul
    (‖A‖ ^ 2 * Real.exp (-(β ^ 2 * (W - 2 * ‖H‖) ^ 2 / 2))))
    (ae_of_all _ fun ω => aco_point β hβ γ hγ H A W hW htail ω)).trans (le_of_eq ?_)
  rw [integral_const_mul, hgv, mul_one]

/-- The frequency cut-off (proof of Proposition 5.6): `‖K - K_W‖ ≤ exp(-β²(W - 2‖H‖)²/2)`.
`K - K_W = Σ_a ∫_{|ω| > W} γ Â^a†Â^a` (both integrands integrable: `lemma_5_3_a_api` and bounded
measurable weights). By `htail`, `‖Â^a(ω)‖² ≤ ‖A^a‖² (‖f‖₁²/(2π)) e^{-(β²/2)(|ω| - 2‖H‖)²}` with
`‖f‖₁² = √(2π) β` (`gaussFilter_integral`, `f > 0`). With `∫_{a}^∞ e^{-β²v²/2} dv ≤
(√(π/2)/β) e^{-β²a²/2}` (`(a + u)² ≥ a² + u²`, `integral_gaussian_Ioi`) both tails give
`‖A^a‖² e^{-β²(W - 2‖H‖)²/2}`; sum with `Σ_a ‖A^a‖² ≤ 1`. -/
theorem d56_cutoff_pf {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E)
    (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) (W : ℝ) (hW : 2 * ‖H‖ ≤ W)
    (htail : ∀ a ω, 2 * ‖H‖ < |ω| → ‖oft β H (A a) ω‖ ≤ ‖A a‖ * (∫ t : ℝ, |ckgFilter β t|) *
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(β ^ 2 / 4 * (|ω| - 2 * ‖H‖) ^ 2))) :
    ‖ckgK β γ H A - ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A‖ ≤
      Real.exp (-(β ^ 2 * (W - 2 * ‖H‖) ^ 2 / 2)) := by
  unfold ckgK
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ =>
    aco_term_bound β hβ γ hγm hγ H hH (A a) W hW (htail a)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hA

end PassiveMemory
