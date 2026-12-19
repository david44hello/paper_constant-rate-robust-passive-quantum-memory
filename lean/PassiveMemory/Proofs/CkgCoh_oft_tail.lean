-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import PassiveMemory.Proofs.Spectral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The two-sided frequency tail of the operator Fourier transform

For `β > 0`, self-adjoint `H` and `|ω| > 2‖H‖`,
`‖Â(ω)‖ ≤ ‖A‖ ‖f‖₁ (2π)^{-1/2} exp(-(β²/4)(|ω| - 2‖H‖)²)`.

* For `ω < -2‖H‖` this is the negative-frequency spectral tail (Lemma 5.3(c)) with `n = 1`,
  `b = ‖H‖` (so that `1{H ≤ ‖H‖} = 1`) and the energy lower bound `E_min = -‖H‖`.
* For `ω > 2‖H‖` the substitution `t ↦ -t` gives `Â(ω) = Â'(-ω)`, the transform for `-H`
  (the filter is even and `e^{-itH} A e^{itH}` is the evolution by `-H`); the first case applies
  to `-H`, which has the same norm.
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
/-- Reversing time in the Heisenberg evolution is the evolution by `-H`. -/
theorem j8_heis_neg_time (H A : E →L[ℂ] E) (t : ℝ) : heis H A (-t) = heis (-H) A t := by
  simp only [heis, Complex.ofReal_neg, neg_mul, neg_smul, smul_neg, neg_neg]

/-- The Gaussian filter is even. -/
theorem j8_filter_neg (β t : ℝ) : ckgFilter β (-t) = ckgFilter β t := by
  simp only [ckgFilter, neg_sq]

omit [FiniteDimensional ℂ E] in
/-- Time reversal: `Â(ω)` for `H` equals the transform for `-H` at frequency `-ω`. -/
theorem j8_oft_neg (β : ℝ) (H A : E →L[ℂ] E) (ω : ℝ) : oft β H A ω = oft β (-H) A (-ω) := by
  unfold oft filtTransform
  rw [← integral_neg_eq_self (fun t : ℝ =>
    (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t) volume]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [j8_heis_neg_time, j8_filter_neg, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The energy of `H` is at least `-‖H‖`: `-‖H‖ ‖v‖² ≤ Re ⟨v, H v⟩`. -/
theorem j8_energy_lower (H : E →L[ℂ] E) (v : E) : -‖H‖ * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re := by
  have h1 : ‖⟪v, H v⟫_ℂ‖ ≤ ‖v‖ * ‖H v‖ := norm_inner_le_norm v (H v)
  have h2 : ‖H v‖ ≤ ‖H‖ * ‖v‖ := H.le_opNorm v
  have h3 : |(⟪v, H v⟫_ℂ).re| ≤ ‖⟪v, H v⟫_ℂ‖ := Complex.abs_re_le_norm _
  have h4 := neg_abs_le (⟪v, H v⟫_ℂ).re
  have h5 : ‖v‖ * ‖H v‖ ≤ ‖v‖ * (‖H‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
  nlinarith

/-- The negative-frequency tail: for `ω < -2‖H‖`,
`‖Â(ω)‖ ≤ ‖A‖ ‖f‖₁ (2π)^{-1/2} exp(-(β²/4)(-ω - 2‖H‖)²)` (Lemma 5.3(c) with `n = 1`, `b = ‖H‖`,
`E_min = -‖H‖`, and `1{H ≤ ‖H‖} = 1`). -/
theorem j8_tail_neg (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ω : ℝ)
    (hω : ω < -(2 * ‖H‖)) :
    ‖oft β H A ω‖ ≤ ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(β ^ 2 / 4 * (-ω - 2 * ‖H‖) ^ 2)) := by
  have h := lemma_5_3_c_api H A hH 1 β ‖H‖ (-‖H‖) hβ (norm_nonneg H) (j8_energy_lower H) ω
    (by rw [Nat.cast_one, mul_one]; linarith)
  have hP : specProj H (‖H‖ * ((1 : ℕ) : ℝ)) = 1 :=
    specProj_eq_one hH (by rw [Nat.cast_one, mul_one])
  have hexp : -‖H‖ - ‖H‖ * ((1 : ℕ) : ℝ) - ω = -ω - 2 * ‖H‖ := by
    rw [Nat.cast_one]; ring
  rw [hP, mul_one, hexp] at h
  exact h

/-- The two-sided frequency tail: for `|ω| > 2‖H‖`,
`‖Â(ω)‖ ≤ ‖A‖ ‖f‖₁ (2π)^{-1/2} exp(-(β²/4)(|ω| - 2‖H‖)²)`. Negative frequencies are the spectral
tail of Lemma 5.3(c); positive frequencies reduce to it for `-H` by time reversal. -/
theorem d56_oft_tail_pf (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ω : ℝ)
    (hω : 2 * ‖H‖ < |ω|) :
    ‖oft β H A ω‖ ≤ ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(β ^ 2 / 4 * (|ω| - 2 * ‖H‖) ^ 2)) := by
  rcases lt_or_ge ω 0 with hneg | hpos
  · rw [abs_of_neg hneg] at hω ⊢
    exact j8_tail_neg β hβ H A hH ω (by linarith)
  · rw [abs_of_nonneg hpos] at hω ⊢
    have h := j8_tail_neg β hβ (-H) A hH.neg (-ω) (by rw [norm_neg]; linarith)
    rw [norm_neg, neg_neg] at h
    rw [j8_oft_neg β H A ω]
    exact h

end PassiveMemory
