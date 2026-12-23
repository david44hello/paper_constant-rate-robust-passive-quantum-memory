-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor

/-! # Invariance of a stationary state under a solution of the master equation

If `Φ_t(X) - X = ∫₀ᵗ L_s(Φ_s(X)) ds` with `‖L_s‖ ≤ K` and `L_s(σ) = 0` for almost every `s ≥ 0`,
then `g(t) = Φ_t(σ) - σ` satisfies `g(t) = ∫₀ᵗ L_s(g(s)) ds`, hence `‖g(t)‖ ≤ K ∫₀ᵗ ‖g(s)‖ ds`.
Iterating this integral inequality (a Gronwall argument) from the bound
`‖g(s)‖ ≤ M = ∫₀ᵗ ‖L_u(Φ_u(σ))‖ du` gives `‖g(s)‖ ≤ M (K s)ᵏ / k!` for every `k`, so `g = 0`.
-/

public section
namespace PassiveMemory

open MeasureTheory Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The `k`-th Gronwall iterate integrates to the next one. -/
theorem h1_integral_step (K M s : ℝ) (k : ℕ) :
    ∫ u in (0 : ℝ)..s, K * (M * (K * u) ^ k / k.factorial) =
      M * (K * s) ^ (k + 1) / (k + 1).factorial := by
  have h : (fun u : ℝ => K * (M * (K * u) ^ k / k.factorial)) =
      fun u => (K * M * K ^ k / k.factorial) * u ^ k := by
    funext u
    rw [mul_pow]
    ring
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [h, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ,
    zero_pow (Nat.succ_ne_zero k)]
  push_cast
  field_simp
  ring

/-- A primitive is bounded on `[0, t]` by the integral of the norm over `[0, t]`. -/
theorem h1_base {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : ℝ → F) (t : ℝ) (hint : IntervalIntegrable f volume 0 t)
    (hg : ∀ s, 0 ≤ s → s ≤ t → g s = ∫ u in (0 : ℝ)..s, f u) :
    ∀ s, 0 ≤ s → s ≤ t → ‖g s‖ ≤ ∫ u in (0 : ℝ)..t, ‖f u‖ := by
  intro s hs hst
  rw [hg s hs hst]
  refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl hs hst
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint.norm

/-- Iterated Gronwall bound: `‖g(s)‖ ≤ M (K s)ᵏ / k!` on `[0, t]`. -/
theorem h1_iterate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : ℝ → F) (K M t : ℝ) (hK : 0 ≤ K)
    (hg : ∀ s, 0 ≤ s → s ≤ t → g s = ∫ u in (0 : ℝ)..s, f u)
    (hf : ∀ᵐ u ∂volume, 0 ≤ u → u ≤ t → ‖f u‖ ≤ K * ‖g u‖)
    (hM : ∀ s, 0 ≤ s → s ≤ t → ‖g s‖ ≤ M) (k : ℕ) :
    ∀ s, 0 ≤ s → s ≤ t → ‖g s‖ ≤ M * (K * s) ^ k / k.factorial := by
  induction k with
  | zero => intro s hs hst; simpa using hM s hs hst
  | succ k ih =>
    intro s hs hst
    rw [hg s hs hst, ← h1_integral_step]
    refine intervalIntegral.norm_integral_le_of_norm_le hs ?_ ?_
    · filter_upwards [hf] with u hu hmem
      have h0 : 0 ≤ u := hmem.1.le
      have hut : u ≤ t := hmem.2.trans hst
      exact (hu h0 hut).trans (mul_le_mul_of_nonneg_left (ih u h0 hut) hK)
    · exact (by fun_prop : Continuous fun u : ℝ => K * (M * (K * u) ^ k / k.factorial))
        |>.intervalIntegrable _ _

/-- Gronwall with zero initial data: the primitive vanishes at `t`. -/
theorem h1_vanish {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : ℝ → F) (K M t : ℝ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hg : ∀ s, 0 ≤ s → s ≤ t → g s = ∫ u in (0 : ℝ)..s, f u)
    (hf : ∀ᵐ u ∂volume, 0 ≤ u → u ≤ t → ‖f u‖ ≤ K * ‖g u‖)
    (hM : ∀ s, 0 ≤ s → s ≤ t → ‖g s‖ ≤ M) : g t = 0 := by
  have hlim : Tendsto (fun k : ℕ => M * ((K * t) ^ k / k.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (K * t)).const_mul M
  have hle : ‖g t‖ ≤ 0 := ge_of_tendsto' hlim fun k => by
    rw [← mul_div_assoc]
    exact h1_iterate f g K M t hK hg hf hM k t ht le_rfl
  exact norm_le_zero_iff.mp hle

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- Stationarity turns the generator bound into a bound in terms of `Φ_s(σ) - σ`. -/
theorem h1_ae_bound (σ : E →L[ℂ] E) (L Φ : ℝ → SuperOp E E) (Kb : ℝ)
    (hbound : ∀ᵐ s ∂volume, 0 ≤ s → ∀ X : E →L[ℂ] E, ‖L s X‖ ≤ Kb * ‖X‖)
    (hstat : ∀ᵐ s ∂volume, 0 ≤ s → L s σ = 0) :
    ∀ᵐ s ∂volume, 0 ≤ s → ‖L s (Φ s σ)‖ ≤ max Kb 0 * ‖Φ s σ - σ‖ := by
  filter_upwards [hbound, hstat] with s hb hs h0
  have hsplit : L s (Φ s σ) = L s (Φ s σ - σ) := by rw [map_sub, hs h0, sub_zero]
  rw [hsplit]
  exact (hb h0 _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

set_option linter.unusedSectionVars false in
/-- **Gibbs invariance from stationarity.** -/
theorem sec_4_2_gibbs_invariance_proof (σ : E →L[ℂ] E) (L Φ : ℝ → SuperOp E E) (Kb : ℝ)
    (hbound : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → ∀ X : E →L[ℂ] E, ‖L s X‖ ≤ Kb * ‖X‖)
    (hstat : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → L s σ = 0)
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (t : ℝ) (ht : 0 ≤ t) : Φ t σ = σ := by
  have hg : ∀ s, 0 ≤ s → s ≤ t →
      (fun u => Φ u σ - σ) s = ∫ u in (0 : ℝ)..s, (fun u => L u (Φ u σ)) u :=
    fun s hs _ => hgen σ s hs
  have hf : ∀ᵐ u ∂volume, 0 ≤ u → u ≤ t →
      ‖(fun u => L u (Φ u σ)) u‖ ≤ max Kb 0 * ‖(fun u => Φ u σ - σ) u‖ := by
    filter_upwards [h1_ae_bound σ L Φ Kb hbound hstat] with u hu h0 _ using hu h0
  have hM := h1_base _ _ t (hint σ t ht) hg
  exact sub_eq_zero.mp (h1_vanish _ _ (max Kb 0) _ t ht (le_max_right _ _) hg hf hM)

end PassiveMemory
