-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.SinhKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A scalar `sinh`-kernel integral

For `β > 0` and `h ≥ 0`,
`∫_0^∞ min(2, 4 h t) / (β sinh(2π t / β)) dt ≤ 2 log(2 + β h)`, and the integrand is integrable
on `(0, ∞)`.

Split at `t₀ = β / (1 + β h)`. On `(0, t₀]` use `min ≤ 4 h t` and `sinh x ≥ x`: the integrand is at
most `2 h / π`, so this part is at most `2 β h / (π (1 + β h)) ≤ 2 / π`. On `(t₀, ∞)` use `min ≤ 2`
and substitute `x = 2π t / β`: this part is at most `(1/π) ∫_{x₀}^∞ 1 / sinh x dx` with
`x₀ = 2π / (1 + β h)`, hence at most `(1/π) log(1 + (1 + β h)/π) ≤ (1/π) log(2 + β h)`.
Finally `log(2 + β h) ≥ 1 - 1/(2 + β h) ≥ 1/2` and `π > 3` give
`2/π + (1/π) log(2 + β h) ≤ 2 log(2 + β h)`.
-/

public section

namespace PassiveMemory

open MeasureTheory Set
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The argument of `sinh` is linear in `t`. -/
lemma j5_arg (β t : ℝ) : 2 * Real.pi * t / β = 2 * Real.pi / β * t := by ring

/-- The kernel argument is positive for `t > 0`. -/
lemma j5_arg_pos {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) : 0 < 2 * Real.pi * t / β := by
  have := Real.pi_pos
  positivity

/-- The integrand is nonnegative on `(0, ∞)`. -/
lemma j5_nonneg {β h t : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (ht : 0 < t) :
    0 ≤ (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t) := by
  have hs : 0 < Real.sinh (2 * Real.pi * t / β) := Real.sinh_pos_iff.mpr (j5_arg_pos hβ ht)
  have hm : 0 ≤ min 2 (4 * h * t) := le_min (by norm_num) (by positivity)
  have : 0 < β * Real.sinh (2 * Real.pi * t / β) := mul_pos hβ hs
  positivity

/-- Near the origin: the integrand is at most `2 h / π` (`min ≤ 4 h t`, `x ≤ sinh x`). -/
lemma j5_le_const {β h t : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (ht : 0 < t) :
    (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t) ≤ 2 * h / Real.pi := by
  have hpi := Real.pi_pos
  have hx := j5_arg_pos hβ ht
  have hsx : 2 * Real.pi * t / β ≤ Real.sinh (2 * Real.pi * t / β) :=
    sinhKernel_self_le_sinh hx.le
  have hlow : 2 * Real.pi * t ≤ β * Real.sinh (2 * Real.pi * t / β) := by
    have h1 : β * (2 * Real.pi * t / β) = 2 * Real.pi * t := by field_simp
    calc 2 * Real.pi * t = β * (2 * Real.pi * t / β) := h1.symm
      _ ≤ β * Real.sinh (2 * Real.pi * t / β) := mul_le_mul_of_nonneg_left hsx hβ.le
  have hpos : 0 < 2 * Real.pi * t := by positivity
  calc (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t)
      ≤ (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * (4 * h * t) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr (hpos.le.trans hlow))
    _ ≤ (2 * Real.pi * t)⁻¹ * (4 * h * t) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hpos hlow) (by positivity)
    _ = 2 * h / Real.pi := by field_simp; ring

/-- Away from the origin: the integrand is at most `(2/β) / sinh(2π t / β)` (`min ≤ 2`). -/
lemma j5_le_tail {β h t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t) ≤
      2 / β * (1 / Real.sinh (2 * Real.pi / β * t)) := by
  have hs : 0 < Real.sinh (2 * Real.pi * t / β) := Real.sinh_pos_iff.mpr (j5_arg_pos hβ ht)
  calc (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t)
      ≤ (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr (mul_pos hβ hs).le)
    _ = 2 / β * (1 / Real.sinh (2 * Real.pi / β * t)) := by
        rw [j5_arg]; field_simp

/-- The integrand is measurable. -/
lemma j5_measurable (β h : ℝ) :
    Measurable (fun t : ℝ => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t)) := by
  have h1 : Measurable (fun t : ℝ => β * Real.sinh (2 * Real.pi * t / β)) :=
    (by fun_prop : Continuous (fun t : ℝ => β * Real.sinh (2 * Real.pi * t / β))).measurable
  have h2 : Measurable (fun t : ℝ => min 2 (4 * h * t)) :=
    (by fun_prop : Continuous (fun t : ℝ => min 2 (4 * h * t))).measurable
  exact h1.inv.mul h2

/-- Integrability on the bounded piece `(0, t₀]`. -/
lemma j5_int_head {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (t₀ : ℝ) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t))
      (Ioc 0 t₀) := by
  refine Measure.integrableOn_of_bounded (M := 2 * h / Real.pi) measure_Ioc_lt_top.ne
    (j5_measurable β h).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (j5_nonneg hβ hh ht.1)]
  exact j5_le_const hβ hh ht.1

/-- The dominating tail function `(2/β) / sinh(2π t / β)` is integrable on `(t₀, ∞)`, `t₀ > 0`. -/
lemma j5_tail_majorant_int {β t₀ : ℝ} (hβ : 0 < β) (ht₀ : 0 < t₀) :
    IntegrableOn (fun t => 2 / β * (1 / Real.sinh (2 * Real.pi / β * t))) (Ioi t₀) := by
  have hc : 0 < 2 * Real.pi / β := by have := Real.pi_pos; positivity
  have h1 : IntegrableOn (fun t => 1 / Real.sinh (2 * Real.pi / β * t)) (Ioi t₀) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x => 1 / Real.sinh x) t₀ hc).mpr
      (sinhKernel_tail_integrable (mul_pos hc ht₀))
  exact h1.const_mul (2 / β)

/-- Integrability on the tail `(t₀, ∞)`, `t₀ > 0`. -/
lemma j5_int_tail {β h t₀ : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (ht₀ : 0 < t₀) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t))
      (Ioi t₀) := by
  refine (j5_tail_majorant_int hβ ht₀).mono' (j5_measurable β h).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  have htpos : 0 < t := ht₀.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (j5_nonneg hβ hh htpos)]
  exact j5_le_tail hβ htpos

/-- The integral over `(0, t₀]` is at most `(2 h / π) t₀`. -/
lemma j5_head_le {β h t₀ : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (ht₀ : 0 ≤ t₀) :
    ∫ t in Ioc 0 t₀, (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t) ≤
      2 * h / Real.pi * t₀ := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := 2 * h / Real.pi)
    (f := fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t))
    (measure_Ioc_lt_top (a := (0 : ℝ)) (b := t₀)) fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (j5_nonneg hβ hh ht.1)]
      exact j5_le_const hβ hh ht.1
  rw [Real.volume_real_Ioc_of_le ht₀, sub_zero] at hb
  exact (Real.le_norm_self _).trans hb

/-- The integral over `(t₀, ∞)` is at most `(2/β) (β / (2π)) log(1 + 2 / (2π t₀ / β))`. -/
lemma j5_tail_le {β h t₀ : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (ht₀ : 0 < t₀) :
    ∫ t in Ioi t₀, (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t) ≤
      2 / β * ((2 * Real.pi / β)⁻¹ * Real.log (1 + 2 / (2 * Real.pi / β * t₀))) := by
  have hc : 0 < 2 * Real.pi / β := by have := Real.pi_pos; positivity
  have hmono := setIntegral_mono_on (j5_int_tail hβ hh ht₀) (j5_tail_majorant_int hβ ht₀)
    measurableSet_Ioi fun t ht => j5_le_tail (h := h) hβ (ht₀.trans ht)
  refine hmono.trans (le_of_eq_of_le (integral_const_mul _ _) ?_)
  have hsub := integral_comp_mul_left_Ioi (fun x => 1 / Real.sinh x) t₀ hc
  simp only [smul_eq_mul] at hsub
  rw [hsub]
  have htail := sinhKernel_tail (mul_pos hc ht₀)
  have hk : 0 ≤ (2 * Real.pi / β)⁻¹ := (inv_pos.mpr hc).le
  gcongr

/-- `log (2 + β h) ≥ 1/2`. -/
lemma j5_log_ge_half {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) : 1 / 2 ≤ Real.log (2 + β * h) := by
  have hbh : 0 ≤ β * h := mul_nonneg hβ.le hh
  have h1 := Real.one_sub_inv_le_log_of_pos (x := 2 + β * h) (by linarith)
  have h2 : (2 + β * h)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]

/-- The final arithmetic: the two pieces add up to at most `2 log(2 + β h)`. -/
lemma j5_arith {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    2 * h / Real.pi * (β / (1 + β * h)) +
        2 / β * ((2 * Real.pi / β)⁻¹ *
          Real.log (1 + 2 / (2 * Real.pi / β * (β / (1 + β * h))))) ≤
      2 * Real.log (2 + β * h) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hbh : 0 ≤ β * h := mul_nonneg hβ.le hh
  have e1 : 2 / β * (2 * Real.pi / β)⁻¹ = 1 / Real.pi := by field_simp
  have e2 : 2 / (2 * Real.pi / β * (β / (1 + β * h))) = (1 + β * h) / Real.pi := by
    field_simp
  have hP : 2 * h / Real.pi * (β / (1 + β * h)) ≤ 2 / Real.pi := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hpi]
    nlinarith
  have hq : (1 + β * h) / Real.pi ≤ 1 + β * h :=
    div_le_self (by positivity) (by linarith)
  have hL : Real.log (1 + (1 + β * h) / Real.pi) ≤ Real.log (2 + β * h) :=
    Real.log_le_log (by positivity) (by linarith)
  have hL2 := j5_log_ge_half hβ hh
  rw [← mul_assoc, e1, e2]
  have hfin : 2 / Real.pi + 1 / Real.pi * Real.log (2 + β * h) ≤ 2 * Real.log (2 + β * h) := by
    rw [show 2 / Real.pi + 1 / Real.pi * Real.log (2 + β * h) =
      (2 + Real.log (2 + β * h)) / Real.pi by ring, div_le_iff₀ hpi]
    nlinarith
  have hmid : 1 / Real.pi * Real.log (1 + (1 + β * h) / Real.pi) ≤
      1 / Real.pi * Real.log (2 + β * h) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  linarith

/-- The scalar `sinh`-kernel bound: for `β > 0` and `h ≥ 0`, the function
`t ↦ min(2, 4 h t) / (β sinh(2π t / β))` is integrable on `(0, ∞)` and its integral there is at
most `2 log(2 + β h)`. Split at `t₀ = β / (1 + β h)`: the part near `0` is at most `2/π` by
`x ≤ sinh x`, the tail is at most `(1/π) log(2 + β h)` by the tail bound of `1 / sinh`. -/
theorem d56_log_bound_pf (β h : ℝ) (hβ : 0 < β) (hh : 0 ≤ h) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t) ≤
        2 * Real.log (2 + β * h) := by
  have hbh : 0 ≤ β * h := mul_nonneg hβ.le hh
  have ht₀ : 0 < β / (1 + β * h) := by positivity
  have hU : Ioc 0 (β / (1 + β * h)) ∪ Ioi (β / (1 + β * h)) = Ioi 0 :=
    Ioc_union_Ioi_eq_Ioi ht₀.le
  have h1 := j5_int_head hβ hh (β / (1 + β * h))
  have h2 := j5_int_tail hβ hh ht₀
  refine ⟨hU ▸ h1.union h2, ?_⟩
  rw [← hU, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
  have hA := j5_head_le hβ hh ht₀.le
  have hB := j5_tail_le hβ hh ht₀
  have hC := j5_arith hβ hh
  linarith

end PassiveMemory
