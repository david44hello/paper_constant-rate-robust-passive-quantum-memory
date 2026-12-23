-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.SinhKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A `sinh`-kernel integral of a capped linear function

For `β > 0` and `x, c, a, b ≥ 0`, with `k(t) = 1 / (β sinh (2π t / β))`,
`∫_0^∞ k(t) min (c t, a + b t) dt ≤ c β e^{-x} + a (1 + x) + b β`.

Split at `t₀ = β e^{-x}`.
* On `(0, t₀]`: `min ≤ c t` and `sinh y ≥ y` give `k(t) t ≤ 1 / (2π)`, so the integrand is at most
  `c / (2π)` and this part is at most `c t₀ / (2π) ≤ c β e^{-x}`.
* On `(t₀, ∞)`: `min ≤ a + b t`. The substitution `y = 2π t / β` and `∫_s^∞ 1 / sinh ≤ log (1 + 2 / s)`
  bound `∫_{t₀}^∞ k` by `(1 / (2π)) log (1 + e^x / π) ≤ 1 + x`; and `y ≤ 4 e^{-y/2} sinh y` gives
  `t k(t) ≤ (2/π) e^{-π t / β}`, whose integral is at most `2 β / π² ≤ β`.
-/

public section

namespace PassiveMemory

open MeasureTheory Set
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-! ### Pointwise facts about the kernel -/

/-- The kernel denominator is positive for `t > 0`. -/
theorem j6_den_pos {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    0 < β * Real.sinh (2 * Real.pi * t / β) :=
  mul_pos hβ (Real.sinh_pos_iff.mpr (by positivity))

/-- `t / (β sinh (2π t / β)) ≤ 1 / (2π)` for `t > 0`, from `y ≤ sinh y`. -/
theorem j6_kernel_mul_le {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * t ≤ 1 / (2 * Real.pi) := by
  rw [inv_mul_le_iff₀ (j6_den_pos hβ ht)]
  have hs := sinhKernel_self_le_sinh (x := 2 * Real.pi * t / β) (by positivity)
  have hpi := Real.pi_pos
  have hβ0 := hβ.ne'
  have hpi0 := hpi.ne'
  have key : β * (2 * Real.pi * t / β) * (1 / (2 * Real.pi)) = t := by
    field_simp
  calc t = β * (2 * Real.pi * t / β) * (1 / (2 * Real.pi)) := key.symm
    _ ≤ β * Real.sinh (2 * Real.pi * t / β) * (1 / (2 * Real.pi)) := by gcongr

/-- `t / (β sinh (2π t / β)) ≤ (2/π) e^{-π t / β}` for `t > 0`, from `y ≤ 4 e^{-y/2} sinh y`. -/
theorem j6_kernel_mul_le_exp {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * t ≤
      2 / Real.pi * Real.exp (-(Real.pi / β) * t) := by
  rw [inv_mul_le_iff₀ (j6_den_pos hβ ht)]
  have hs := g3_self_le_four_exp_mul_sinh (x := 2 * Real.pi * t / β) (by positivity)
  have he : -(1 / 2) * (2 * Real.pi * t / β) = -(Real.pi / β) * t := by ring
  rw [he] at hs
  have hpi := Real.pi_pos
  have hβ0 := hβ.ne'
  have hpi0 := hpi.ne'
  have hc : 0 ≤ β / (2 * Real.pi) := by positivity
  have key : β / (2 * Real.pi) * (2 * Real.pi * t / β) = t := by
    field_simp
  calc t = β / (2 * Real.pi) * (2 * Real.pi * t / β) := key.symm
    _ ≤ β / (2 * Real.pi) * (4 * Real.exp (-(Real.pi / β) * t) *
          Real.sinh (2 * Real.pi * t / β)) := mul_le_mul_of_nonneg_left hs hc
    _ = β * Real.sinh (2 * Real.pi * t / β) * (2 / Real.pi * Real.exp (-(Real.pi / β) * t)) := by
          field_simp
          ring

/-- The capped linear function is nonnegative for `t ≥ 0`. -/
theorem j6_min_nonneg {c a b t : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 ≤ min (c * t) (a + b * t) :=
  le_min (mul_nonneg hc ht) (add_nonneg ha (mul_nonneg hb ht))

/-- The integrand is nonnegative for `t > 0`. -/
theorem j6_integrand_nonneg {β c a b t : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht : 0 < t) :
    0 ≤ (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t) :=
  mul_nonneg (inv_nonneg.mpr (j6_den_pos hβ ht).le) (j6_min_nonneg hc ha hb ht.le)

/-- Near zero the integrand is at most `c / (2π)`. -/
theorem j6_integrand_le_const {β c a b t : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (ht : 0 < t) :
    (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t) ≤
      c * (1 / (2 * Real.pi)) := by
  have hk := inv_nonneg.mpr (j6_den_pos hβ ht).le
  calc (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t)
      ≤ (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * (c * t) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hk
    _ = c * ((β * Real.sinh (2 * Real.pi * t / β))⁻¹ * t) := by ring
    _ ≤ c * (1 / (2 * Real.pi)) := mul_le_mul_of_nonneg_left (j6_kernel_mul_le hβ ht) hc

/-- Away from zero the integrand is at most `a k(t) + b (2/π) e^{-π t / β}`. -/
theorem j6_integrand_le_tail {β c a b t : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (ht : 0 < t) :
    (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t) ≤
      a * (β * Real.sinh (2 * Real.pi * t / β))⁻¹ +
        b * (2 / Real.pi * Real.exp (-(Real.pi / β) * t)) := by
  have hk := inv_nonneg.mpr (j6_den_pos hβ ht).le
  have hexp := mul_le_mul_of_nonneg_left (j6_kernel_mul_le_exp hβ ht) hb
  calc (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t)
      ≤ (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * (a + b * t) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hk
    _ = a * (β * Real.sinh (2 * Real.pi * t / β))⁻¹ +
          b * ((β * Real.sinh (2 * Real.pi * t / β))⁻¹ * t) := by ring
    _ ≤ a * (β * Real.sinh (2 * Real.pi * t / β))⁻¹ +
          b * (2 / Real.pi * Real.exp (-(Real.pi / β) * t)) := by linarith

/-- The integrand is measurable. -/
theorem j6_integrand_measurable (β c a b : ℝ) :
    Measurable fun t : ℝ => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t) := by
  have h1 : Continuous fun t : ℝ => β * Real.sinh (2 * Real.pi * t / β) := by fun_prop
  have h2 : Continuous fun t : ℝ => min (c * t) (a + b * t) :=
    (continuous_const.mul continuous_id').min
      (continuous_const.add (continuous_const.mul continuous_id'))
  exact h1.measurable.inv.mul h2.measurable

/-! ### The kernel on a tail `(t₀, ∞)` -/

/-- The kernel as a rescaled `1 / sinh`. -/
theorem j6_kernel_eq {β : ℝ} (t : ℝ) :
    (β * Real.sinh (2 * Real.pi * t / β))⁻¹ =
      β⁻¹ * (fun y => 1 / Real.sinh y) (2 * Real.pi / β * t) := by
  simp only [one_div]
  rw [mul_inv, show 2 * Real.pi * t / β = 2 * Real.pi / β * t by ring]

/-- The kernel is integrable on `(t₀, ∞)` for `t₀ > 0`. -/
theorem j6_kernel_integrableOn {β t₀ : ℝ} (hβ : 0 < β) (ht₀ : 0 < t₀) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹) (Ioi t₀) := by
  have hb : 0 < 2 * Real.pi / β := by positivity
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun y => 1 / Real.sinh y) t₀ hb).mpr
    (sinhKernel_tail_integrable (by positivity))
  exact IntegrableOn.congr_fun (h.const_mul β⁻¹) (fun t _ => (j6_kernel_eq t).symm)
    measurableSet_Ioi

/-- The substitution `y = 2π t / β` in the kernel integral over `(t₀, ∞)`. -/
theorem j6_kernel_integral {β t₀ : ℝ} (hβ : 0 < β) :
    ∫ t in Ioi t₀, (β * Real.sinh (2 * Real.pi * t / β))⁻¹ =
      1 / (2 * Real.pi) * ∫ y in Ioi (2 * Real.pi / β * t₀), 1 / Real.sinh y := by
  have hb : 0 < 2 * Real.pi / β := by positivity
  have hβ0 := hβ.ne'
  have hpi0 := Real.pi_pos.ne'
  simp_rw [j6_kernel_eq]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun y => 1 / Real.sinh y) t₀ hb,
    smul_eq_mul, ← mul_assoc]
  congr 1
  field_simp

/-- `∫_{t₀}^∞ k ≤ (1 / (2π)) log (1 + β / (π t₀))` for `t₀ > 0`. -/
theorem j6_kernel_tail {β t₀ : ℝ} (hβ : 0 < β) (ht₀ : 0 < t₀) :
    ∫ t in Ioi t₀, (β * Real.sinh (2 * Real.pi * t / β))⁻¹ ≤
      1 / (2 * Real.pi) * Real.log (1 + β / (Real.pi * t₀)) := by
  rw [j6_kernel_integral hβ]
  have hy : 0 < 2 * Real.pi / β * t₀ := by positivity
  have h := sinhKernel_tail hy
  have hβ0 := hβ.ne'
  have ht0 := ht₀.ne'
  have hpi0 := Real.pi_pos.ne'
  have heq : 2 / (2 * Real.pi / β * t₀) = β / (Real.pi * t₀) := by
    field_simp
  rw [heq] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `log (1 + e^x / π) ≤ 1 + x` for `x ≥ 0`. -/
theorem j6_log_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + Real.exp x / Real.pi) ≤ 1 + x := by
  have hE : 1 ≤ Real.exp x := Real.one_le_exp hx
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hdiv : Real.exp x / Real.pi ≤ Real.exp x := div_le_self (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right he (Real.exp_pos x).le
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  linarith

/-- The decay rate `-π / β` is negative. -/
theorem j6_neg_rate {β : ℝ} (hβ : 0 < β) : -(Real.pi / β) < 0 := by
  have := div_pos Real.pi_pos hβ
  linarith

/-- `∫_{t₀}^∞ e^{-π t / β} dt ≤ β / π` for `t₀ ≥ 0`. -/
theorem j6_exp_integral {β t₀ : ℝ} (hβ : 0 < β) (ht₀ : 0 ≤ t₀) :
    ∫ t in Ioi t₀, Real.exp (-(Real.pi / β) * t) ≤ β / Real.pi := by
  rw [integral_exp_mul_Ioi (j6_neg_rate hβ), neg_div_neg_eq]
  have hr : 0 < Real.pi / β := div_pos Real.pi_pos hβ
  have hE : Real.exp (-(Real.pi / β) * t₀) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.pi / β * t₀ := by positivity
    linarith
  calc Real.exp (-(Real.pi / β) * t₀) / (Real.pi / β) ≤ 1 / (Real.pi / β) := by gcongr
    _ = β / Real.pi := one_div_div _ _

/-! ### The two pieces of the integral -/

/-- The integrand is integrable on `(0, t₀]`: it is measurable and bounded by `c / (2π)`. -/
theorem j6_head_integrableOn {β c a b t₀ : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t))
      (Ioc 0 t₀) := by
  have hconst : IntegrableOn (fun _ : ℝ => c * (1 / (2 * Real.pi))) (Ioc 0 t₀) :=
    (continuous_const.integrableOn_Icc (a := 0) (b := t₀)).mono_set Ioc_subset_Icc_self
  refine hconst.mono' (j6_integrand_measurable β c a b).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (j6_integrand_nonneg hβ hc ha hb ht.1)]
  exact j6_integrand_le_const hβ hc ht.1

/-- The dominating function on `(t₀, ∞)` is integrable. -/
theorem j6_tail_dom_integrableOn {β a b t₀ : ℝ} (hβ : 0 < β) (ht₀ : 0 < t₀) :
    IntegrableOn (fun t => a * (β * Real.sinh (2 * Real.pi * t / β))⁻¹ +
      b * (2 / Real.pi * Real.exp (-(Real.pi / β) * t))) (Ioi t₀) :=
  ((j6_kernel_integrableOn hβ ht₀).const_mul a).add
    (((integrableOn_exp_mul_Ioi (j6_neg_rate hβ) t₀).const_mul (2 / Real.pi)).const_mul b)

/-- The integrand is integrable on `(t₀, ∞)` for `t₀ > 0`. -/
theorem j6_tail_integrableOn {β c a b t₀ : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht₀ : 0 < t₀) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t))
      (Ioi t₀) := by
  refine (j6_tail_dom_integrableOn (a := a) (b := b) hβ ht₀).mono'
    (j6_integrand_measurable β c a b).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : t₀ < t) => ?_
  have ht0 : 0 < t := ht₀.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (j6_integrand_nonneg hβ hc ha hb ht0)]
  exact j6_integrand_le_tail hβ hb ht0

/-- The integral over `(0, t₀]` is at most `c t₀ / (2π)`. -/
theorem j6_head_integral_le {β c a b t₀ : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht₀ : 0 ≤ t₀) :
    ∫ t in Ioc 0 t₀, (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t) ≤
      c * (1 / (2 * Real.pi)) * t₀ := by
  have hconst : IntegrableOn (fun _ : ℝ => c * (1 / (2 * Real.pi))) (Ioc 0 t₀) :=
    (continuous_const.integrableOn_Icc (a := 0) (b := t₀)).mono_set Ioc_subset_Icc_self
  calc _ ≤ ∫ t in Ioc 0 t₀, c * (1 / (2 * Real.pi)) :=
        setIntegral_mono_on (j6_head_integrableOn hβ hc ha hb) hconst measurableSet_Ioc
          fun t ht => j6_integrand_le_const hβ hc ht.1
    _ = c * (1 / (2 * Real.pi)) * t₀ := by
        rw [← intervalIntegral.integral_of_le ht₀, intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- The integral over `(t₀, ∞)` is at most `a (1/(2π)) log (1 + β/(π t₀)) + b (2/π)(β/π)`. -/
theorem j6_tail_integral_le {β c a b t₀ : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (ht₀ : 0 < t₀) :
    ∫ t in Ioi t₀, (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t) ≤
      a * (1 / (2 * Real.pi) * Real.log (1 + β / (Real.pi * t₀))) +
        b * (2 / Real.pi * (β / Real.pi)) := by
  have hk := j6_kernel_integrableOn hβ ht₀
  have he := integrableOn_exp_mul_Ioi (j6_neg_rate hβ) t₀
  calc _ ≤ ∫ t in Ioi t₀, (a * (β * Real.sinh (2 * Real.pi * t / β))⁻¹ +
        b * (2 / Real.pi * Real.exp (-(Real.pi / β) * t))) :=
        setIntegral_mono_on (j6_tail_integrableOn hβ hc ha hb ht₀)
          (j6_tail_dom_integrableOn hβ ht₀) measurableSet_Ioi
          fun t (ht : t₀ < t) => j6_integrand_le_tail hβ hb (ht₀.trans ht)
    _ = a * (∫ t in Ioi t₀, (β * Real.sinh (2 * Real.pi * t / β))⁻¹) +
          b * (2 / Real.pi * ∫ t in Ioi t₀, Real.exp (-(Real.pi / β) * t)) := by
        rw [integral_add (hk.const_mul a) ((he.const_mul (2 / Real.pi)).const_mul b),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ _ :=
        add_le_add (mul_le_mul_of_nonneg_left (j6_kernel_tail hβ ht₀) ha)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (j6_exp_integral hβ ht₀.le)
              (by positivity : (0 : ℝ) ≤ 2 / Real.pi)) hb)

/-- `(0, t₀]` and `(t₀, ∞)` are disjoint. -/
theorem j6_disjoint (t₀ : ℝ) : Disjoint (Ioc (0 : ℝ) t₀) (Ioi t₀) :=
  Set.disjoint_left.mpr fun _ ht1 ht2 => (not_lt.mpr ht1.2) ht2

/-- Elementary comparison of the three constants with the target bound. -/
theorem j6_constants {β x c a b : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    c * (1 / (2 * Real.pi)) * (β * Real.exp (-x)) +
        (a * (1 / (2 * Real.pi) * Real.log (1 + Real.exp x / Real.pi)) +
          b * (2 / Real.pi * (β / Real.pi))) ≤
      c * β * Real.exp (-x) + a * (1 + x) + b * β := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi2 : 2 ≤ Real.pi * Real.pi := by nlinarith
  have hinv : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hL0 : 0 ≤ Real.log (1 + Real.exp x / Real.pi) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hL := j6_log_le hx
  have hA : c * (1 / (2 * Real.pi)) * (β * Real.exp (-x)) ≤ c * β * Real.exp (-x) := by
    have h0 : 0 ≤ c * (β * Real.exp (-x)) := mul_nonneg hc (by positivity)
    nlinarith
  have hB : 1 / (2 * Real.pi) * Real.log (1 + Real.exp x / Real.pi) ≤ 1 + x := by
    nlinarith
  have hC : 2 / Real.pi * (β / Real.pi) ≤ β := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpi2 hβ.le]
  have hB' := mul_le_mul_of_nonneg_left hB ha
  have hC' := mul_le_mul_of_nonneg_left hC hb
  linarith

/-- The `sinh`-kernel integral of a capped linear function: for `β > 0` and `x, c, a, b ≥ 0`,
`t ↦ min (c t, a + b t) / (β sinh (2π t / β))` is integrable on `(0, ∞)` and its integral is at
most `c β e^{-x} + a (1 + x) + b β`. Split at `t₀ = β e^{-x}`: the part on `(0, t₀]` is at most
`c t₀ / (2π)`, the part on `(t₀, ∞)` at most `(a / (2π)) log (1 + e^x / π) + 2 b β / π²`. -/
theorem d56_cut_bound_pf (β x c a b : ℝ) (hβ : 0 < β) (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t) ≤
        c * β * Real.exp (-x) + a * (1 + x) + b * β := by
  have ht₀ : 0 < β * Real.exp (-x) := by positivity
  have hhead := j6_head_integrableOn (t₀ := β * Real.exp (-x)) hβ hc ha hb
  have htail := j6_tail_integrableOn hβ hc ha hb ht₀
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (β * Real.exp (-x)) ∪ Ioi (β * Real.exp (-x)) :=
    (Ioc_union_Ioi_eq_Ioi ht₀.le).symm
  refine ⟨by rw [hsplit]; exact hhead.union htail, ?_⟩
  rw [hsplit, setIntegral_union (j6_disjoint _) measurableSet_Ioi hhead htail]
  have h1 := j6_head_integral_le hβ hc ha hb ht₀.le
  have h2 := j6_tail_integral_le hβ hc ha hb ht₀
  have hβ0 := hβ.ne'
  have hpi0 := Real.pi_pos.ne'
  have h3 : β / (Real.pi * (β * Real.exp (-x))) = Real.exp x / Real.pi := by
    rw [Real.exp_neg]
    field_simp
  rw [h3] at h2
  linarith [j6_constants hβ hx hc ha hb]

end PassiveMemory
