-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The Gaussian time filter

For `β > 0` the time filter is `f β t = exp (-t² / β²) / √(β √(π / 2))`, and its entire
extension is `F z = exp (-z² / β²) / √(β √(π / 2))`. We prove:

* `∫ f² = 1` (`gaussFilter_sq_integral`);
* `∫ f = √(√(2π) β)` (`gaussFilter_integral`);
* `∫ |t| f = β / √π · ∫ f ≤ β ∫ f` (`gaussFilter_abs_moment`, `gaussFilter_abs_moment_le`);
* `∫ f² t² = β² / 4` (`gaussFilter_second_moment`);
* positivity and continuity of `f`, differentiability of `F`;
* `‖F (t + i τ)‖ = exp (τ² / β²) f t` (`gaussFilter_norm_shift`);
* the Fourier transform `∫ e^{-i ν t} f t dt = √(√(2π) β) exp (-β² ν² / 4)` (`gaussFilter_fourier`)
  and the shifted-contour identity (`gaussFilter_contour`).

Each integral identity comes with the matching integrability statement. -/

public section
namespace PassiveMemory

open MeasureTheory Set
open scoped Real

/-! ## The filter and elementary facts -/

/-- The Gaussian time filter. -/
@[expose] noncomputable def g1_filter (β t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))

/-- The entire extension of the Gaussian time filter. -/
@[expose] noncomputable def g1_filterC (β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))

theorem g1_filter_def (β t : ℝ) :
    g1_filter β t = Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) := rfl

theorem g1_filterC_def (β : ℝ) (z : ℂ) :
    g1_filterC β z = Complex.exp (-(z ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) := rfl

theorem g1_norm_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.sqrt (β * Real.sqrt (π / 2)) :=
  Real.sqrt_pos.mpr (mul_pos hβ (Real.sqrt_pos.mpr (by positivity)))

theorem g1_norm_sq {β : ℝ} (hβ : 0 < β) :
    Real.sqrt (β * Real.sqrt (π / 2)) ^ 2 = β * Real.sqrt (π / 2) :=
  Real.sq_sqrt (by positivity)

/-- Rescaling under a square root: `√(x / (c / β²)) = β √(x / c)`. -/
theorem g1_sqrt_div {β : ℝ} (hβ : 0 < β) (x c : ℝ) :
    Real.sqrt (x / (c / β ^ 2)) = β * Real.sqrt (x / c) := by
  rw [div_div_eq_mul_div, mul_comm x, mul_div_assoc, Real.sqrt_mul (sq_nonneg β),
    Real.sqrt_sq hβ.le]

theorem g1_filter_eq {β : ℝ} (t : ℝ) :
    g1_filter β t = Real.exp (-(1 / β ^ 2) * t ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) := by
  rw [g1_filter_def]
  congr 2
  ring

theorem g1_filter_sq {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    g1_filter β t ^ 2 = Real.exp (-(2 / β ^ 2) * t ^ 2) / (β * Real.sqrt (π / 2)) := by
  rw [g1_filter_def, div_pow, g1_norm_sq hβ, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem g1_filter_pos {β : ℝ} (hβ : 0 < β) (t : ℝ) : 0 < g1_filter β t :=
  div_pos (Real.exp_pos _) (g1_norm_pos hβ)

/-- The normalized integral, before simplification of the constant. -/
theorem g1_integral_raw {β : ℝ} (hβ : 0 < β) :
    ∫ t, g1_filter β t = β * Real.sqrt π / Real.sqrt (β * Real.sqrt (π / 2)) := by
  simp_rw [g1_filter_eq]
  rw [integral_div, integral_gaussian, g1_sqrt_div hβ, div_one]

/-- The constant `β √π / √(β √(π / 2))` equals `√(√(2π) β)`. -/
theorem g1_ratio {β : ℝ} (hβ : 0 < β) :
    β * Real.sqrt π / Real.sqrt (β * Real.sqrt (π / 2)) = Real.sqrt (Real.sqrt (2 * π) * β) := by
  have hN := g1_norm_pos hβ
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (by positivity) hN), ← sq, div_pow,
    g1_norm_sq hβ, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sqrt_div' π zero_le_two,
    Real.sqrt_mul zero_le_two, div_eq_iff (by positivity)]
  conv_lhs => rw [← Real.mul_self_sqrt Real.pi_pos.le]
  field_simp

/-! ## The `L²` norm and the integral -/

theorem gaussFilter_sq_integrable (β : ℝ) (hβ : 0 < β) :
    Integrable fun t : ℝ => (Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) ^ 2 := by
  change Integrable fun t : ℝ => g1_filter β t ^ 2
  simp_rw [g1_filter_sq hβ]
  exact (integrable_exp_neg_mul_sq (by positivity)).div_const _

theorem gaussFilter_sq_integral (β : ℝ) (hβ : 0 < β) :
    ∫ t, (Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) ^ 2 = 1 := by
  change ∫ t, g1_filter β t ^ 2 = 1
  simp_rw [g1_filter_sq hβ]
  rw [integral_div, integral_gaussian, g1_sqrt_div hβ, div_self (by positivity)]

theorem gaussFilter_integrable (β : ℝ) (hβ : 0 < β) :
    Integrable fun t : ℝ => Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) := by
  change Integrable fun t : ℝ => g1_filter β t
  simp_rw [g1_filter_eq]
  exact (integrable_exp_neg_mul_sq (by positivity)).div_const _

theorem gaussFilter_integral (β : ℝ) (hβ : 0 < β) :
    ∫ t, Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) =
      Real.sqrt (Real.sqrt (2 * π) * β) := by
  change ∫ t, g1_filter β t = _
  rw [g1_integral_raw hβ, g1_ratio hβ]

/-! ## The first absolute moment -/

theorem g1_Ioi_first {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2) = 1 / (2 * b) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) two_pos (by norm_num) hb
  simp only [Real.rpow_one, Real.rpow_two] at h
  rw [h, show (-(1 + 1) / 2 : ℝ) = -1 by norm_num, show ((1 + 1) / 2 : ℝ) = 1 by norm_num,
    Real.rpow_neg_one, Real.Gamma_one]
  ring

theorem g1_abs_gauss {b : ℝ} (hb : 0 < b) : ∫ x, |x| * Real.exp (-b * x ^ 2) = 1 / b := by
  have h := integral_comp_abs (f := fun x => x * Real.exp (-b * x ^ 2))
  simp only [sq_abs] at h
  rw [h, g1_Ioi_first hb]
  ring

theorem g1_abs_integral_raw {β : ℝ} (hβ : 0 < β) :
    ∫ t, |t| * g1_filter β t = β ^ 2 / Real.sqrt (β * Real.sqrt (π / 2)) := by
  simp_rw [g1_filter_eq, ← mul_div_assoc]
  rw [integral_div, g1_abs_gauss (by positivity), one_div_one_div]

theorem gaussFilter_abs_integrable (β : ℝ) (hβ : 0 < β) :
    Integrable fun t : ℝ =>
      |t| * (Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) := by
  change Integrable fun t : ℝ => |t| * g1_filter β t
  simp_rw [g1_filter_eq, ← mul_div_assoc]
  refine Integrable.div_const ?_ _
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / β ^ 2) (by positivity)).norm
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

theorem gaussFilter_abs_moment (β : ℝ) (hβ : 0 < β) :
    ∫ t, |t| * (Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) =
      β / Real.sqrt π * ∫ t, Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) := by
  change ∫ t, |t| * g1_filter β t = β / Real.sqrt π * ∫ t, g1_filter β t
  have hN := g1_norm_pos hβ
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  rw [g1_abs_integral_raw hβ, g1_integral_raw hβ]
  field_simp

theorem gaussFilter_abs_moment_le (β : ℝ) (hβ : 0 < β) :
    ∫ t, |t| * (Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) ≤
      β * ∫ t, Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) := by
  rw [gaussFilter_abs_moment β hβ]
  have h1 : 1 ≤ Real.sqrt π :=
    Real.one_le_sqrt.mpr (by linarith [Real.one_le_pi_div_two, Real.pi_pos])
  have hI : 0 ≤ ∫ t, Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) :=
    integral_nonneg fun t => (g1_filter_pos hβ t).le
  exact mul_le_mul_of_nonneg_right (div_le_self hβ.le h1) hI

/-! ## The second moment of `f²` -/

theorem g1_Ioi_second {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      Real.sqrt π / (4 * b * Real.sqrt b) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) two_pos (by norm_num) hb
  simp only [Real.rpow_two] at h
  rw [h, show (-(2 + 1) / 2 : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add hb,
    Real.rpow_neg_one, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow,
    show ((2 + 1) / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem g1_sq_gauss {b : ℝ} (hb : 0 < b) :
    ∫ x, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt π / (2 * b * Real.sqrt b) := by
  have h := integral_comp_abs (f := fun x => x ^ 2 * Real.exp (-b * x ^ 2))
  simp only [sq_abs] at h
  rw [h, g1_Ioi_second hb]
  ring

theorem g1_filter_sq_mul {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    g1_filter β t ^ 2 * t ^ 2 =
      t ^ 2 * Real.exp (-(2 / β ^ 2) * t ^ 2) / (β * Real.sqrt (π / 2)) := by
  rw [g1_filter_sq hβ]
  ring

theorem gaussFilter_second_integrable (β : ℝ) (hβ : 0 < β) :
    Integrable fun t : ℝ =>
      (Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) ^ 2 * t ^ 2 := by
  change Integrable fun t : ℝ => g1_filter β t ^ 2 * t ^ 2
  simp_rw [g1_filter_sq_mul hβ]
  refine Integrable.div_const ?_ _
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 2 / β ^ 2) (by positivity)
    (s := 2) (by norm_num)
  simpa only [Real.rpow_two] using h

theorem gaussFilter_second_moment (β : ℝ) (hβ : 0 < β) :
    ∫ t, (Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) ^ 2 * t ^ 2 =
      β ^ 2 / 4 := by
  change ∫ t, g1_filter β t ^ 2 * t ^ 2 = _
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  simp_rw [g1_filter_sq_mul hβ]
  rw [integral_div, g1_sq_gauss (by positivity), Real.sqrt_div' 2 (sq_nonneg β),
    Real.sqrt_sq hβ.le, Real.sqrt_div' π zero_le_two]
  field_simp
  norm_num

/-! ## Positivity, continuity, differentiability -/

theorem gaussFilter_pos (β : ℝ) (hβ : 0 < β) (t : ℝ) :
    0 < Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) :=
  g1_filter_pos hβ t

theorem gaussFilter_continuous (β : ℝ) :
    Continuous fun t : ℝ => Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) := by
  fun_prop

theorem gaussFilterC_differentiable (β : ℝ) :
    Differentiable ℂ fun z : ℂ =>
      Complex.exp (-(z ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) := by
  fun_prop

/-! ## The modulus on horizontal lines -/

theorem g1_exponent_shift {β : ℝ} (hβ : 0 < β) (t τ : ℝ) :
    -(((t : ℂ) + τ * Complex.I) ^ 2) / (β : ℂ) ^ 2 =
      (((τ ^ 2 - t ^ 2) / β ^ 2 : ℝ) : ℂ) + ((-(2 * t * τ) / β ^ 2 : ℝ) : ℂ) * Complex.I := by
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  push_cast
  linear_combination (norm := skip) (-((τ : ℂ) ^ 2 / (β : ℂ) ^ 2)) * Complex.I_sq
  field_simp
  ring

theorem g1_norm_shift {β : ℝ} (hβ : 0 < β) (t τ : ℝ) :
    ‖g1_filterC β (t + τ * Complex.I)‖ = Real.exp (τ ^ 2 / β ^ 2) * g1_filter β t := by
  rw [g1_filterC_def, norm_div, Complex.norm_exp, g1_exponent_shift hβ, Complex.norm_real,
    Real.norm_of_nonneg (g1_norm_pos hβ).le, g1_filter_def, ← mul_div_assoc, ← Real.exp_add,
    Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  congr 2
  ring

theorem gaussFilter_norm_shift (β : ℝ) (hβ : 0 < β) (t τ : ℝ) :
    ‖Complex.exp (-((t + τ * Complex.I) ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))‖ =
      Real.exp (τ ^ 2 / β ^ 2) *
        (Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) :=
  g1_norm_shift hβ t τ

/-! ## Fourier transform and the shifted contour -/

/-- `x ^ (1 / 2)` for a nonnegative real `x`, as a complex power, is `√x`. -/
theorem g1_cpow_half {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

/-- Completing the square in the exponent along the line `Im z = τ`. -/
theorem g1_contour_integrand {β : ℝ} (hβ : 0 < β) (ν τ t : ℝ) :
    Complex.exp (-(ν * (t + τ * Complex.I)) * Complex.I) * g1_filterC β (t + τ * Complex.I) =
      Complex.exp (-((1 / β ^ 2 : ℝ) : ℂ) *
          (t + ((τ + ν * β ^ 2 / 2 : ℝ) : ℂ) * Complex.I) ^ 2) *
        (Complex.exp ((-(β ^ 2 * ν ^ 2) / 4 : ℝ)) / Real.sqrt (β * Real.sqrt (π / 2))) := by
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  rw [g1_filterC_def, ← mul_div_assoc, ← mul_div_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (norm := skip) ((ν : ℂ) ^ 2 * (β : ℂ) ^ 2 / 4) * Complex.I_sq
  field_simp
  ring

theorem g1_contour_integrable {β : ℝ} (hβ : 0 < β) (ν τ : ℝ) :
    Integrable fun t : ℝ =>
      Complex.exp (-(ν * (t + τ * Complex.I)) * Complex.I) * g1_filterC β (t + τ * Complex.I) := by
  simp_rw [g1_contour_integrand hβ ν τ]
  exact (GaussianFourier.integrable_cexp_neg_mul_sq_add_real_mul_I
    (by rw [Complex.ofReal_re]; positivity) _).mul_const _

/-- The value of the integral along the line `Im z = τ`; it does not depend on `τ`. -/
theorem g1_contour_value {β : ℝ} (hβ : 0 < β) (ν τ : ℝ) :
    ∫ t : ℝ,
        Complex.exp (-(ν * (t + τ * Complex.I)) * Complex.I) * g1_filterC β (t + τ * Complex.I) =
      ((β * Real.sqrt π / Real.sqrt (β * Real.sqrt (π / 2)) *
        Real.exp (-(β ^ 2 * ν ^ 2) / 4) : ℝ) : ℂ) := by
  simp_rw [g1_contour_integrand hβ ν τ]
  rw [integral_mul_const, GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
    (by rw [Complex.ofReal_re]; positivity), ← Complex.ofReal_div,
    g1_cpow_half (by positivity), g1_sqrt_div hβ, div_one]
  push_cast
  ring

theorem g1_filterC_ofReal (β t : ℝ) : g1_filterC β t = (g1_filter β t : ℂ) := by
  rw [g1_filterC_def, g1_filter_def]
  push_cast
  rfl

theorem gaussFilter_fourier_integrable (β : ℝ) (hβ : 0 < β) (ν : ℝ) :
    Integrable fun t : ℝ => Complex.exp (-(ν * t) * Complex.I) *
      ((Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) : ℝ) : ℂ) := by
  have h := g1_contour_integrable hβ ν 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, g1_filterC_ofReal] at h
  exact h

theorem gaussFilter_fourier (β : ℝ) (hβ : 0 < β) (ν : ℝ) :
    ∫ t : ℝ, Complex.exp (-(ν * t) * Complex.I) *
        ((Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) : ℝ) : ℂ) =
      ((Real.sqrt (Real.sqrt (2 * π) * β) * Real.exp (-(β ^ 2 * ν ^ 2) / 4) : ℝ) : ℂ) := by
  have h := g1_contour_value hβ ν 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, g1_filterC_ofReal] at h
  rw [← g1_ratio hβ]
  exact h

theorem gaussFilter_contour_integrable (β : ℝ) (hβ : 0 < β) (ν τ : ℝ) :
    Integrable fun t : ℝ => Complex.exp (-(ν * (t + τ * Complex.I)) * Complex.I) *
      (Complex.exp (-((t + τ * Complex.I) ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) :=
  g1_contour_integrable hβ ν τ

theorem gaussFilter_contour (β : ℝ) (hβ : 0 < β) (ν τ : ℝ) :
    ∫ t : ℝ, Complex.exp (-(ν * (t + τ * Complex.I)) * Complex.I) *
        (Complex.exp (-((t + τ * Complex.I) ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2))) =
      ∫ t : ℝ, Complex.exp (-(ν * t) * Complex.I) *
        ((Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (π / 2)) : ℝ) : ℂ) := by
  have h0 := g1_contour_value hβ ν 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, g1_filterC_ofReal] at h0
  exact (g1_contour_value hβ ν τ).trans h0.symm

end PassiveMemory
