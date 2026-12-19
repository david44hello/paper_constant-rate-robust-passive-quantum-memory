-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The sine-over-hyperbolic-sine kernel

For every real `u`,
`∫ x in (0, ∞), sin (u x) / sinh x = (π / 2) tanh (π u / 2)`.

Route: for `x > 0`, `1 / sinh x = 2 ∑_{j ≥ 0} exp (-(2 j + 1) x)`; integrating term by term
(dominated convergence) with `∫_0^∞ sin (u x) exp (-a x) dx = u / (a² + u²)` gives
`2 u ∑_j 1 / ((2 j + 1)² + u²)`, and the partial-fraction series of the hyperbolic tangent,
obtained from the cotangent series at an imaginary point together with the duplication
formula `tanh y = 2 coth (2 y) - coth y`, identifies the sum.

We also record the tail bound `∫ x in (a, ∞), 1 / sinh x ≤ log (1 + 2 / a)` for `a > 0`.
-/

public section
namespace PassiveMemory

open Real MeasureTheory Set Filter Topology

/-! ### Elementary bounds -/

/-- `x ≤ sinh x` for `x ≥ 0`. -/
theorem sinhKernel_self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x :=
  Real.self_le_sinh_iff.mpr hx

/-- `x ≤ 4 exp (-x / 2) sinh x` for `x ≥ 0`. -/
theorem g3_self_le_four_exp_mul_sinh {x : ℝ} (hx : 0 ≤ x) :
    x ≤ 4 * Real.exp (-(1 / 2) * x) * Real.sinh x := by
  set s := Real.exp (x / 2) with hs_def
  have hs1 : 1 ≤ s := Real.one_le_exp (by linarith)
  have hxs : x ≤ 2 * (s - 1) := by
    have := Real.add_one_le_exp (x / 2)
    linarith
  have hs0 : 0 < s := Real.exp_pos _
  have hexp : Real.exp x = s ^ 2 := by
    rw [hs_def, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexpn : Real.exp (-x) = (s ^ 2)⁻¹ := by rw [Real.exp_neg, hexp]
  have hexph : Real.exp (-(1 / 2) * x) = s⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [Real.sinh_eq, hexp, hexpn, hexph]
  have key : 4 * s⁻¹ * ((s ^ 2 - (s ^ 2)⁻¹) / 2) = 2 * s - 2 / s ^ 3 := by
    field_simp; ring
  rw [key]
  have h3 : 2 / s ^ 3 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (n := 3) hs1]
  linarith

/-! ### The geometric expansion of `1 / sinh` -/

/-- For `x > 0`, `1 / sinh x = 2 ∑_{j ≥ 0} exp (-(2 j + 1) x)`. -/
theorem g3_one_div_sinh_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => 2 * Real.exp (-((2 * (j : ℝ) + 1) * x))) (1 / Real.sinh x) := by
  set t := Real.exp (-x) with ht_def
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t) (by nlinarith)).mul_left (2 * t)
  have hterm : ∀ j : ℕ, 2 * Real.exp (-((2 * (j : ℝ) + 1) * x)) = 2 * t * (t ^ 2) ^ j := by
    intro j
    rw [ht_def, ← pow_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  have hval : 1 / Real.sinh x = 2 * t * (1 - t ^ 2)⁻¹ := by
    have hx' : Real.exp x = t⁻¹ := by rw [ht_def, Real.exp_neg, inv_inv]
    rw [Real.sinh_eq, hx', ← ht_def]
    have : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp
  rw [hval]
  simpa only [hterm] using hg

/-! ### The Laplace transform of the sine -/

lemma g3_sin_mul_exp_eq_im (u a x : ℝ) :
    Real.sin (u * x) * Real.exp (-(a * x)) =
      (Complex.exp ((-(a : ℂ) + u * Complex.I) * x)).im := by
  rw [Complex.exp_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring_nf

/-- `t ↦ sin (u t) exp (-a t)` is integrable on `(0, ∞)` for `a > 0`. -/
theorem g3_laplace_integrable (u : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => Real.sin (u * x) * Real.exp (-(a * x))) (Ioi 0) := by
  have hc : (-(a : ℂ) + u * Complex.I).re < 0 := by simp [ha]
  have := (integrableOn_exp_mul_complex_Ioi hc 0).im
  simpa only [RCLike.im_to_complex, ← g3_sin_mul_exp_eq_im] using this

/-- `∫_0^∞ sin (u t) exp (-a t) dt = u / (a² + u²)` for `a > 0`. -/
theorem g3_laplace_sin (u : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi 0, Real.sin (u * x) * Real.exp (-(a * x)) = u / (a ^ 2 + u ^ 2) := by
  have hc : (-(a : ℂ) + u * Complex.I).re < 0 := by simp [ha]
  simp_rw [g3_sin_mul_exp_eq_im]
  have h := integral_im (integrableOn_exp_mul_complex_Ioi hc 0)
  simp only [RCLike.im_to_complex] at h
  rw [h, integral_exp_mul_complex_Ioi hc 0]
  have hn : a ^ 2 + u ^ 2 ≠ 0 := by positivity
  simp [Complex.div_im, Complex.normSq_apply]
  field_simp

/-! ### The partial-fraction series of the hyperbolic tangent -/

/-- The hyperbolic cotangent series:
`π coth (π v) - 1 / v = ∑_{n ≥ 1} 2 v / (v² + n²)` for `v ≠ 0`. -/
lemma g3_cotTerm_imag {v : ℝ} (hv : v ≠ 0) (m : ℝ) :
    1 / ((v : ℂ) * Complex.I - m) + 1 / ((v : ℂ) * Complex.I + m) =
      -Complex.I * ((2 * v / (v ^ 2 + m ^ 2) : ℝ) : ℂ) := by
  have him : ∀ w : ℂ, w.im = v → w ≠ 0 := fun w hw h =>
    hv (by rw [← hw, h, Complex.zero_im])
  have h1 : (v : ℂ) * Complex.I - m ≠ 0 := him _ (by simp)
  have h2 : (v : ℂ) * Complex.I + m ≠ 0 := him _ (by simp)
  have hpos : 0 < v ^ 2 + m ^ 2 :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 hv)))
      (sq_nonneg m)
  have h3 : (v : ℂ) ^ 2 + (m : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  have hsq : ((v : ℂ) * Complex.I) ^ 2 = -(v : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [div_add_div _ _ h1 h2,
    show 1 * ((v : ℂ) * Complex.I + m) + ((v : ℂ) * Complex.I - m) * 1 =
      2 * ((v : ℂ) * Complex.I) by ring,
    show ((v : ℂ) * Complex.I - m) * ((v : ℂ) * Complex.I + m) =
      ((v : ℂ) * Complex.I) ^ 2 - (m : ℂ) ^ 2 by ring, hsq,
    show -(v : ℂ) ^ 2 - (m : ℂ) ^ 2 = -((v : ℂ) ^ 2 + (m : ℂ) ^ 2) by ring]
  push_cast
  field_simp

lemma g3_div_mul_I (x y : ℂ) : x / (y * Complex.I) = -Complex.I * (x / y) := by
  rw [show x / (y * Complex.I) = x / y * Complex.I⁻¹ by ring, Complex.inv_I]
  ring

lemma g3_cot_imag (v : ℝ) :
    (π : ℂ) * Complex.cot (π * ((v : ℂ) * Complex.I)) - 1 / ((v : ℂ) * Complex.I) =
      -Complex.I * ((π * Real.cosh (π * v) / Real.sinh (π * v) - 1 / v : ℝ) : ℂ) := by
  have harg : (π : ℂ) * ((v : ℂ) * Complex.I) = ((π * v : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one]
  generalize ((Real.cosh (π * v) : ℝ) : ℂ) = A
  generalize ((Real.sinh (π * v) : ℝ) : ℂ) = B
  rw [g3_div_mul_I, g3_div_mul_I]
  ring

theorem g3_coth_series {v : ℝ} (hv : v ≠ 0) :
    HasSum (fun n : ℕ => 2 * v / (v ^ 2 + ((n : ℝ) + 1) ^ 2))
      (π * Real.cosh (π * v) / Real.sinh (π * v) - 1 / v) := by
  have hz : (v : ℂ) * Complex.I ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp at this
    exact hv (by linarith)
  have hs : HasSum (fun n => cotTerm ((v : ℂ) * Complex.I) n)
      ((π : ℂ) * Complex.cot (π * ((v : ℂ) * Complex.I)) - 1 / ((v : ℂ) * Complex.I)) := by
    rw [cot_series_rep' hz]; exact (summable_cotTerm hz).hasSum
  rw [g3_cot_imag] at hs
  have hterm : ∀ n : ℕ, cotTerm ((v : ℂ) * Complex.I) n =
      -Complex.I * ((2 * v / (v ^ 2 + ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
    intro n
    have := g3_cotTerm_imag hv ((n : ℝ) + 1)
    simp only [cotTerm]
    push_cast at this ⊢
    exact this
  simp only [hterm] at hs
  have hs2 := hs.mul_left Complex.I
  simp only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at hs2
  exact Complex.hasSum_ofReal.mp hs2

/-- The series `∑_{n ≥ 1} 1 / (v² + n²) = (π coth (π v) - 1 / v) / (2 v)` for `v ≠ 0`. -/
lemma g3_inv_series {v : ℝ} (hv : v ≠ 0) :
    HasSum (fun n : ℕ => 1 / (v ^ 2 + ((n : ℝ) + 1) ^ 2))
      ((π * Real.cosh (π * v) / Real.sinh (π * v) - 1 / v) / (2 * v)) := by
  have h := (g3_coth_series hv).div_const (2 * v)
  convert h using 1
  funext n
  have : v ^ 2 + ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp

/-- The duplication formula `2 coth (2 y) - coth y = tanh y`, in the form needed below. -/
lemma g3_tanh_value {u : ℝ} (hu : u ≠ 0) :
    2 * u * ((π * Real.cosh (π * u) / Real.sinh (π * u) - 1 / u) / (2 * u) -
      (π * Real.cosh (π * (u / 2)) / Real.sinh (π * (u / 2)) - 1 / (u / 2)) /
        (2 * (u / 2)) / 4) = π / 2 * Real.tanh (π * u / 2) := by
  obtain ⟨y, hy⟩ : ∃ y, y = π * u / 2 := ⟨_, rfl⟩
  have h1 : π * u = 2 * y := by rw [hy]; ring
  have h2 : π * (u / 2) = y := by rw [hy]; ring
  have hy0 : y ≠ 0 := by rw [hy]; positivity
  have hs : Real.sinh y ≠ 0 := fun h => hy0 (Real.sinh_eq_zero.mp h)
  have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  rw [← hy, h2, h1, Real.cosh_two_mul, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- Sum over the odd integers:
`∑_{j ≥ 0} 2 u / ((2 j + 1)² + u²) = (π / 2) tanh (π u / 2)`. -/
theorem g3_tanh_series (u : ℝ) :
    HasSum (fun j : ℕ => 2 * u / ((2 * (j : ℝ) + 1) ^ 2 + u ^ 2))
      (π / 2 * Real.tanh (π * u / 2)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hall := g3_inv_series hu
  have hu2 : u / 2 ≠ 0 := div_ne_zero hu two_ne_zero
  have hodd : HasSum (fun k : ℕ => 1 / (u ^ 2 + (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2))
      ((π * Real.cosh (π * (u / 2)) / Real.sinh (π * (u / 2)) - 1 / (u / 2)) /
        (2 * (u / 2)) / 4) := by
    have h := (g3_inv_series hu2).div_const 4
    convert h using 1
    funext k
    have : (u / 2) ^ 2 + ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have : u ^ 2 + (2 * (k : ℝ) + 1 + 1) ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have heven_s : Summable (fun k : ℕ => 1 / (u ^ 2 + (((2 * k : ℕ) : ℝ) + 1) ^ 2)) :=
    hall.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have heq := (HasSum.even_add_odd (f := fun n : ℕ => 1 / (u ^ 2 + ((n : ℝ) + 1) ^ 2))
    heven_s.hasSum hodd).unique hall
  have heven : HasSum (fun k : ℕ => 1 / (u ^ 2 + (((2 * k : ℕ) : ℝ) + 1) ^ 2))
      ((π * Real.cosh (π * u) / Real.sinh (π * u) - 1 / u) / (2 * u) -
        (π * Real.cosh (π * (u / 2)) / Real.sinh (π * (u / 2)) - 1 / (u / 2)) /
          (2 * (u / 2)) / 4) := by
    rw [← heq, add_sub_cancel_right]; exact heven_s.hasSum
  rw [← g3_tanh_value hu]
  convert heven.mul_left (2 * u) using 1
  funext j
  push_cast
  ring

/-! ### The kernel identity -/

/-- `x ↦ sin (u x) / sinh x` is integrable on `(0, ∞)`. -/
theorem sinhKernel_integrable (u : ℝ) :
    IntegrableOn (fun x => Real.sin (u * x) / Real.sinh x) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun x => 4 * |u| * Real.exp (-(1 / 2) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (by fun_prop : Measurable fun x : ℝ => Real.sin (u * x) / Real.sinh x
      ).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_
    have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hsh, div_le_iff₀ hsh]
    calc |Real.sin (u * x)| ≤ |u| * x := by
          simpa [abs_mul, abs_of_pos hx] using Real.abs_sin_le_abs (x := u * x)
      _ ≤ |u| * (4 * Real.exp (-(1 / 2) * x) * Real.sinh x) :=
          mul_le_mul_of_nonneg_left (g3_self_le_four_exp_mul_sinh hx.le) (abs_nonneg u)
      _ = 4 * |u| * Real.exp (-(1 / 2) * x) * Real.sinh x := by ring

/-- The kernel identity
`∫_0^∞ sin (u x) / sinh x dx = (π / 2) tanh (π u / 2)`. -/
lemma g3_term_hasSum (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 2 * (Real.sin (u * x) * Real.exp (-((2 * (n : ℝ) + 1) * x))))
      (Real.sin (u * x) / Real.sinh x) := by
  convert (g3_one_div_sinh_hasSum hx).mul_left (Real.sin (u * x)) using 1
  · funext n; ring
  · ring

lemma g3_term_norm_hasSum (u : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => ‖2 * (Real.sin (u * x) * Real.exp (-((2 * (n : ℝ) + 1) * x)))‖)
      ‖Real.sin (u * x) / Real.sinh x‖ := by
  have hsh : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  convert (g3_one_div_sinh_hasSum hx).mul_left |Real.sin (u * x)| using 1
  · funext n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_two]
    ring
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos hsh]; ring

lemma g3_term_integral (u : ℝ) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), 2 * (Real.sin (u * x) * Real.exp (-((2 * (n : ℝ) + 1) * x))) =
      2 * u / ((2 * (n : ℝ) + 1) ^ 2 + u ^ 2) := by
  rw [integral_const_mul, g3_laplace_sin u (by positivity)]
  ring

theorem sinhKernel_integral (u : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.sin (u * x) / Real.sinh x =
      π / 2 * Real.tanh (π * u / 2) := by
  have hsum := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (n : ℕ) (x : ℝ) =>
      2 * (Real.sin (u * x) * Real.exp (-((2 * (n : ℝ) + 1) * x))))
    (f := fun x => Real.sin (u * x) / Real.sinh x)
    (fun n x => ‖2 * (Real.sin (u * x) * Real.exp (-((2 * (n : ℝ) + 1) * x)))‖)
    (fun n => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => Eventually.of_forall fun x => le_rfl)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (g3_term_norm_hasSum u hx).summable)
    ((sinhKernel_integrable u).norm.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        ((g3_term_norm_hasSum u hx).tsum_eq).symm))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => g3_term_hasSum u hx)
  simp only [g3_term_integral] at hsum
  exact hsum.unique (g3_tanh_series u)

/-! ### The tail of `1 / sinh` -/

/-- An antiderivative of `1 / sinh` on `(0, ∞)`:
`log (1 - 2 / (exp x + 1)) = log tanh (x / 2)`. -/
lemma g3_tail_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (1 - 2 / (Real.exp y + 1))) (1 / Real.sinh x) x := by
  have hE : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hE1 : Real.exp x + 1 ≠ 0 := by positivity
  have hin : HasDerivAt (fun y => 1 - 2 / (Real.exp y + 1))
      (2 * Real.exp x / (Real.exp x + 1) ^ 2) x := by
    have h1 := ((Real.hasDerivAt_exp x).add_const 1).inv hE1
    have h2 := (h1.const_mul 2).const_sub 1
    convert h2 using 1
    · funext y; simp [div_eq_mul_inv]
    · field_simp
  have hpos : 1 - 2 / (Real.exp x + 1) ≠ 0 := by
    have : 2 / (Real.exp x + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    exact ne_of_gt (by linarith)
  refine (hin.log hpos).congr_deriv ?_
  have hE0 : Real.exp x - 1 ≠ 0 := by linarith
  have hEp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hE2 : Real.exp x ^ 2 - 1 ≠ 0 := by nlinarith
  have hq : 1 - 2 / (Real.exp x + 1) = (Real.exp x - 1) / (Real.exp x + 1) := by
    field_simp; ring
  have hsh : Real.sinh x = (Real.exp x ^ 2 - 1) / (2 * Real.exp x) := by
    rw [Real.sinh_eq, Real.exp_neg]; field_simp
  rw [hq, hsh]
  field_simp
  ring

lemma g3_tail_tendsto :
    Tendsto (fun y => Real.log (1 - 2 / (Real.exp y + 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y => Real.exp y + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 Real.tendsto_exp_atTop
  have h2 : Tendsto (fun y => 1 - 2 / (Real.exp y + 1)) atTop (𝓝 1) := by
    simpa using (h1.const_div_atTop 2).const_sub 1
  have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  rw [Real.log_one] at h3
  exact h3

/-- `1 / sinh` is integrable on `(a, ∞)` for `a > 0`. -/
theorem sinhKernel_tail_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => 1 / Real.sinh x) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x hx => g3_tail_hasDerivAt (ha.trans_le hx))
    (fun x hx => by
      have : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (ha.trans hx)
      positivity) g3_tail_tendsto

/-- The tail bound `∫_a^∞ 1 / sinh x dx ≤ log (1 + 2 / a)` for `a > 0`. -/
theorem sinhKernel_tail {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi a, 1 / Real.sinh x ≤ Real.log (1 + 2 / a) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x hx => g3_tail_hasDerivAt (ha.trans_le hx))
    (fun x hx => (one_div_pos.mpr (Real.sinh_pos_iff.mpr (ha.trans hx))).le) g3_tail_tendsto]
  have hE : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hE0 : Real.exp a - 1 ≠ 0 := by linarith
  have hq : 1 - 2 / (Real.exp a + 1) = (Real.exp a - 1) / (Real.exp a + 1) := by
    field_simp; ring
  have hEa : a ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  rw [hq, zero_sub, ← Real.log_inv, inv_div]
  have hpos : 0 < (Real.exp a + 1) / (Real.exp a - 1) := div_pos (by positivity) (by linarith)
  refine Real.log_le_log hpos ?_
  rw [show (Real.exp a + 1) / (Real.exp a - 1) = 1 + 2 / (Real.exp a - 1) by field_simp; ring]
  gcongr

end PassiveMemory
