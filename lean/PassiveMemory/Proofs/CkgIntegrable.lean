-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.GaussFilter
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrability of the frequency integrands of the sampler generator -/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

set_option linter.unusedSectionVars false

/-- The Gaussian weight is measurable with values in `[0, 1]`. -/
theorem gammaG_measurable_bounded (β : ℝ) :
    Measurable (gammaG β) ∧ ∀ ω, 0 ≤ gammaG β ω ∧ gammaG β ω ≤ 1 := by
  refine ⟨(by unfold gammaG; fun_prop : Continuous (gammaG β)).measurable,
    fun ω => ⟨(Real.exp_pos _).le, ?_⟩⟩
  unfold gammaG
  rw [Real.exp_le_one_iff]
  have := sq_nonneg (β * ω + 1)
  linarith

/-- For `β > 0` the shifted-Metropolis weight is measurable with values in `[0, 1]`. -/
theorem gammaM_measurable_bounded (β : ℝ) (hβ : 0 < β) :
    Measurable (gammaM β) ∧ ∀ ω, 0 ≤ gammaM β ω ∧ gammaM β ω ≤ 1 := by
  refine ⟨(by unfold gammaM; fun_prop : Continuous (gammaM β)).measurable,
    fun ω => ⟨(Real.exp_pos _).le, ?_⟩⟩
  unfold gammaM
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hβ.le (le_max_right _ _)

/-! ## The time filter and the evolution -/

/-- The time filter is nonnegative. -/
theorem ci_filter_nonneg (β t : ℝ) : 0 ≤ ckgFilter β t :=
  div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-- The time filter is continuous. -/
theorem ci_filter_continuous (β : ℝ) : Continuous (ckgFilter β) :=
  gaussFilter_continuous β

/-- For `β > 0` the time filter is integrable. -/
theorem ci_filter_integrable {β : ℝ} (hβ : 0 < β) : Integrable (ckgFilter β) :=
  gaussFilter_integrable β hβ

/-- For `β > 0` the first absolute moment of the time filter is finite. -/
theorem ci_filter_abs_integrable {β : ℝ} (hβ : 0 < β) :
    Integrable fun t : ℝ => |t| * ckgFilter β t :=
  gaussFilter_abs_integrable β hβ

/-- The derivative of the time filter is `f'(t) = -(2t/β²) f(t)`. -/
theorem ci_filter_hasDerivAt (β t : ℝ) :
    HasDerivAt (ckgFilter β) (-(2 * t / β ^ 2) * ckgFilter β t) t := by
  have h := (((hasDerivAt_pow 2 t).neg.div_const (β ^ 2)).exp).div_const
    (Real.sqrt (β * Real.sqrt (Real.pi / 2)))
  show HasDerivAt (fun s => Real.exp (-(s ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (Real.pi / 2)))
    _ t
  convert h using 1
  simp only [ckgFilter, Pi.neg_apply]
  push_cast
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The phase `t ↦ e^{-iωt}` has derivative `-iω e^{-iωt}`. -/
theorem ci_phase_hasDerivAt (ω t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-((ω : ℂ) * s * Complex.I)))
      (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (-((ω : ℂ) * Complex.I))) t := by
  have h : HasDerivAt (fun s : ℝ => -((ω : ℂ) * s * Complex.I)) (-((ω : ℂ) * Complex.I)) t := by
    have h0 := ((((hasDerivAt_id t).ofReal_comp).const_mul (ω : ℂ)).mul_const Complex.I).neg
    exact h0.congr_deriv (by simp)
  exact h.cexp

/-- The phase `e^{-iωt}` has modulus one. -/
theorem ci_phase_norm (ω t : ℝ) : ‖Complex.exp (-((ω : ℂ) * t * Complex.I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- The conjugation `s ↦ e^{sK} A e^{-sK}` has derivative `K X - X K` at `X = e^{tK} A e^{-tK}`. -/
theorem ci_conj_hasDerivAt (K A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • K) * A * NormedSpace.exp ((-s) • K))
      (K * (NormedSpace.exp (t • K) * A * NormedSpace.exp ((-t) • K)) -
        NormedSpace.exp (t • K) * A * NormedSpace.exp ((-t) • K) * K) t := by
  have hneg : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • K))
      (NormedSpace.exp ((-t) • K) * (-K)) t := by
    simpa only [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-K) t
  have hpos : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • K))
      (K * NormedSpace.exp (t • K)) t :=
    hasDerivAt_exp_smul_const' K t
  convert (hpos.mul_const A).mul hneg using 1
  noncomm_ring

/-- The Heisenberg evolution has derivative `i [H, S(t)]`. -/
theorem ci_heis_hasDerivAt (H A : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (heis H A)
      ((Complex.I • H) * heis H A t - heis H A t * (Complex.I • H)) t := by
  have hfun : heis H A = fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) * A *
      NormedSpace.exp ((-s) • (Complex.I • H)) := funext (heis_eq H A)
  rw [heis_eq H A t, hfun]
  exact ci_conj_hasDerivAt _ A t

/-- The Heisenberg evolution is continuous in time. -/
theorem ci_heis_continuous (H A : E →L[ℂ] E) : Continuous (heis H A) :=
  continuous_iff_continuousAt.2 fun t => (ci_heis_hasDerivAt H A t).continuousAt

/-- For self-adjoint `H` the derivative of the evolution is bounded by `2 ‖H‖ ‖A‖`. -/
theorem ci_heis_deriv_norm {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (t : ℝ) :
    ‖(Complex.I • H) * heis H A t - heis H A t * (Complex.I • H)‖ ≤ 2 * ‖H‖ * ‖A‖ := by
  have hI : ‖Complex.I • H‖ = ‖H‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  calc _ ≤ ‖Complex.I • H‖ * ‖heis H A t‖ + ‖heis H A t‖ * ‖Complex.I • H‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = 2 * ‖H‖ * ‖A‖ := by rw [hI, norm_heis_eq hH]; ring

/-! ## Decay of the operator Fourier transform -/

/-- The integrand `e^{-iωt} f(t) S(t)` of the operator Fourier transform. -/
@[expose] noncomputable def ci_kernel (β : ℝ) (H A : E →L[ℂ] E) (ω t : ℝ) : E →L[ℂ] E :=
  (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t

/-- The operator Fourier transform is `(2π)^{-1/2}` times the integral of its integrand. -/
theorem ci_oft_eq (β : ℝ) (H A : E →L[ℂ] E) (ω : ℝ) :
    oft β H A ω = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • ∫ t : ℝ, ci_kernel β H A ω t :=
  rfl

section Decay

variable {β : ℝ} {H : E →L[ℂ] E}

/-- The norm of the integrand is `f(t) ‖A‖`. -/
theorem ci_kernel_norm (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ω t : ℝ) :
    ‖ci_kernel β H A ω t‖ = ckgFilter β t * ‖A‖ := by
  rw [ci_kernel, norm_smul, norm_mul, ci_phase_norm, Complex.norm_of_nonneg (ci_filter_nonneg β t),
    one_mul, norm_heis_eq hH]

/-- The integrand is jointly continuous in frequency and time. -/
theorem ci_kernel_continuous₂ (H A : E →L[ℂ] E) :
    Continuous fun p : ℝ × ℝ => ci_kernel β H A p.1 p.2 := by
  have h1 := ci_heis_continuous H A
  have h2 := ci_filter_continuous β
  unfold ci_kernel
  fun_prop

/-- The integrand is integrable in time. -/
theorem ci_kernel_integrable (hβ : 0 < β) (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ω : ℝ) :
    Integrable (ci_kernel β H A ω) :=
  Integrable.mono' ((ci_filter_integrable hβ).mul_const ‖A‖)
    ((ci_kernel_continuous₂ H A).comp (Continuous.prodMk_right ω)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (ci_kernel_norm hH A ω t).le)

/-- The norm of the integrand `e^{-iωt} f'(t) S(t)` produced by an integration by parts. -/
theorem ci_dkernel_norm (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ω t : ℝ) :
    ‖(Complex.exp (-((ω : ℂ) * t * Complex.I)) *
        ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • heis H A t‖ =
      2 / β ^ 2 * (|t| * ckgFilter β t) * ‖A‖ := by
  rw [norm_smul, norm_mul, ci_phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_heis_eq hH, abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (ci_filter_nonneg β t),
    abs_of_nonneg (sq_nonneg β), abs_two]
  ring

/-- The integrand `e^{-iωt} f'(t) S(t)` is integrable. -/
theorem ci_dkernel_integrable (hβ : 0 < β) (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ω : ℝ) :
    Integrable fun t : ℝ => (Complex.exp (-((ω : ℂ) * t * Complex.I)) *
        ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • heis H A t := by
  have h1 := ci_heis_continuous H A
  have h2 := ci_filter_continuous β
  exact Integrable.mono' (((ci_filter_abs_integrable hβ).const_mul (2 / β ^ 2)).mul_const ‖A‖)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (ci_dkernel_norm hH A ω t).le)

/-- The norm of the integrand `e^{-iωt} f(t) S'(t)` is at most `2 f(t) ‖H‖ ‖A‖`. -/
theorem ci_vkernel_norm_le (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ω t : ℝ) :
    ‖(Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) •
        ((Complex.I • H) * heis H A t - heis H A t * (Complex.I • H))‖ ≤
      ckgFilter β t * (2 * ‖H‖ * ‖A‖) := by
  rw [norm_smul, norm_mul, ci_phase_norm, one_mul, Complex.norm_of_nonneg (ci_filter_nonneg β t)]
  exact mul_le_mul_of_nonneg_left (ci_heis_deriv_norm hH A t) (ci_filter_nonneg β t)

/-- The integrand `e^{-iωt} f(t) S'(t)` is integrable. -/
theorem ci_vkernel_integrable (hβ : 0 < β) (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ω : ℝ) :
    Integrable fun t : ℝ => (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) •
        ((Complex.I • H) * heis H A t - heis H A t * (Complex.I • H)) := by
  have h1 := ci_heis_continuous H A
  have h2 := ci_filter_continuous β
  exact Integrable.mono' ((ci_filter_integrable hβ).mul_const _)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ci_vkernel_norm_le hH A ω t)

/-- The product rule for `e^{-iωt} f(t)` turns `u' S` into `-iω (u S) + e^{-iωt} f'(t) S`. -/
theorem ci_ibp_pointwise (β ω t : ℝ) (X : E →L[ℂ] E) :
    (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (-((ω : ℂ) * Complex.I)) * (ckgFilter β t : ℂ) +
        Complex.exp (-((ω : ℂ) * t * Complex.I)) * ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) •
        X =
      (-((ω : ℂ) * Complex.I)) •
          ((Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • X) +
        (Complex.exp (-((ω : ℂ) * t * Complex.I)) *
          ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • X := by
  rw [add_smul, smul_smul]
  congr 2
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Integration by parts in time: `iω ∫ e^{-iωt} f S = ∫ e^{-iωt} f S' + ∫ e^{-iωt} f' S`. -/
theorem ci_ibp (hβ : 0 < β) (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) • ∫ t : ℝ, ci_kernel β H A ω t =
      (∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) •
          ((Complex.I • H) * heis H A t - heis H A t * (Complex.I • H))) +
        ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) *
          ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • heis H A t := by
  have hK : Integrable fun t : ℝ =>
      (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t :=
    ci_kernel_integrable hβ hH A ω
  have hD := ci_dkernel_integrable hβ hH A ω
  have hV := ci_vkernel_integrable hβ hH A ω
  have hU : Integrable fun t : ℝ =>
      (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (-((ω : ℂ) * Complex.I)) *
          (ckgFilter β t : ℂ) +
        Complex.exp (-((ω : ℂ) * t * Complex.I)) *
          ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • heis H A t := by
    convert (hK.smul (-((ω : ℂ) * Complex.I))).add hD using 1
    funext t
    simp only [Pi.add_apply, Pi.smul_apply]
    exact ci_ibp_pointwise β ω t _
  have hu : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => Complex.exp (-((ω : ℂ) * s * Complex.I)) * (ckgFilter β s : ℂ))
      (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (-((ω : ℂ) * Complex.I)) *
          (ckgFilter β t : ℂ) +
        Complex.exp (-((ω : ℂ) * t * Complex.I)) *
          ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) t := fun t =>
    (ci_phase_hasDerivAt ω t).mul (ci_filter_hasDerivAt β t).ofReal_comp
  have h := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℂ) (fun t _ => hu t)
    (fun t _ => ci_heis_hasDerivAt H A t) hV hU hK
  have e1 : ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (-((ω : ℂ) * Complex.I)) *
          (ckgFilter β t : ℂ) +
        Complex.exp (-((ω : ℂ) * t * Complex.I)) *
          ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • heis H A t =
      (-((ω : ℂ) * Complex.I)) • (∫ t : ℝ, ci_kernel β H A ω t) +
        ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) *
          ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • heis H A t := by
    have hKs : Integrable fun t : ℝ => (-((ω : ℂ) * Complex.I)) •
        ((Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t) :=
      hK.smul (-((ω : ℂ) * Complex.I))
    calc _ = ∫ t : ℝ, ((-((ω : ℂ) * Complex.I)) •
            ((Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t) +
          (Complex.exp (-((ω : ℂ) * t * Complex.I)) *
            ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • heis H A t) := by
          congr 1
          funext t
          exact ci_ibp_pointwise β ω t _
      _ = _ := by
          rw [integral_add hKs hD, integral_smul]
          rfl
  have h' : (∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) •
          ((Complex.I • H) * heis H A t - heis H A t * (Complex.I • H))) =
      -∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (-((ω : ℂ) * Complex.I)) *
          (ckgFilter β t : ℂ) +
        Complex.exp (-((ω : ℂ) * t * Complex.I)) *
          ((-(2 * t / β ^ 2) * ckgFilter β t : ℝ) : ℂ)) • heis H A t := h
  rw [h', e1, neg_add, neg_smul, neg_neg, neg_add_cancel_right]

/-- The operator Fourier transform decays like `1 / (1 + |ω|)`. -/
theorem ci_kernel_decay (hβ : 0 < β) (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) :
    ∃ C, ∀ ω : ℝ, (1 + |ω|) * ‖∫ t : ℝ, ci_kernel β H A ω t‖ ≤ C := by
  refine ⟨(∫ t, ckgFilter β t * ‖A‖) + ((∫ t, ckgFilter β t * (2 * ‖H‖ * ‖A‖)) +
    ∫ t, 2 / β ^ 2 * (|t| * ckgFilter β t) * ‖A‖), fun ω => ?_⟩
  have h0 : ‖∫ t : ℝ, ci_kernel β H A ω t‖ ≤ ∫ t, ckgFilter β t * ‖A‖ :=
    norm_integral_le_of_norm_le ((ci_filter_integrable hβ).mul_const _)
      (Filter.Eventually.of_forall fun t => (ci_kernel_norm hH A ω t).le)
  have hn : ‖((ω : ℂ) * Complex.I) • ∫ t : ℝ, ci_kernel β H A ω t‖ =
      |ω| * ‖∫ t : ℝ, ci_kernel β H A ω t‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |ω| * ‖∫ t : ℝ, ci_kernel β H A ω t‖ ≤
      (∫ t, ckgFilter β t * (2 * ‖H‖ * ‖A‖)) + ∫ t, 2 / β ^ 2 * (|t| * ckgFilter β t) * ‖A‖ := by
    rw [← hn, ci_ibp hβ hH A ω]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_integral_le_of_norm_le ((ci_filter_integrable hβ).mul_const _)
        (Filter.Eventually.of_forall fun t => ci_vkernel_norm_le hH A ω t)
    · exact norm_integral_le_of_norm_le
        (((ci_filter_abs_integrable hβ).const_mul _).mul_const _)
        (Filter.Eventually.of_forall fun t => (ci_dkernel_norm hH A ω t).le)
  rw [add_mul, one_mul]
  linarith

/-- The operator Fourier transform is continuous in the frequency. -/
theorem ci_oft_continuous (hβ : 0 < β) (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) :
    Continuous (oft β H A) := by
  have hc : Continuous fun ω : ℝ => ∫ t : ℝ, ci_kernel β H A ω t :=
    continuous_of_dominated (bound := fun t => ckgFilter β t * ‖A‖)
      (fun ω => (ci_kernel_integrable hβ hH A ω).aestronglyMeasurable)
      (fun ω => Filter.Eventually.of_forall fun t => (ci_kernel_norm hH A ω t).le)
      ((ci_filter_integrable hβ).mul_const _)
      (Filter.Eventually.of_forall fun t =>
        (ci_kernel_continuous₂ H A).comp (Continuous.prodMk_left t))
  have he : oft β H A = fun ω => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • ∫ t : ℝ, ci_kernel β H A ω t :=
    funext (ci_oft_eq β H A)
  rw [he]
  exact hc.const_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)

/-- The norm of the operator Fourier transform is square integrable in the frequency. -/
theorem ci_oft_sq_integrable (hβ : 0 < β) (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) :
    Integrable fun ω : ℝ => ‖oft β H A ω‖ ^ 2 := by
  obtain ⟨C, hC⟩ := ci_kernel_decay hβ hH A
  set D := ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ * C with hDdef
  have hD : ∀ ω, (1 + |ω|) * ‖oft β H A ω‖ ≤ D := fun ω => by
    rw [ci_oft_eq, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg _)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (D ^ 2))
    ((ci_oft_continuous hβ hH A).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hpos : 0 < 1 + ω ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖oft β H A ω‖ ^ 2 * (1 + ω ^ 2) ≤ ‖oft β H A ω‖ ^ 2 * (1 + |ω|) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith [abs_nonneg ω, sq_abs ω]
    _ = ((1 + |ω|) * ‖oft β H A ω‖) ^ 2 := by ring
    _ ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) (hD ω) 2

end Decay

/-! ## The quadratic integrands -/

/-- A weight with values in `[0, 1]` does not increase norms. -/
theorem ci_weight_smul_norm_le {γ : ℝ → ℝ} (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (ω : ℝ) (Y : F) : ‖(γ ω : ℂ) • Y‖ ≤ ‖Y‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hγ ω).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hγ ω).2

/-- The value of the Lindblad-type superoperator `X ↦ L X L† - ½ {J† J, X}`. -/
theorem ci_term_apply (L J X : E →L[ℂ] E) :
    (sandwich L L - (1 / 2 : ℂ) •
        (LinearMap.mulLeft ℂ (star J * J) + LinearMap.mulRight ℂ (star J * J))) X =
      L * X * star L - (1 / 2 : ℂ) • (star J * J * X + X * (star J * J)) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rfl

/-- The superoperator `X ↦ L X L† - ½ {J† J, X}` has norm at most `2 ‖J‖²` when `‖L‖ = ‖J‖`. -/
theorem ci_term_norm_le (L J : E →L[ℂ] E) (hL : ‖L‖ = ‖J‖) :
    ‖LinearMap.toContinuousLinearMap (sandwich L L - (1 / 2 : ℂ) •
        (LinearMap.mulLeft ℂ (star J * J) + LinearMap.mulRight ℂ (star J * J)))‖ ≤ 2 * ‖J‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  rw [LinearMap.coe_toContinuousLinearMap', ci_term_apply]
  have h1 : ‖L * X * star L‖ ≤ ‖J‖ * ‖X‖ * ‖J‖ := by
    calc _ ≤ ‖L * X‖ * ‖star L‖ := norm_mul_le _ _
      _ ≤ ‖L‖ * ‖X‖ * ‖L‖ := by
          rw [norm_star]
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖J‖ * ‖X‖ * ‖J‖ := by rw [hL]
  have hJJ : ‖star J * J‖ ≤ ‖J‖ * ‖J‖ := by
    calc _ ≤ ‖star J‖ * ‖J‖ := norm_mul_le _ _
      _ = ‖J‖ * ‖J‖ := by rw [norm_star]
  have h2 : ‖star J * J * X‖ ≤ ‖J‖ * ‖J‖ * ‖X‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hJJ (norm_nonneg _))
  have h3 : ‖X * (star J * J)‖ ≤ ‖X‖ * (‖J‖ * ‖J‖) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hJJ (norm_nonneg _))
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h4 : ‖(1 / 2 : ℂ) • (star J * J * X + X * (star J * J))‖ ≤
      1 / 2 * (‖star J * J * X‖ + ‖X * (star J * J)‖) := by
    rw [norm_smul, hhalf]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  calc _ ≤ ‖L * X * star L‖ + ‖(1 / 2 : ℂ) • (star J * J * X + X * (star J * J))‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ‖J‖ ^ 2 * ‖X‖ := by nlinarith [norm_nonneg X, norm_nonneg J]

/-- The superoperator `X ↦ L X L† - ½ {J† J, X}` depends continuously on `L` and `J`. -/
theorem ci_term_continuous {L J : ℝ → E →L[ℂ] E} (hL : Continuous L) (hJ : Continuous J) :
    Continuous fun ω => LinearMap.toContinuousLinearMap (sandwich (L ω) (L ω) - (1 / 2 : ℂ) •
        (LinearMap.mulLeft ℂ (star (J ω) * J ω) + LinearMap.mulRight ℂ (star (J ω) * J ω))) := by
  rw [continuous_clm_apply]
  intro X
  simp only [LinearMap.coe_toContinuousLinearMap', ci_term_apply]
  fun_prop

/-- A weighted Lindblad-type integrand is integrable when `‖J‖²` is. -/
theorem ci_term_integrable {γ : ℝ → ℝ} (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1)
    {L J : ℝ → E →L[ℂ] E} (hL : Continuous L) (hJ : Continuous J) (hLJ : ∀ ω, ‖L ω‖ = ‖J ω‖)
    (hsq : Integrable fun ω => ‖J ω‖ ^ 2) :
    Integrable fun ω => (γ ω : ℂ) • LinearMap.toContinuousLinearMap (sandwich (L ω) (L ω) -
        (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (star (J ω) * J ω) +
          LinearMap.mulRight ℂ (star (J ω) * J ω))) :=
  Integrable.mono' (hsq.const_mul 2)
    (((Complex.continuous_ofReal.measurable.comp hγm).aestronglyMeasurable (μ := volume)).smul
      (ci_term_continuous hL hJ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω =>
      (ci_weight_smul_norm_le hγ ω _).trans (ci_term_norm_le _ _ (hLJ ω)))

/-- For `β > 0`, a self-adjoint `H` and a measurable weight `γ` with values in `[0, 1]`, the three
frequency integrands of the sampler generator are integrable: `γ(ω) Â(ω)† Â(ω)`, and `γ(ω)` times the
Lindblad term of `Â(ω)` in the Schrödinger and in the Heisenberg picture. -/
theorem ckg_integrable (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (γ : ℝ → ℝ)
    (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) :
    MeasureTheory.Integrable
        (fun ω : ℝ => (γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω)) ∧
      MeasureTheory.Integrable
        (fun ω : ℝ => ((γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTerm (oft β H A ω)) :
          (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E))) ∧
      MeasureTheory.Integrable
        (fun ω : ℝ => ((γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H A ω)) :
          (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E))) := by
  have hc := ci_oft_continuous hβ hH A
  have hsq := ci_oft_sq_integrable hβ hH A
  refine ⟨?_, ci_term_integrable hγm hγ hc hc (fun _ => rfl) hsq,
    ci_term_integrable hγm hγ (continuous_star.comp hc) hc (fun _ => norm_star _) hsq⟩
  refine Integrable.mono' hsq
    (((Complex.continuous_ofReal.measurable.comp hγm).aestronglyMeasurable (μ := volume)).smul
      ((continuous_star.comp hc).mul hc).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => (ci_weight_smul_norm_le hγ ω _).trans ?_)
  calc ‖star (oft β H A ω) * oft β H A ω‖ ≤ ‖star (oft β H A ω)‖ * ‖oft β H A ω‖ := norm_mul_le _ _
    _ = ‖oft β H A ω‖ ^ 2 := by rw [norm_star, sq]

end PassiveMemory
