-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.CKG
public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.DecoderChannel
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PassiveMemory.Proofs.CkgTail
public import PassiveMemory.Proofs.GaussFilter
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.Spectral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Integral

/-! # The frequency mass of the operator Fourier transform -/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

section Auxiliary

open MeasureTheory Set

/-- The phase factor `e^{-iωt}` has modulus one. -/
theorem cm_norm_phase (ω t : ℝ) : ‖Complex.exp (-((ω : ℂ) * t * Complex.I))‖ = 1 := by
  rw [show -((ω : ℂ) * t * Complex.I) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [FiniteDimensional ℂ E] in
/-- Heisenberg evolution is continuous in time. -/
theorem cm_continuous_heis (H S : E →L[ℂ] E) : Continuous fun t : ℝ => heis H S t := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  unfold heis
  fun_prop

omit [FiniteDimensional ℂ E] in
/-- The integrand of the operator Fourier transform has norm `|f(t)| ‖A‖`. -/
theorem cm_norm_integrand {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (β ω t : ℝ) :
    ‖(Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t‖ =
      |ckgFilter β t| * ‖A‖ := by
  rw [norm_smul, norm_mul, cm_norm_phase, Complex.norm_real, Real.norm_eq_abs, norm_heis_eq hH,
    one_mul]

omit [FiniteDimensional ℂ E] in
/-- The operator Fourier transform is bounded by `‖A‖ ‖f‖₁ (2π)^{-1/2}`. -/
theorem cm_norm_oft_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (β ω : ℝ) :
    ‖oft β H A ω‖ ≤ ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold oft filtTransform
  rw [norm_smul]
  have hc : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hI := norm_integral_le_integral_norm (μ := volume)
    (fun t : ℝ => (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t)
  simp only [cm_norm_integrand hH] at hI
  rw [integral_mul_const] at hI
  rw [hc]
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq ?_)
  ring

omit [FiniteDimensional ℂ E] in
/-- The same bound holds after a spectral projection on the right. -/
theorem cm_g_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) (β ω x : ℝ) :
    ‖oft β H A ω * specProj H x‖ ≤
      ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ := by
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_specProj_le H x) (norm_nonneg _)).trans ?_
  rw [mul_one]
  exact cm_norm_oft_le hH A β ω

omit [FiniteDimensional ℂ E] in
/-- For `β > 0` the operator Fourier transform is continuous in the frequency. -/
theorem cm_continuous_oft {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) {β : ℝ}
    (hβ : 0 < β) : Continuous fun ω => oft β H A ω := by
  have hf : Continuous fun t => ckgFilter β t := gaussFilter_continuous β
  have hheis := cm_continuous_heis H A
  have hbd : Integrable fun t => |ckgFilter β t| * ‖A‖ :=
    (gaussFilter_integrable β hβ).abs.mul_const _
  have hint : Continuous fun ω : ℝ =>
      ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • heis H A t := by
    refine continuous_of_dominated (bound := fun t => |ckgFilter β t| * ‖A‖) (fun ω => ?_)
      (fun ω => Filter.Eventually.of_forall fun t => (cm_norm_integrand hH A β ω t).le)
      hbd (Filter.Eventually.of_forall fun t => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) •
          heis H A t).aestronglyMeasurable
    · fun_prop
  unfold oft filtTransform
  exact hint.const_smul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)

/-- Both transition weights are continuous, take values in `[0, 1]`, and are at most `e^{-βω}`. -/
theorem cm_gamma_props {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ} (hγ : γ = gammaG β ∨ γ = gammaM β) :
    Continuous γ ∧ (∀ ω, 0 ≤ γ ω) ∧ (∀ ω, γ ω ≤ 1) ∧ (∀ ω, γ ω ≤ Real.exp (-β * ω)) := by
  rcases hγ with rfl | rfl
  · refine ⟨?_, fun ω => (Real.exp_pos _).le, fun ω => ?_, fun ω => ?_⟩
    · show Continuous fun ω => Real.exp (-((β * ω + 1) ^ 2) / 2)
      fun_prop
    · show Real.exp (-((β * ω + 1) ^ 2) / 2) ≤ 1
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg (β * ω + 1)]
    · show Real.exp (-((β * ω + 1) ^ 2) / 2) ≤ Real.exp (-β * ω)
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg (β * ω)]
  · refine ⟨?_, fun ω => (Real.exp_pos _).le, fun ω => ?_, fun ω => ?_⟩
    · show Continuous fun ω => Real.exp (-(β * max (ω + 1 / (2 * β)) 0))
      exact Real.continuous_exp.comp (continuous_const.mul
        ((continuous_id.add continuous_const).max continuous_const)).neg
    · show Real.exp (-(β * max (ω + 1 / (2 * β)) 0)) ≤ 1
      rw [Real.exp_le_one_iff]
      have h1 := le_max_right (ω + 1 / (2 * β)) 0
      have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
      linarith
    · show Real.exp (-(β * max (ω + 1 / (2 * β)) 0)) ≤ Real.exp (-β * ω)
      rw [Real.exp_le_exp]
      have h0 : 0 < 1 / (2 * β) := by positivity
      have h1 : ω ≤ max (ω + 1 / (2 * β)) 0 := le_trans (by linarith) (le_max_left _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
      linarith

/-- The dominating function is integrable. -/
theorem cm_dom_integrable {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    Integrable fun w => Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) + (Icc a 0).indicator 1 w +
      (Ioi 0).indicator (fun x => Real.exp (-β * x)) w := by
  have h1 : Integrable fun w => Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) :=
    (integrable_exp_neg_mul_sq (b := β ^ 2 / 8) (by positivity)).comp_sub_right a
  have h2 : Integrable fun w => (Icc a 0).indicator (1 : ℝ → ℝ) w :=
    continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have h3 : Integrable fun w => (Ioi 0).indicator (fun x => Real.exp (-β * x)) w :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) 0).integrable_indicator measurableSet_Ioi
  have h12 : Integrable fun w =>
      Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) + (Icc a 0).indicator (1 : ℝ → ℝ) w := h1.add h2
  exact h12.add h3

/-- The integral of the dominating function is at most `-a + 8/β` when `a ≤ 0`. -/
theorem cm_dom_integral_le {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : a ≤ 0) :
    ∫ w, (Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) + (Icc a 0).indicator 1 w +
      (Ioi 0).indicator (fun x => Real.exp (-β * x)) w) ≤ -a + 8 / β := by
  have h1 : Integrable fun w => Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) :=
    (integrable_exp_neg_mul_sq (b := β ^ 2 / 8) (by positivity)).comp_sub_right a
  have h2 : Integrable fun w => (Icc a 0).indicator (1 : ℝ → ℝ) w :=
    continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have h3 : Integrable fun w => (Ioi 0).indicator (fun x => Real.exp (-β * x)) w :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) 0).integrable_indicator measurableSet_Ioi
  have h12 : Integrable fun w =>
      Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) + (Icc a 0).indicator (1 : ℝ → ℝ) w := h1.add h2
  have hk1 : ∫ w, Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) = Real.sqrt (Real.pi / (β ^ 2 / 8)) :=
    (integral_sub_right_eq_self (fun x => Real.exp (-(β ^ 2 / 8) * x ^ 2)) a).trans
      (integral_gaussian (β ^ 2 / 8))
  have hk2 : ∫ w, (Icc a 0).indicator (1 : ℝ → ℝ) w = -a := by
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le ha]
    ring
  have hk3 : ∫ w, (Ioi 0).indicator (fun x => Real.exp (-β * x)) w = 1 / β := by
    rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (neg_neg_of_pos hβ), mul_zero,
      Real.exp_zero, neg_div_neg_eq]
  have hs : Real.sqrt (Real.pi / (β ^ 2 / 8)) ≤ 7 / β := by
    rw [Real.sqrt_le_left (by positivity), div_div_eq_mul_div, div_pow]
    gcongr
    nlinarith [Real.pi_le_four]
  rw [integral_add h12 h3, integral_add h1 h2, hk1, hk2, hk3]
  have h7 : 7 / β + 1 / β = 8 / β := by ring
  linarith

/-- Pointwise domination of `γ g^p` by `c^p` times the dominating function. -/
theorem cm_pointwise {β c p a w γw g : ℝ} (hp : 1 / 2 ≤ p) (hc : 0 ≤ c)
    (hγ1 : γw ≤ 1) (hγe : γw ≤ Real.exp (-β * w)) (hg0 : 0 ≤ g) (hgc : g ≤ c)
    (htail : w < a → g ≤ c * Real.exp (-(β ^ 2 / 4 * (a - w) ^ 2))) :
    γw * g ^ p ≤ c ^ p * (Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) + (Icc a 0).indicator 1 w +
      (Ioi 0).indicator (fun x => Real.exp (-β * x)) w) := by
  have hp0 : 0 ≤ p := by linarith
  have hgp : g ^ p ≤ c ^ p := Real.rpow_le_rpow hg0 hgc hp0
  have hcp : 0 ≤ c ^ p := Real.rpow_nonneg hc p
  have hk1 : 0 ≤ Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) := (Real.exp_pos _).le
  have hk2 : 0 ≤ (Icc a 0).indicator (1 : ℝ → ℝ) w :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) w
  have hk3 : 0 ≤ (Ioi 0).indicator (fun x => Real.exp (-β * x)) w :=
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) w
  have hγg : γw * g ^ p ≤ g ^ p := mul_le_of_le_one_left (Real.rpow_nonneg hg0 p) hγ1
  rcases lt_or_ge w a with hwa | haw
  · have hexp : -(β ^ 2 / 4 * (a - w) ^ 2) * p ≤ -(β ^ 2 / 8) * (w - a) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg β) (sq_nonneg (a - w))) (sub_nonneg.2 hp)]
    have h1 : g ^ p ≤ c ^ p * Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) := by
      calc g ^ p ≤ (c * Real.exp (-(β ^ 2 / 4 * (a - w) ^ 2))) ^ p :=
            Real.rpow_le_rpow hg0 (htail hwa) hp0
        _ = c ^ p * Real.exp (-(β ^ 2 / 4 * (a - w) ^ 2) * p) := by
            rw [Real.mul_rpow hc (Real.exp_pos _).le, ← Real.exp_mul]
        _ ≤ c ^ p * Real.exp (-(β ^ 2 / 8) * (w - a) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hcp
    refine hγg.trans (h1.trans (mul_le_mul_of_nonneg_left ?_ hcp))
    linarith
  · rcases le_or_gt w 0 with hw0 | hw0
    · have hind : (Icc a 0).indicator (1 : ℝ → ℝ) w = 1 := by
        rw [Set.indicator_of_mem (show w ∈ Icc a 0 from ⟨haw, hw0⟩), Pi.one_apply]
      refine hγg.trans (hgp.trans ?_)
      rw [hind]
      nlinarith
    · have hind : (Ioi 0).indicator (fun x => Real.exp (-β * x)) w = Real.exp (-β * w) :=
        Set.indicator_of_mem (show w ∈ Ioi 0 from hw0) _
      have h1 : γw * g ^ p ≤ Real.exp (-β * w) * c ^ p :=
        mul_le_mul hγe hgp (Real.rpow_nonneg hg0 p) (Real.exp_pos _).le
      rw [hind]
      nlinarith

end Auxiliary

/-- **Corollary 5.4** (frequency mass): let `H` be self-adjoint with `E_min ≥ -ε n` (`ε ≥ 0`),
`β > 0`, `γ ∈ {γ_G, γ_M}`, `b ≥ 0` and `p ∈ {1/2, 1}`. Then `ω ↦ γ(ω) ‖Â(ω) Q_b‖^p` is integrable
and `∫ γ(ω) ‖Â(ω) Q_b‖^p dω ≤ (‖A‖ ‖f‖₁ (2π)^{-1/2})^p ((b + ε) n + 8/β)`. -/
theorem cor_5_4_proof (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (n : ℕ) (β b ε p : ℝ) (hβ : 0 < β)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hEmin : ∀ v : E, -(ε * n) * ‖v‖ ^ 2 ≤ (⟪v, H v⟫_ℂ).re)
    (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β) (hp : p = 1 / 2 ∨ p = 1) :
    MeasureTheory.Integrable (fun ω => γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p) ∧
      ∫ ω : ℝ, γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p ≤
        (‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ^ p *
          ((b + ε) * n + 8 / β) := by
  have hp' : 1 / 2 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  obtain ⟨hγc, hγ0, hγ1, hγe⟩ := cm_gamma_props hβ hγ
  have hc : 0 ≤ ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (MeasureTheory.integral_nonneg fun t => abs_nonneg _))
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  have ha : -(ε * n) - b * n ≤ 0 := by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_nonneg hε hn, mul_nonneg hb hn]
  have hg : Continuous fun ω => ‖oft β H A ω * specProj H (b * n)‖ :=
    ((cm_continuous_oft hH A hβ).mul continuous_const).norm
  have hF : Continuous fun ω => γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p :=
    hγc.mul (hg.rpow_const fun _ => Or.inr (by linarith))
  have hdom := (cm_dom_integrable hβ (-(ε * n) - b * n)).const_mul
    ((‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ^ p)
  have hbound : ∀ ω, γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p ≤
      (‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ^ p *
        (Real.exp (-(β ^ 2 / 8) * (ω - (-(ε * n) - b * n)) ^ 2) +
          (Set.Icc (-(ε * n) - b * n) 0).indicator 1 ω +
          (Set.Ioi 0).indicator (fun x => Real.exp (-β * x)) ω) := fun ω =>
    cm_pointwise hp' hc (hγ1 ω) (hγe ω) (norm_nonneg _) (cm_g_le hH A β ω _)
      (fun hω => lemma_5_3_c_proof H A hH n β b (-(ε * n)) hβ hb hEmin ω hω)
  have hint : MeasureTheory.Integrable
      (fun ω => γ ω * ‖oft β H A ω * specProj H (b * n)‖ ^ p) := by
    refine MeasureTheory.Integrable.mono' hdom hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hγ0 ω) (Real.rpow_nonneg (norm_nonneg _) p))]
    exact hbound ω
  refine ⟨hint, (MeasureTheory.integral_mono hint hdom hbound).trans ?_⟩
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((cm_dom_integral_le hβ ha).trans (le_of_eq ?_))
    (Real.rpow_nonneg hc p)
  ring

end PassiveMemory
