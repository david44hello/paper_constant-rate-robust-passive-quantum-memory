-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Confinement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An exponentially small KMS spectral gap

Let `σ ≥ e^{-C}` be a density operator and let `Φ_t` solve the master equation
`Φ_t(X) - X = ∫₀ᵗ L(Φ_s(X)) ds` of a generator `L` that satisfies KMS detailed balance with respect
to `σ`, with trace dual `L†`. If `‖Φ_t(ρ₀) - σ‖₁ ≥ 1/2` for some density operator `ρ₀` and some
`t > 0`, then the KMS gap `g` of `L†` satisfies `g ≤ (C/2 + log 2) / t`.

Route. With `Γ(A) = σ^{1/2} A σ^{1/2}`, put `A_s = Γ⁻¹(Φ_s(ρ₀) - σ)`. Trace preservation gives
`L† 1 = 0`, hence `L σ = 0`, and then `A_s` solves `A_s' = L†(A_s)` with `Tr(σ A_s) = 0`. The
KMS norm `N_s = ⟨A_s, A_s⟩_σ` satisfies `N_s' = 2 Re ⟨A_s, L† A_s⟩_σ ≤ -2 g N_s`, so
`N_t ≤ e^{-2 g t} N_0`. Finally `‖Γ(A)‖₁ ≤ N^{1/2}` (Cauchy–Schwarz for the KMS form, and
`⟨B†, B†⟩_σ ≤ ‖B‖²`) and `N_0 = Tr(ρ₀ σ^{-1/2} ρ₀ σ^{-1/2}) - 1 ≤ e^{C}`.

Comparisons of traces are made in the partial order of `ℂ`.
-/

@[expose] public section

namespace PassiveMemory

open scoped InnerProductSpace ComplexOrder
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### Traces -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma h2_tr_neg (X : E →L[ℂ] E) : tr (-X) = -tr X := by
  simp [tr]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma h2_tr_zero : tr (0 : E →L[ℂ] E) = 0 := by
  simp [tr]

/-- `Tr(P M) ≥ 0` for positive `P` and `M`. -/
lemma h2_tr_mul_nonneg {P M : E →L[ℂ] E} (hP : 0 ≤ P) (hM : 0 ≤ M) : 0 ≤ tr (P * M) := by
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hP
  have h : tr (star s * s * M) = tr (s * M * star s) := by
    rw [mul_assoc, cf_tr_mul_comm]
  rw [h]
  exact cf_tr_nonneg (star_right_conjugate_nonneg hM s)

lemma h2_tr_mul_mono {P M M' : E →L[ℂ] E} (hP : 0 ≤ P) (h : M ≤ M') :
    tr (P * M) ≤ tr (P * M') := by
  have := h2_tr_mul_nonneg hP (sub_nonneg.2 h)
  rw [mul_sub, cf_tr_sub, sub_nonneg] at this
  exact this

lemma h2_star_tr (X : E →L[ℂ] E) : star (tr X) = tr (star X) := by
  rw [tr, tr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E), Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- The trace as a continuous linear functional. -/
noncomputable def h2_trCLM : (E →L[ℂ] E) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ E).comp (ContinuousLinearMap.coeLM ℂ))

omit [CompleteSpace E] in
lemma h2_trCLM_apply (X : E →L[ℂ] E) : h2_trCLM X = tr X := rfl

/-! ### The density `σ` and its square roots -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma h2_sigma_nonneg {σ : E →L[ℂ] E} (hσ : IsDensity σ) : 0 ≤ σ :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 hσ.1

omit [FiniteDimensional ℂ E] in
lemma h2_sigma_sa {σ : E →L[ℂ] E} (hσ : IsDensity σ) : IsSelfAdjoint σ :=
  hσ.1.isSelfAdjoint

omit [FiniteDimensional ℂ E] in
/-- The quadratic-form lower bound as an operator inequality. -/
lemma h2_lower {σ : E →L[ℂ] E} (hσ : IsDensity σ) (c : ℝ)
    (hlow : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪σ x, x⟫_ℂ) :
    algebraMap ℝ (E →L[ℂ] E) c ≤ σ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(h2_sigma_sa hσ).sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all c)), fun x => ?_⟩
  have h1 : (σ - algebraMap ℝ (E →L[ℂ] E) c) x = σ x - (c : ℂ) • x := by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one]
    rfl
  have h2 : RCLike.re ⟪(c : ℂ) • x, x⟫_ℂ = c * ‖x‖ ^ 2 := by
    rw [inner_smul_left, Complex.conj_ofReal, ← inner_self_eq_norm_sq (𝕜 := ℂ) x]
    simp
  simp only [ContinuousLinearMap.reApplyInnerSelf, h1, inner_sub_left, map_sub, h2]
  linarith [hlow x]

/-- A density operator is at most the identity. -/
lemma h2_density_le_one {ρ : E →L[ℂ] E} (hρ : IsDensity ρ) : ρ ≤ 1 := by
  have := cf_le_algebraMap_re_tr (h2_sigma_nonneg hρ)
  rwa [hρ.2, Complex.one_re, map_one] at this

/-- `C ≥ 0` when `σ ≥ e^{-C}` is a density operator. -/
lemma h2_C_nonneg {σ : E →L[ℂ] E} (hσ : IsDensity σ) (C : ℝ)
    (hlow : ∀ x : E, Real.exp (-C) * ‖x‖ ^ 2 ≤ RCLike.re ⟪σ x, x⟫_ℂ) : 0 ≤ C := by
  have := cf_nontrivial_of_density hσ
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h1 : RCLike.re ⟪σ x, x⟫_ℂ ≤ ‖x‖ ^ 2 := by
    have := (ContinuousLinearMap.le_def.1 (h2_density_le_one hσ)).re_inner_nonneg_left x
    rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      inner_self_eq_norm_sq] at this
    linarith
  have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have h2 : Real.exp (-C) ≤ 1 := by nlinarith [hlow x]
  have := Real.exp_le_one_iff.1 h2
  linarith

/-- The inverse square root `σ^{-1/2}`. -/
noncomputable def h2_isqrt (σ : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) σ

lemma h2_sqrt_mul_isqrt {σ : E →L[ℂ] E} (hσsa : IsSelfAdjoint σ) (hpos : ∀ x ∈ spectrum ℝ σ, 0 < x) :
    sqrtOp σ * h2_isqrt σ = 1 := by
  unfold sqrtOp h2_isqrt
  rw [← cfc_mul _ _ σ (cf_continuousOn _ σ) (cf_continuousOn _ σ), ← cfc_const_one ℝ σ]
  exact cfc_congr fun x hx => mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos x hx)).ne'

lemma h2_isqrt_mul_sqrt {σ : E →L[ℂ] E} (hσsa : IsSelfAdjoint σ) (hpos : ∀ x ∈ spectrum ℝ σ, 0 < x) :
    h2_isqrt σ * sqrtOp σ = 1 := by
  unfold sqrtOp h2_isqrt
  rw [← cfc_mul _ _ σ (cf_continuousOn _ σ) (cf_continuousOn _ σ), ← cfc_const_one ℝ σ]
  exact cfc_congr fun x hx => inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos x hx)).ne'

lemma h2_sqrt_mul_sqrt {σ : E →L[ℂ] E} (hσsa : IsSelfAdjoint σ)
    (hpos : ∀ x ∈ spectrum ℝ σ, 0 < x) : sqrtOp σ * sqrtOp σ = σ := by
  unfold sqrtOp
  rw [← cfc_mul _ _ σ (cf_continuousOn _ σ) (cf_continuousOn _ σ)]
  conv_rhs => rw [← cfc_id' ℝ σ hσsa]
  exact cfc_congr fun x hx => Real.mul_self_sqrt (hpos x hx).le

omit [FiniteDimensional ℂ E] in
lemma h2_sqrt_nonneg (σ : E →L[ℂ] E) : 0 ≤ sqrtOp σ :=
  cfc_nonneg fun x _ => Real.sqrt_nonneg x

omit [FiniteDimensional ℂ E] in
lemma h2_sqrt_star (σ : E →L[ℂ] E) : star (sqrtOp σ) = sqrtOp σ :=
  (cfc_predicate _ _ : IsSelfAdjoint (sqrtOp σ)).star_eq

omit [FiniteDimensional ℂ E] in
lemma h2_isqrt_star (σ : E →L[ℂ] E) : star (h2_isqrt σ) = h2_isqrt σ :=
  (cfc_predicate _ _ : IsSelfAdjoint (h2_isqrt σ)).star_eq

/-- `σ^{-1/2} σ^{-1/2} ≤ c⁻¹` when the spectrum of `σ` lies in `[c, ∞)`, `c > 0`. -/
lemma h2_isqrt_sq_le {σ : E →L[ℂ] E} (hσsa : IsSelfAdjoint σ) {c : ℝ} (hc : 0 < c) (hge : ∀ x ∈ spectrum ℝ σ, c ≤ x) :
    h2_isqrt σ * h2_isqrt σ ≤ algebraMap ℝ (E →L[ℂ] E) c⁻¹ := by
  unfold h2_isqrt
  rw [← cfc_mul _ _ σ (cf_continuousOn _ σ) (cf_continuousOn _ σ)]
  refine cfc_le_algebraMap _ _ σ (fun x hx => ?_) (cf_continuousOn _ σ)
  have hx0 : 0 < x := hc.trans_le (hge x hx)
  rw [← mul_inv, Real.mul_self_sqrt hx0.le]
  exact inv_anti₀ hc (hge x hx)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- Conjugation by `σ^{∓1/2}` undoes conjugation by `σ^{±1/2}`. -/
lemma h2_conj_cancel {S Si : E →L[ℂ] E} (h1 : S * Si = 1) (h2 : Si * S = 1) (X : E →L[ℂ] E) :
    Si * (S * X * S) * Si = X ∧ S * (Si * X * Si) * S = X := by
  constructor
  · rw [← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h1, mul_one]
  · rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h2, mul_one]

/-! ### The KMS form -/

omit [FiniteDimensional ℂ E] in
lemma h2_kms_zero_left (σ B : E →L[ℂ] E) : kmsInner σ 0 B = 0 := by
  simp [kmsInner, tr]

lemma h2_kms_self_nonneg (σ A : E →L[ℂ] E) : 0 ≤ kmsInner σ A A := by
  unfold kmsInner
  rw [show sqrtOp σ * star A * sqrtOp σ * A = sqrtOp σ * (star A * sqrtOp σ * A) by
    simp only [mul_assoc]]
  exact h2_tr_mul_nonneg (h2_sqrt_nonneg σ) (star_left_conjugate_nonneg (h2_sqrt_nonneg σ) A)

lemma h2_kms_re_nonneg (σ A : E →L[ℂ] E) : 0 ≤ (kmsInner σ A A).re := by
  simpa using (Complex.le_def.1 (h2_kms_self_nonneg σ A)).1

lemma h2_kms_conj (σ A B : E →L[ℂ] E) : star (kmsInner σ B A) = kmsInner σ A B := by
  unfold kmsInner
  rw [h2_star_tr]
  simp only [star_mul, star_star, h2_sqrt_star]
  calc tr (star A * (sqrtOp σ * (B * sqrtOp σ)))
      = tr ((star A * sqrtOp σ * B) * sqrtOp σ) := by simp only [mul_assoc]
    _ = tr (sqrtOp σ * (star A * sqrtOp σ * B)) := cf_tr_mul_comm _ _
    _ = tr (sqrtOp σ * star A * sqrtOp σ * B) := by simp only [mul_assoc]

omit [FiniteDimensional ℂ E] in
lemma h2_kms_neg_right (σ A B : E →L[ℂ] E) : kmsInner σ A (-B) = -kmsInner σ A B := by
  simp only [kmsInner, mul_neg, h2_tr_neg]

/-- The KMS form as a semi-inner product. -/
@[instance_reducible] noncomputable def h2_core (σ : E →L[ℂ] E) : PreInnerProductSpace.Core ℂ (E →L[ℂ] E) where
  inner A B := kmsInner σ A B
  conj_inner_symm A B := h2_kms_conj σ A B
  re_inner_nonneg A := h2_kms_re_nonneg σ A
  add_left A A' B := by
    simp only [kmsInner, star_add, mul_add, add_mul, cf_tr_add]
  smul_left A B r := by
    simp only [kmsInner, star_smul, mul_smul_comm, smul_mul_assoc, cf_tr_smul]
    rfl

/-- Cauchy–Schwarz for the KMS form. -/
lemma h2_cauchy_schwarz (σ X A : E →L[ℂ] E) :
    ‖kmsInner σ X A‖ ^ 2 ≤ (kmsInner σ X X).re * (kmsInner σ A A).re := by
  have key := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ _ _ _ _ (h2_core σ) X A
  have hsym : ‖kmsInner σ A X‖ = ‖kmsInner σ X A‖ := by
    rw [← h2_kms_conj σ A X, norm_star]
  have key' : ‖kmsInner σ X A‖ * ‖kmsInner σ A X‖ ≤
      (kmsInner σ X X).re * (kmsInner σ A A).re := key
  rw [hsym] at key'
  nlinarith [key']

/-! ### The trace norm is dominated by the KMS norm -/

/-- `Re ⟨B, B⟩_σ ≤ 1` for `‖B‖ ≤ 1`: expand `Tr(X* X) ≥ 0` for `X = σ^{1/2} B - B σ^{1/2}`. -/
lemma h2_kms_self_le_one {σ : E →L[ℂ] E} (hσ : IsDensity σ) (hSS : sqrtOp σ * sqrtOp σ = σ)
    {B : E →L[ℂ] E} (hB : ‖B‖ ≤ 1) : (kmsInner σ B B).re ≤ 1 := by
  have hSsa := h2_sqrt_star σ
  have hX : star (sqrtOp σ * B - B * sqrtOp σ) * (sqrtOp σ * B - B * sqrtOp σ) =
      star B * sqrtOp σ * (sqrtOp σ * B) - star B * sqrtOp σ * (B * sqrtOp σ) -
      (sqrtOp σ * star B * (sqrtOp σ * B) - sqrtOp σ * star B * (B * sqrtOp σ)) := by
    simp only [star_sub, star_mul, hSsa]
    noncomm_ring
  have t1 : tr (star B * sqrtOp σ * (sqrtOp σ * B)) = tr (σ * (B * star B)) := by
    calc tr (star B * sqrtOp σ * (sqrtOp σ * B)) = tr ((star B * sqrtOp σ * sqrtOp σ) * B) := by
          simp only [mul_assoc]
      _ = tr (B * (star B * sqrtOp σ * sqrtOp σ)) := cf_tr_mul_comm _ _
      _ = tr ((B * star B) * (sqrtOp σ * sqrtOp σ)) := by simp only [mul_assoc]
      _ = tr (σ * (B * star B)) := by rw [cf_tr_mul_comm, hSS]
  have t2 : tr (star B * sqrtOp σ * (B * sqrtOp σ)) = kmsInner σ B B := by
    calc tr (star B * sqrtOp σ * (B * sqrtOp σ)) = tr ((star B * sqrtOp σ * B) * sqrtOp σ) := by
          simp only [mul_assoc]
      _ = tr (sqrtOp σ * (star B * sqrtOp σ * B)) := cf_tr_mul_comm _ _
      _ = kmsInner σ B B := by simp only [kmsInner, mul_assoc]
  have t3 : tr (sqrtOp σ * star B * (sqrtOp σ * B)) = kmsInner σ B B := by
    simp only [kmsInner, mul_assoc]
  have t4 : tr (sqrtOp σ * star B * (B * sqrtOp σ)) = tr (σ * (star B * B)) := by
    calc tr (sqrtOp σ * star B * (B * sqrtOp σ)) = tr ((sqrtOp σ * star B * B) * sqrtOp σ) := by
          simp only [mul_assoc]
      _ = tr (sqrtOp σ * (sqrtOp σ * star B * B)) := cf_tr_mul_comm _ _
      _ = tr ((sqrtOp σ * sqrtOp σ) * (star B * B)) := by simp only [mul_assoc]
      _ = tr (σ * (star B * B)) := by rw [hSS]
  have hσ0 := h2_sigma_nonneg hσ
  have hsq : ‖B‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg B) hB
  have hbound : ∀ M : E →L[ℂ] E, M ≤ algebraMap ℝ (E →L[ℂ] E) (‖B‖ ^ 2) →
      (tr (σ * M)).re ≤ 1 := by
    intro M hM
    have h := h2_tr_mul_mono hσ0 hM
    rw [← Algebra.commutes, cf_tr_algebraMap_mul, hσ.2, mul_one] at h
    have := (Complex.le_def.1 h).1
    simp only [Complex.ofReal_re] at this
    linarith
  have hu := hbound _ (CStarAlgebra.mul_star_le_algebraMap_norm_sq B)
  have hv := hbound _ (CStarAlgebra.star_mul_le_algebraMap_norm_sq B)
  have h0 := (Complex.le_def.1 (cf_tr_nonneg (star_mul_self_nonneg
    (sqrtOp σ * B - B * sqrtOp σ)))).1
  rw [hX, cf_tr_sub, cf_tr_sub, cf_tr_sub, t1, t2, t3, t4] at h0
  simp only [Complex.zero_re, Complex.sub_re] at h0
  linarith

/-- `‖Γ(A)‖₁ ≤ ⟨A, A⟩_σ^{1/2}` with `Γ(A) = σ^{1/2} A σ^{1/2}`. -/
lemma h2_traceNorm_le {σ : E →L[ℂ] E} (hσ : IsDensity σ) (hSS : sqrtOp σ * sqrtOp σ = σ)
    (A : E →L[ℂ] E) :
    traceNorm (sqrtOp σ * A * sqrtOp σ) ≤ Real.sqrt (kmsInner σ A A).re := by
  unfold traceNorm
  refine csSup_le ⟨0, 0, by simp, by simp [h2_tr_zero]⟩ ?_
  rintro x ⟨B, hB, rfl⟩
  have htr : tr (B * (sqrtOp σ * A * sqrtOp σ)) = kmsInner σ (star B) A := by
    unfold kmsInner
    rw [star_star]
    calc tr (B * (sqrtOp σ * A * sqrtOp σ)) = tr ((B * sqrtOp σ * A) * sqrtOp σ) := by
          simp only [mul_assoc]
      _ = tr (sqrtOp σ * (B * sqrtOp σ * A)) := cf_tr_mul_comm _ _
      _ = tr (sqrtOp σ * B * sqrtOp σ * A) := by simp only [mul_assoc]
  rw [htr]
  have hcs := h2_cauchy_schwarz σ (star B) A
  have hadj := h2_kms_self_le_one hσ hSS (B := star B) (by rwa [norm_star])
  have hN := h2_kms_re_nonneg σ A
  have hXX := h2_kms_re_nonneg σ (star B)
  have : ‖kmsInner σ (star B) A‖ ^ 2 ≤ (kmsInner σ A A).re := by nlinarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt this)

/-! ### The master equation -/

section Dynamics

variable (Φ : ℝ → SuperOp E E) (L : SuperOp E E)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma h2_phi_zero
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (X : E →L[ℂ] E) : Φ 0 X = X := by
  have := hgen X 0 le_rfl
  rwa [intervalIntegral.integral_same, sub_eq_zero] at this

omit [FiniteDimensional ℂ E] in
lemma h2_contOn
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (X : E →L[ℂ] E) {T : ℝ} (hT : 0 ≤ T) : ContinuousOn (fun s => Φ s X) (Icc 0 T) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval' (hint X T hT) left_mem_uIcc
  rw [uIcc_of_le hT] at hprim
  refine ((continuousOn_const (c := X)).add hprim).congr fun s hs => ?_
  have := hgen X s hs.1
  rw [Pi.add_apply, ← this]
  abel

lemma h2_hasDeriv
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (X : E →L[ℂ] E) {T s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun u => Φ u X) (L (Φ s X)) s := by
  have hT : 0 ≤ T := hs.1.le.trans hs.2.le
  have hc : ContinuousOn (fun u => L (Φ u X)) (Icc 0 T) :=
    (LinearMap.continuous_of_finiteDimensional L).comp_continuousOn (h2_contOn Φ L hint hgen X hT)
  have hd := intervalIntegral.integral_hasDerivAt_right (hint X s hs.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) s hs)
    (hc.continuousAt (Icc_mem_nhds hs.1 hs.2))
  refine (hd.const_add X).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs.1] with u hu
  rw [← hgen X u (le_of_lt hu)]
  abel

/-- Trace preservation of `Φ_t` forces `Tr(L X) = 0`. -/
lemma h2_tr_L
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (hΦtr : ∀ t, 0 ≤ t → IsTP (Φ t)) (X : E →L[ℂ] E) : tr (L X) = 0 := by
  have hc : ContinuousOn (fun u => tr (L (Φ u X))) (Icc 0 1) :=
    h2_trCLM.continuous.comp_continuousOn
      ((LinearMap.continuous_of_finiteDimensional L).comp_continuousOn
        (h2_contOn Φ L hint hgen X zero_le_one))
  have hzero : EqOn (fun u => tr (L (Φ u X))) (fun _ => 0) (Ioo 0 1) := by
    intro s hs
    have h1 := (h2_trCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (h2_hasDeriv Φ L hint hgen X hs)
    have h2 : HasDerivAt (⇑(h2_trCLM.restrictScalars ℝ) ∘ fun u => Φ u X) 0 s := by
      refine (hasDerivAt_const s (tr X)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs.1] with u hu
      exact hΦtr u (le_of_lt hu) X
    exact h1.unique h2
  have := Set.EqOn.of_subset_closure hzero hc continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo zero_ne_one).superset (left_mem_Icc.2 zero_le_one)
  simpa [h2_phi_zero Φ L hgen X] using this

end Dynamics

/-- Trace duality and `Tr(L X) = 0` give `L† 1 = 0`. -/
lemma h2_Ld_one (L Ld : SuperOp E E) (hdual : IsTraceDual L Ld) (htr : ∀ X, tr (L X) = 0) :
    Ld 1 = 0 := by
  have h0 : tr (Ld 1 * star (Ld 1)) = 0 := by
    have := hdual (star (Ld 1)) 1
    rw [one_mul, htr] at this
    exact this.symm
  have hnn : 0 ≤ Ld 1 * star (Ld 1) := mul_star_self_nonneg _
  have hle : Ld 1 * star (Ld 1) ≤ 0 := by
    have := cf_le_algebraMap_re_tr hnn
    rwa [h0, Complex.zero_re, map_zero] at this
  exact mul_star_self_eq_zero.1 (le_antisymm hle hnn)

omit [FiniteDimensional ℂ E] in
lemma h2_L_sigma {σ : E →L[ℂ] E} (L Ld : SuperOp E E) (hSS : sqrtOp σ * sqrtOp σ = σ)
    (hinter : ∀ A, L (sqrtOp σ * A * sqrtOp σ) = sqrtOp σ * Ld A * sqrtOp σ) (hLd1 : Ld 1 = 0) :
    L σ = 0 := by
  have := hinter 1
  rwa [mul_one, hSS, hLd1, mul_zero, zero_mul] at this

/-! ### Decay of the KMS norm -/

/-- `d/ds Re ⟨A_s, A_s⟩_σ = 2 Re ⟨A_s, A_s'⟩_σ`. -/
lemma h2_kms_hasDeriv (σ : E →L[ℂ] E) {A : ℝ → E →L[ℂ] E} {A' : E →L[ℂ] E} {s : ℝ}
    (hA : HasDerivAt A A' s) :
    HasDerivAt (fun u => (kmsInner σ (A u) (A u)).re) (2 * (kmsInner σ (A s) A').re) s := by
  have h1 : HasDerivAt (fun u => sqrtOp σ * star (A u) * sqrtOp σ * A u)
      (sqrtOp σ * star A' * sqrtOp σ * A s + sqrtOp σ * star (A s) * sqrtOp σ * A') s :=
    ((hA.star.const_mul (sqrtOp σ)).mul_const (sqrtOp σ)).mul hA
  have h2 := (Complex.reCLM.comp (h2_trCLM.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt s h1
  have hval : (Complex.reCLM.comp (h2_trCLM.restrictScalars ℝ))
      (sqrtOp σ * star A' * sqrtOp σ * A s + sqrtOp σ * star (A s) * sqrtOp σ * A') =
      2 * (kmsInner σ (A s) A').re := by
    rw [ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', h2_trCLM_apply, cf_tr_add, Complex.add_re]
    change (kmsInner σ A' (A s)).re + (kmsInner σ (A s) A').re = _
    rw [← h2_kms_conj σ A' (A s), Complex.star_def, Complex.conj_re]
    ring
  rw [hval] at h2
  exact h2

/-- Grönwall: if `Re ⟨A, -L† A⟩_σ ≥ g ⟨A, A⟩_σ` along `A_s' = L†(A_s)`, then
`e^{2 g T} ⟨A_T, A_T⟩_σ ≤ ⟨A_0, A_0⟩_σ`. -/
lemma h2_decay (σ : E →L[ℂ] E) (Ld : SuperOp E E) (A : ℝ → E →L[ℂ] E) {T g : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn A (Icc 0 T)) (hder : ∀ s ∈ Ioo 0 T, HasDerivAt A (Ld (A s)) s)
    (hray : ∀ s ∈ Ioo 0 T,
      g * (kmsInner σ (A s) (A s)).re ≤ (kmsInner σ (A s) (-(Ld (A s)))).re) :
    Real.exp (2 * g * T) * (kmsInner σ (A T) (A T)).re ≤ (kmsInner σ (A 0) (A 0)).re := by
  have hM : ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun u => Real.exp (2 * g * u) * (kmsInner σ (A u) (A u)).re)
      (Real.exp (2 * g * s) * (2 * g) * (kmsInner σ (A s) (A s)).re +
        Real.exp (2 * g * s) * (2 * (kmsInner σ (A s) (Ld (A s))).re)) s := by
    intro s hs
    have he := ((hasDerivAt_id' s).const_mul (2 * g)).exp
    rw [mul_one] at he
    exact he.mul (h2_kms_hasDeriv σ (hder s hs))
  have hcK : ContinuousOn (fun u => kmsInner σ (A u) (A u)) (Icc 0 T) :=
    h2_trCLM.continuous.comp_continuousOn
      (((continuousOn_const.mul hcont.star).mul continuousOn_const).mul hcont)
  have hanti : AntitoneOn (fun u => Real.exp (2 * g * u) * (kmsInner σ (A u) (A u)).re)
      (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact (Real.continuous_exp.comp_continuousOn
        (continuous_const.mul continuous_id).continuousOn).mul
        (Complex.continuous_re.comp_continuousOn hcK)
    · rw [interior_Icc]
      exact fun s hs => (hM s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hM s hs).deriv]
      have hr := hray s hs
      rw [h2_kms_neg_right, Complex.neg_re] at hr
      have he := Real.exp_pos (2 * g * s)
      nlinarith [mul_le_mul_of_nonneg_left hr he.le]
  have := hanti (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT.le
  simpa using this

/-- The Rayleigh bound `g ⟨A, A⟩_σ ≤ Re ⟨A, -L† A⟩_σ` for `Tr(σ A) = 0`, when the gap is positive. -/
lemma h2_rayleigh (σ : E →L[ℂ] E) (Ld : SuperOp E E) (hg : 0 < kmsGap σ Ld) (A : E →L[ℂ] E)
    (hA : tr (σ * A) = 0) :
    kmsGap σ Ld * (kmsInner σ A A).re ≤ (kmsInner σ A (-(Ld A))).re := by
  by_cases h0 : A = 0
  · subst h0
    simp [h2_kms_zero_left]
  have hD0 := h2_kms_re_nonneg σ A
  have hmem : (kmsInner σ A (-(Ld A))).re / (kmsInner σ A A).re ∈
      {x : ℝ | ∃ A : E →L[ℂ] E, A ≠ 0 ∧ tr (σ * A) = 0 ∧
        (kmsInner σ A (-(Ld A))).re / (kmsInner σ A A).re = x} := ⟨A, h0, hA, rfl⟩
  have hbdd : BddBelow {x : ℝ | ∃ A : E →L[ℂ] E, A ≠ 0 ∧ tr (σ * A) = 0 ∧
      (kmsInner σ A (-(Ld A))).re / (kmsInner σ A A).re = x} := by
    by_contra hb
    have h := Real.sInf_of_not_bddBelow hb
    rw [kmsGap, h] at hg
    exact lt_irrefl 0 hg
  have hle : kmsGap σ Ld ≤ (kmsInner σ A (-(Ld A))).re / (kmsInner σ A A).re :=
    csInf_le hbdd hmem
  have hDpos : 0 < (kmsInner σ A A).re := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hle
      linarith
  rwa [le_div_iff₀ hDpos] at hle

/-! ### The trajectory `A_s = σ^{-1/2} (Φ_s(ρ₀) - σ) σ^{-1/2}` -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- With `L σ = 0` and the intertwining `L(Γ A) = Γ(L† A)`, `A_s` solves `A_s' = L†(A_s)`. -/
lemma h2_A_hasDeriv {S Si σ ρ₀ : E →L[ℂ] E} (L Ld : SuperOp E E) (Φ : ℝ → SuperOp E E)
    (h1 : S * Si = 1) (h2 : Si * S = 1) (hinter : ∀ A, L (S * A * S) = S * Ld A * S)
    (hLσ : L σ = 0) {s : ℝ} (hder : HasDerivAt (fun u => Φ u ρ₀) (L (Φ s ρ₀)) s) :
    HasDerivAt (fun u => Si * (Φ u ρ₀ - σ) * Si) (Ld (Si * (Φ s ρ₀ - σ) * Si)) s := by
  have h := ((hder.sub_const σ).const_mul Si).mul_const Si
  have hL : L (Φ s ρ₀) = S * Ld (Si * (Φ s ρ₀ - σ) * Si) * S := by
    rw [← hinter, (h2_conj_cancel h1 h2 _).2, map_sub, hLσ, sub_zero]
  rw [hL, (h2_conj_cancel h1 h2 _).1] at h
  exact h

omit [CompleteSpace E] in
lemma h2_tr_sigma_conj {σ Si : E →L[ℂ] E} (h : Si * σ * Si = 1) (Y : E →L[ℂ] E) :
    tr (σ * (Si * Y * Si)) = tr Y := by
  calc tr (σ * (Si * Y * Si)) = tr ((σ * Si * Y) * Si) := by simp only [mul_assoc]
    _ = tr (Si * (σ * Si * Y)) := cf_tr_mul_comm _ _
    _ = tr ((Si * σ * Si) * Y) := by simp only [mul_assoc]
    _ = tr Y := by rw [h, one_mul]

/-- `⟨A_0, A_0⟩_σ = Tr(ρ₀ σ^{-1/2} ρ₀ σ^{-1/2}) - 1 ≤ e^{C}`. -/
lemma h2_initial {σ ρ Si : E →L[ℂ] E} (hσ : IsDensity σ) (hρ : IsDensity ρ) (C : ℝ)
    (h1 : sqrtOp σ * Si = 1) (h2 : Si * sqrtOp σ = 1) (hSi : star Si = Si)
    (hSiσ : Si * σ * Si = 1) (hSi2 : Si * Si ≤ algebraMap ℝ (E →L[ℂ] E) (Real.exp C)) :
    (kmsInner σ (Si * (ρ - σ) * Si) (Si * (ρ - σ) * Si)).re ≤ Real.exp C := by
  have hYsa : star (ρ - σ) = ρ - σ := by
    rw [star_sub, (h2_sigma_sa hρ).star_eq, (h2_sigma_sa hσ).star_eq]
  have hA : star (Si * (ρ - σ) * Si) = Si * (ρ - σ) * Si := by
    simp only [star_mul, hSi, hYsa, mul_assoc]
  have hk : kmsInner σ (Si * (ρ - σ) * Si) (Si * (ρ - σ) * Si) =
      tr (ρ * (Si * ρ * Si)) - 1 := by
    unfold kmsInner
    rw [hA, (h2_conj_cancel h1 h2 (ρ - σ)).2]
    have hexp : (ρ - σ) * (Si * (ρ - σ) * Si) =
        ρ * (Si * ρ * Si) - ρ * (Si * σ * Si) - (σ * (Si * ρ * Si) - σ * (Si * σ * Si)) := by
      noncomm_ring
    rw [hexp, hSiσ, mul_one, mul_one, cf_tr_sub, cf_tr_sub, cf_tr_sub, h2_tr_sigma_conj hSiσ,
      hρ.2, hσ.2]
    ring
  have hle : Si * ρ * Si ≤ algebraMap ℝ (E →L[ℂ] E) (Real.exp C) := by
    have := star_left_conjugate_le_conjugate (h2_density_le_one hρ) Si
    rw [hSi, mul_one] at this
    exact this.trans hSi2
  have hmono := h2_tr_mul_mono (h2_sigma_nonneg hρ) hle
  rw [← Algebra.commutes, cf_tr_algebraMap_mul, hρ.2, mul_one] at hmono
  have := (Complex.le_def.1 hmono).1
  rw [hk, Complex.sub_re, Complex.one_re]
  simp only [Complex.ofReal_re] at this
  linarith

/-- The final scalar step: `1/2 ≤ N^{1/2}`, `e^{2 g t} N ≤ N₀ ≤ e^{C}` give
`g ≤ (C/2 + log 2)/t`. -/
lemma h2_final {g C t N N0 : ℝ} (ht : 0 < t) (hN : 0 ≤ N) (hsep : 1 / 2 ≤ Real.sqrt N)
    (hdecay : Real.exp (2 * g * t) * N ≤ N0) (hinit : N0 ≤ Real.exp C) :
    g ≤ (C / 2 + Real.log 2) / t := by
  have hN4 : 1 / 4 ≤ N := by
    have := Real.sq_sqrt hN
    nlinarith [Real.sqrt_nonneg N]
  have h4 : Real.exp (2 * Real.log 2 + C) = 4 * Real.exp C := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log two_pos]
    ring
  have hexp : Real.exp (2 * g * t) ≤ Real.exp (2 * Real.log 2 + C) := by
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left hN4 (Real.exp_pos (2 * g * t)).le]
  have := Real.exp_le_exp.1 hexp
  rw [le_div_iff₀ ht]
  linarith

/-! ### The gap bound -/

/-- **Theorem 1.3(iii)**: `gap_KMS(L) ≤ (C/2 + log 2) / t` when `‖Φ_t(ρ₀) - σ‖₁ ≥ 1/2`. -/
theorem thm_1_3_iii_gap_proof (σ : E →L[ℂ] E) (hσ : IsDensity σ) (Cσ : ℝ)
    (hσlow : ∀ x : E, Real.exp (-Cσ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪σ x, x⟫_ℂ)
    (L Ld : SuperOp E E) (hKMS : IsKMSDetailedBalance σ L Ld) (Φ : ℝ → SuperOp E E)
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (hΦtr : ∀ t, 0 ≤ t → IsTP (Φ t))
    (ρ₀ : E →L[ℂ] E) (hρ₀ : IsDensity ρ₀) (t : ℝ) (ht : 0 < t)
    (hsep : 1 / 2 ≤ traceNorm (Φ t ρ₀ - σ)) :
    kmsGap σ Ld ≤ (Cσ / 2 + Real.log 2) / t := by
  have hC := h2_C_nonneg hσ Cσ hσlow
  rcases le_or_gt (kmsGap σ Ld) 0 with hg | hg
  · exact hg.trans (div_nonneg (by linarith [Real.log_pos one_lt_two]) ht.le)
  have hσsa := h2_sigma_sa hσ
  have hge : ∀ x ∈ spectrum ℝ σ, Real.exp (-Cσ) ≤ x :=
    (algebraMap_le_iff_le_spectrum hσsa).1 (h2_lower hσ _ hσlow)
  have hpos : ∀ x ∈ spectrum ℝ σ, 0 < x := fun x hx => (Real.exp_pos _).trans_le (hge x hx)
  have h1 := h2_sqrt_mul_isqrt hσsa hpos
  have h2 := h2_isqrt_mul_sqrt hσsa hpos
  have hSS := h2_sqrt_mul_sqrt hσsa hpos
  have hSiσ : h2_isqrt σ * σ * h2_isqrt σ = 1 := by
    have := (h2_conj_cancel h1 h2 1).1
    rwa [mul_one, hSS] at this
  have hSi2 : h2_isqrt σ * h2_isqrt σ ≤ algebraMap ℝ (E →L[ℂ] E) (Real.exp Cσ) := by
    have := h2_isqrt_sq_le hσsa (Real.exp_pos (-Cσ)) hge
    rwa [Real.exp_neg, inv_inv] at this
  have hLσ : L σ = 0 := h2_L_sigma L Ld hSS hKMS.2.2
    (h2_Ld_one L Ld hKMS.1 (h2_tr_L Φ L hint hgen hΦtr))
  have hcont : ContinuousOn (fun u => h2_isqrt σ * (Φ u ρ₀ - σ) * h2_isqrt σ) (Icc 0 t) :=
    (continuousOn_const.mul ((h2_contOn Φ L hint hgen ρ₀ ht.le).sub continuousOn_const)).mul
      continuousOn_const
  have hdecay := h2_decay σ Ld (fun u => h2_isqrt σ * (Φ u ρ₀ - σ) * h2_isqrt σ) ht hcont
    (fun s hs => h2_A_hasDeriv L Ld Φ h1 h2 hKMS.2.2 hLσ (h2_hasDeriv Φ L hint hgen ρ₀ hs))
    (fun s hs => h2_rayleigh σ Ld hg _ (by
      rw [h2_tr_sigma_conj hSiσ, cf_tr_sub, hΦtr s hs.1.le, hρ₀.2, hσ.2, sub_self]))
  simp only [h2_phi_zero Φ L hgen] at hdecay
  have hinit := h2_initial hσ hρ₀ Cσ h1 h2 (h2_isqrt_star σ) hSiσ hSi2
  have htn := h2_traceNorm_le hσ hSS (h2_isqrt σ * (Φ t ρ₀ - σ) * h2_isqrt σ)
  rw [(h2_conj_cancel h1 h2 _).2] at htn
  exact h2_final ht (h2_kms_re_nonneg σ _) (hsep.trans htn) hdecay hinit

end PassiveMemory
