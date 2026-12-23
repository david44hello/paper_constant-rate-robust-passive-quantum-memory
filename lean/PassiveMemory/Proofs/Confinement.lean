-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Energy confinement from a spectral-window bound

Let `Φ` be a positive, trace-preserving linear map fixing the Gibbs state of `H = H₀ + V`, and let
`ρ₀` be a density operator supported in `ran P`, `P = 1{H₀ ≤ λ n / 2}`. Given the window bound
`‖(1 - Q') P‖ ≤ e^{-η n}` with `Q' = 1{H ≤ 3 λ n / 2}`, the weight of `Φ(ρ₀)` above `5 λ n / 2`
is at most `2 e^{-η n} + e^{(log 2 - β λ) n} ≤ 3 e^{-κ₀ n}`.

Route: write `ρ₀ = (Q' P + (1 - Q') P) ρ₀ (Q' P + (1 - Q') P)*` and use the operator inequality
`(A + B) ρ (A + B)* ≤ (1 + t) A ρ A* + (1 + 1/t) B ρ B*` with `t = e^{-η n}`. The first piece is
`Q' ρ₀ Q' ≤ Q' ≤ e^{3 β λ n / 2} e^{-β H}`, which `Φ` fixes; the second has trace at most
`‖(1 - Q') P‖²`. All comparisons of traces are made in the partial order of `ℂ`, which also gives
that the trace is real. When `e^{-η n} ≥ 1/2` the bound is immediate from trace preservation.

The auxiliary facts about spectral projections (`cfc` of an indicator on the finite spectrum) and
about traces of positive operators are proved here with the prefix `cf_`.
-/

@[expose] public section

namespace PassiveMemory

open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### Spectral projections -/

/-- In finite dimension the real spectrum of an operator is finite. -/
lemma cf_spectrum_finite (A : E →L[ℂ] E) : (spectrum ℝ A).Finite := by
  rw [← spectrum.preimage_algebraMap ℂ, ContinuousLinearMap.spectrum_eq]
  exact (Module.End.finite_spectrum _).preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn

/-- Every real function is continuous on the (finite) spectrum. -/
lemma cf_continuousOn (f : ℝ → ℝ) (A : E →L[ℂ] E) : ContinuousOn f (spectrum ℝ A) :=
  (cf_spectrum_finite A).continuousOn f

omit [FiniteDimensional ℂ E] in
lemma cf_specProj_isSelfAdjoint (A : E →L[ℂ] E) (t : ℝ) : IsSelfAdjoint (specProj A t) :=
  cfc_predicate _ _

/-- A spectral projection is idempotent. -/
lemma cf_specProj_mul_self (A : E →L[ℂ] E) (t : ℝ) :
    specProj A t * specProj A t = specProj A t := by
  unfold specProj
  rw [← cfc_mul _ _ A (cf_continuousOn _ A) (cf_continuousOn _ A)]
  congr 1
  funext x
  split_ifs <;> norm_num

/-! ### Traces -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma cf_tr_add (X Y : E →L[ℂ] E) : tr (X + Y) = tr X + tr Y := by
  simp [tr]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma cf_tr_sub (X Y : E →L[ℂ] E) : tr (X - Y) = tr X - tr Y := by
  simp [tr]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma cf_tr_smul (c : ℂ) (X : E →L[ℂ] E) : tr (c • X) = c * tr X := by
  simp [tr]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma cf_tr_real_smul (r : ℝ) (X : E →L[ℂ] E) : tr (r • X) = (r : ℂ) * tr X := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), cf_tr_smul]
  rfl

omit [CompleteSpace E] in
lemma cf_tr_mul_comm (X Y : E →L[ℂ] E) : tr (X * Y) = tr (Y * X) := by
  simp only [tr, ContinuousLinearMap.mul_def]
  exact LinearMap.trace_comp_comm' _ _

omit [CompleteSpace E] in
lemma cf_tr_one : tr (1 : E →L[ℂ] E) = Module.finrank ℂ E := by
  simp [tr]

omit [CompleteSpace E] in
lemma cf_tr_algebraMap (r : ℝ) :
    tr (algebraMap ℝ (E →L[ℂ] E) r) = (r : ℂ) * Module.finrank ℂ E := by
  rw [Algebra.algebraMap_eq_smul_one, cf_tr_real_smul, cf_tr_one]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
lemma cf_tr_algebraMap_mul (r : ℝ) (X : E →L[ℂ] E) :
    tr (algebraMap ℝ (E →L[ℂ] E) r * X) = (r : ℂ) * tr X := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, cf_tr_real_smul]

omit [CompleteSpace E] in
/-- The trace of a positive operator is a nonnegative real number. -/
lemma cf_tr_nonneg {X : E →L[ℂ] E} (hX : 0 ≤ X) : 0 ≤ tr X := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hX
  rw [tr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E)]
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨h1, h2⟩ :=
    (ContinuousLinearMap.isPositive_iff_complex X).1 hX (stdOrthonormalBasis ℂ E i)
  rw [ContinuousLinearMap.coe_coe, ← inner_conj_symm, ← h1, Complex.conj_ofReal]
  exact_mod_cast h2

omit [CompleteSpace E] in
lemma cf_tr_mono {X Y : E →L[ℂ] E} (h : X ≤ Y) : tr X ≤ tr Y := by
  have := cf_tr_nonneg (sub_nonneg.2 h)
  rw [cf_tr_sub] at this
  exact sub_nonneg.1 this

/-- `Tr(R Y) ≥ 0` for a self-adjoint idempotent `R` and a positive `Y`. -/
lemma cf_tr_proj_mul_nonneg {R Y : E →L[ℂ] E} (hR : IsSelfAdjoint R) (hRR : R * R = R)
    (hY : 0 ≤ Y) : 0 ≤ tr (R * Y) := by
  have : tr (R * Y) = tr (R * Y * R) := by
    rw [cf_tr_mul_comm (R * Y) R, ← mul_assoc, hRR]
  rw [this]
  exact cf_tr_nonneg (hR.conjugate_nonneg hY)

lemma cf_tr_proj_mul_mono {R X Y : E →L[ℂ] E} (hR : IsSelfAdjoint R) (hRR : R * R = R)
    (h : X ≤ Y) : tr (R * X) ≤ tr (R * Y) := by
  have := cf_tr_proj_mul_nonneg hR hRR (sub_nonneg.2 h)
  rw [mul_sub, cf_tr_sub, sub_nonneg] at this
  exact this

/-- `Tr(X ρ X*) ≤ ‖X‖² Tr ρ` for positive `ρ`. -/
lemma cf_tr_conj_le {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (X : E →L[ℂ] E) :
    tr (X * ρ * star X) ≤ ((‖X‖ ^ 2 : ℝ) : ℂ) * tr ρ := by
  obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hρ
  have h1 : tr (X * (star s * s) * star X) = tr (s * (star X * X) * star s) := by
    calc tr (X * (star s * s) * star X) = tr ((X * star s) * (s * star X)) := by
          simp only [mul_assoc]
      _ = tr ((s * star X) * (X * star s)) := cf_tr_mul_comm _ _
      _ = tr (s * (star X * X) * star s) := by simp only [mul_assoc]
  have h2 : s * (star X * X) * star s ≤ s * algebraMap ℝ (E →L[ℂ] E) (‖X‖ ^ 2) * star s :=
    star_right_conjugate_le_conjugate (CStarAlgebra.star_mul_le_algebraMap_norm_sq X) s
  have h3 : tr (s * algebraMap ℝ (E →L[ℂ] E) (‖X‖ ^ 2) * star s) =
      ((‖X‖ ^ 2 : ℝ) : ℂ) * tr (star s * s) := by
    rw [← Algebra.commutes, mul_assoc, cf_tr_algebraMap_mul, cf_tr_mul_comm]
  rw [h1, ← h3]
  exact cf_tr_mono h2

/-- A positive operator is at most its trace times the identity (each eigenvalue is at most the
sum of all of them). -/
lemma cf_le_algebraMap_re_tr {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) :
    ρ ≤ algebraMap ℝ (E →L[ℂ] E) (tr ρ).re := by
  have hpos : (ρ : E →ₗ[ℂ] E).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive.1 hρ).toLinearMap
  refine le_algebraMap_of_spectrum_le (fun x hx => ?_) (IsSelfAdjoint.of_nonneg hρ)
  rw [← spectrum.preimage_algebraMap ℂ, Set.mem_preimage, ContinuousLinearMap.spectrum_eq,
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hx
  obtain ⟨i, hi⟩ := hpos.isSymmetric.exists_eigenvalues_eq rfl hx
  have hsum := hpos.isSymmetric.re_trace_eq_sum_eigenvalues (rfl : Module.finrank ℂ E = _)
  have hxi : x = hpos.isSymmetric.eigenvalues rfl i := by
    have := congrArg Complex.re hi
    simpa using this.symm
  rw [hxi, tr]
  rw [show (LinearMap.trace ℂ E (ρ : E →ₗ[ℂ] E)).re =
    RCLike.re (LinearMap.trace ℂ E (ρ : E →ₗ[ℂ] E)) from rfl, hsum]
  exact Finset.single_le_sum (fun j _ => hpos.nonneg_eigenvalues rfl j) (Finset.mem_univ i)

/-! ### Operator inequalities -/

/-- For `β ≥ 0`: `1{A ≤ t} ≤ e^{β t} e^{-β A}`. -/
lemma cf_specProj_le_smul_gibbs (A : E →L[ℂ] E) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    specProj A t ≤ Real.exp (β * t) • gibbsWeight β A := by
  unfold specProj gibbsWeight
  rw [← cfc_const_mul (Real.exp (β * t)) _ A (cf_continuousOn _ A)]
  refine cfc_mono (fun x _ => ?_) (cf_continuousOn _ A) (cf_continuousOn _ A)
  split_ifs with hx
  · rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith [mul_nonneg hβ (sub_nonneg.2 hx)])
  · positivity

/-- For `β ≥ 0`: `(1 - 1{A ≤ t}) e^{-β A} ≤ e^{-β t}`. -/
lemma cf_compl_specProj_mul_gibbs_le (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) {β : ℝ}
    (hβ : 0 ≤ β) (t : ℝ) :
    (1 - specProj A t) * gibbsWeight β A ≤ algebraMap ℝ (E →L[ℂ] E) (Real.exp (-(β * t))) := by
  have h1 : (1 : E →L[ℂ] E) - specProj A t =
      cfc (fun x : ℝ => 1 - (if x ≤ t then (1 : ℝ) else 0)) A := by
    rw [cfc_sub _ _ A (cf_continuousOn _ A) (cf_continuousOn _ A), cfc_const_one ℝ A]
    rfl
  rw [h1, gibbsWeight, ← cfc_mul _ _ A (cf_continuousOn _ A) (cf_continuousOn _ A)]
  refine cfc_le_algebraMap _ _ A (fun x _ => ?_) (cf_continuousOn _ A)
  split_ifs with hx
  · simp only [sub_self, zero_mul]
    positivity
  · simp only [sub_zero, one_mul]
    exact Real.exp_le_exp.2
      (by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hx)) hβ])

/-- For `β ≥ 0`: `e^{-β ‖A‖} ≤ e^{-β A}`. -/
lemma cf_algebraMap_le_gibbs (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) {β : ℝ} (hβ : 0 ≤ β) :
    algebraMap ℝ (E →L[ℂ] E) (Real.exp (-(β * ‖A‖))) ≤ gibbsWeight β A := by
  refine algebraMap_le_cfc _ _ A (fun x hx => ?_) (cf_continuousOn _ A)
  have : x ≤ ‖A‖ :=
    (le_algebraMap_iff_spectrum_le hA).1 (IsSelfAdjoint.le_algebraMap_norm_self A hA) x hx
  exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left this hβ])

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- A positive linear map is monotone. -/
lemma cf_map_mono (Φ : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E))
    (hΦ : ∀ A : E →L[ℂ] E, A.IsPositive → (Φ A).IsPositive) {X Y : E →L[ℂ] E} (h : X ≤ Y) :
    Φ X ≤ Φ Y := by
  rw [ContinuousLinearMap.le_def] at h ⊢
  rw [← map_sub]
  exact hΦ _ h

omit [FiniteDimensional ℂ E] in
/-- `(A + B) ρ (A + B)* ≤ (1 + t) A ρ A* + (1 + 1/t) B ρ B*` for positive `ρ` and `t > 0`. -/
lemma cf_conj_add_le {ρ : E →L[ℂ] E} (hρ : 0 ≤ ρ) (A B : E →L[ℂ] E) {t : ℝ} (ht : 0 < t) :
    (A + B) * ρ * star (A + B) ≤
      ((1 + t : ℝ) : ℂ) • (A * ρ * star A) + ((1 + t⁻¹ : ℝ) : ℂ) • (B * ρ * star B) := by
  have key : ((1 + t : ℝ) : ℂ) • (A * ρ * star A) + ((1 + t⁻¹ : ℝ) : ℂ) • (B * ρ * star B) -
      (A + B) * ρ * star (A + B) =
      ((t⁻¹ : ℝ) : ℂ) • ((((t : ℝ) : ℂ) • A - B) * ρ * star (((t : ℝ) : ℂ) • A - B)) := by
    simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, mul_add,
      add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    match_scalars <;> field_simp <;> ring
  rw [← sub_nonneg, key]
  refine smul_nonneg ?_ (star_right_conjugate_nonneg hρ _)
  exact Complex.zero_le_real.2 (inv_nonneg.2 ht.le)

/-! ### The Gibbs weight and the final scalar inequality -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- A density operator lives on a nonzero space. -/
lemma cf_nontrivial_of_density {ρ : E →L[ℂ] E} (hρ : IsDensity ρ) : Nontrivial E := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h0 : ρ = 0 := by
    ext x
    exact Subsingleton.elim _ _
  have := hρ.2
  rw [h0, tr] at this
  simp at this

lemma cf_tr_gibbs_ne_zero (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) [Nontrivial E] {β : ℝ}
    (hβ : 0 ≤ β) : tr (gibbsWeight β A) ≠ 0 := by
  have h := cf_tr_mono (cf_algebraMap_le_gibbs A hA hβ)
  rw [cf_tr_algebraMap] at h
  have hpos : (0 : ℂ) < ((Real.exp (-(β * ‖A‖)) : ℝ) : ℂ) * (Module.finrank ℂ E : ℂ) := by
    have : (0 : ℝ) < Real.exp (-(β * ‖A‖)) * (Module.finrank ℂ E : ℝ) :=
      mul_pos (Real.exp_pos _) (Nat.cast_pos.2 Module.finrank_pos)
    exact_mod_cast Complex.zero_lt_real.2 this
  exact (hpos.trans_le h).ne'

/-- A linear map fixing the Gibbs state fixes the Gibbs weight. -/
lemma cf_map_gibbsWeight (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) [Nontrivial E] {β : ℝ}
    (hβ : 0 ≤ β) (Φ : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E))
    (hΦgibbs : Φ (gibbsState β H) = gibbsState β H) : Φ (gibbsWeight β H) = gibbsWeight β H := by
  have hne := cf_tr_gibbs_ne_zero H hH hβ
  rw [gibbsState, map_smul] at hΦgibbs
  exact smul_right_injective _ (inv_ne_zero hne) hΦgibbs

/-- The last inequality: `2 e^{-η n} + e^{(log 2 - β λ) n} ≤ 3 e^{-κ₀ n}` when `β λ ≥ 2 log 2`. -/
lemma cf_final_le (lam B β : ℝ) (n : ℕ) (hlog : Real.log 2 - β * lam ≤ -Real.log 2) :
    2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ≤
      3 * Real.exp (-(kappa0 lam B) * n) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hκη : kappa0 lam B ≤ eta lam B := min_le_left _ _
  have hκl : kappa0 lam B ≤ Real.log 2 := min_le_right _ _
  have h1 : Real.exp (-(eta lam B) * n) ≤ Real.exp (-(kappa0 lam B) * n) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hκη) hn0)
  have h2 : Real.exp ((Real.log 2 - β * lam) * n) ≤ Real.exp (-(kappa0 lam B) * n) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hn0)
  linarith

/-! ### Energy confinement -/

/-- Time-uniform energy confinement for the physical state, assuming the spectral-window bound
`‖(1 - Q_{3λ/2}) P_{λ/2}‖ ≤ e^{-η n}` in place of the bandwidth and perturbation-size hypotheses
from which it follows. -/
theorem prop_4_1_of_window (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε β : ℝ) (hlam : 0 < lam)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n)
    (hβ : 2 * Real.log 2 / lam ≤ β) (Φ : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E))
    (hΦpos : ∀ A : E →L[ℂ] E, A.IsPositive → (Φ A).IsPositive)
    (hΦtr : ∀ A : E →L[ℂ] E, tr (Φ A) = tr A)
    (hΦgibbs : Φ (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V)) (ρ₀ : E →L[ℂ] E)
    (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀)
    (hwin : ‖(1 - specProj (H₀ + V) (3 * lam / 2 * n)) * specProj H₀ (lam / 2 * n)‖ ≤
      Real.exp (-(eta lam B) * n)) :
    (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ ρ₀)).im = 0 ∧
      (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ ρ₀)).re ≤
        2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ∧
      2 * Real.exp (-(eta lam B) * n) + Real.exp ((Real.log 2 - β * lam) * n) ≤
        3 * Real.exp (-(kappa0 lam B) * n) := by
  -- scalar facts
  have hβlam : 2 * Real.log 2 ≤ β * lam := (div_le_iff₀ hlam).1 hβ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hβpos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log 2 - β * lam ≤ -Real.log 2 := by linarith
  -- names
  set H := H₀ + V with hHdef
  have hH : IsSelfAdjoint H := hH₀.add hV
  set P := specProj H₀ (lam / 2 * n) with hPdef
  set Q' := specProj H (3 * lam / 2 * n) with hQ'def
  set Q := specProj H (5 * lam / 2 * n) with hQdef
  set W := Real.exp (-(eta lam B) * n) with hWdef
  set g := Real.exp ((Real.log 2 - β * lam) * n) with hgdef
  suffices hmain : tr ((1 - Q) * Φ ρ₀) ≤ ((2 * W + g : ℝ) : ℂ) by
    rw [Complex.le_def] at hmain
    exact ⟨by simpa using hmain.2, by simpa using hmain.1, cf_final_le lam B β n hlog⟩
  have hWpos : 0 < W := Real.exp_pos _
  have hg0 : 0 ≤ g := (Real.exp_pos _).le
  have hρpos : 0 ≤ ρ₀ := ContinuousLinearMap.nonneg_iff_isPositive.2 hρ₀.1
  have : Nontrivial E := cf_nontrivial_of_density hρ₀
  have hΦG : Φ (gibbsWeight β H) = gibbsWeight β H :=
    cf_map_gibbsWeight H hH hβpos.le Φ hΦgibbs
  have hR : IsSelfAdjoint (1 - Q) := (IsSelfAdjoint.one _).sub (cf_specProj_isSelfAdjoint H _)
  have hRR : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, one_mul, mul_sub, mul_one, cf_specProj_mul_self H, sub_self, sub_zero]
  -- the functional `Y ↦ tr ((1 - Q) Φ Y)` is bounded by the trace on positive operators
  have hf_le_tr : ∀ Y : E →L[ℂ] E, 0 ≤ Y → tr ((1 - Q) * Φ Y) ≤ tr Y := by
    intro Y hY
    have hΦY : 0 ≤ Φ Y := ContinuousLinearMap.nonneg_iff_isPositive.2
      (hΦpos Y (ContinuousLinearMap.nonneg_iff_isPositive.1 hY))
    have := cf_tr_proj_mul_nonneg (cf_specProj_isSelfAdjoint H (5 * lam / 2 * n))
      (cf_specProj_mul_self H (5 * lam / 2 * n)) hΦY
    rw [sub_mul, one_mul, cf_tr_sub, hΦtr]
    exact sub_le_self _ this
  -- the high-energy part of the evolved low-energy piece `Q' ρ₀ Q'`
  have hσ : tr ((1 - Q) * Φ (Q' * ρ₀ * Q')) ≤ (g : ℂ) := by
    have hρ1 : ρ₀ ≤ 1 := by
      have := cf_le_algebraMap_re_tr hρpos
      rwa [hρ₀.2, Complex.one_re, map_one] at this
    have h1 : Q' * ρ₀ * Q' ≤ Q' := by
      have := (cf_specProj_isSelfAdjoint H (3 * lam / 2 * n)).conjugate_le_conjugate hρ1
      rwa [mul_one, cf_specProj_mul_self H] at this
    have h2 := cf_specProj_le_smul_gibbs H hβpos.le (3 * lam / 2 * n)
    have h3 : Φ (Q' * ρ₀ * Q') ≤
        Real.exp (β * (3 * lam / 2 * n)) • gibbsWeight β H := by
      have := cf_map_mono Φ hΦpos (h1.trans h2)
      rwa [LinearMap.map_smul_of_tower, hΦG] at this
    have h4 := cf_tr_proj_mul_mono hR hRR h3
    rw [mul_smul_comm, cf_tr_real_smul] at h4
    have h5 := cf_tr_mono (cf_compl_specProj_mul_gibbs_le H hH hβpos.le (5 * lam / 2 * n))
    rw [cf_tr_algebraMap] at h5
    have hc : Real.exp (β * (3 * lam / 2 * n)) * Real.exp (-(β * (5 * lam / 2 * n))) *
        (2 : ℝ) ^ n = g := by
      rw [← Real.exp_add, show (2 : ℝ) ^ n = Real.exp (n * Real.log 2) by
        rw [Real.exp_nat_mul, Real.exp_log two_pos], ← Real.exp_add, hgdef]
      congr 1
      ring
    have hdimR : (Module.finrank ℂ E : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hdim
    have h6 : Real.exp (β * (3 * lam / 2 * n)) * (Real.exp (-(β * (5 * lam / 2 * n))) *
        (Module.finrank ℂ E : ℝ)) ≤ g := by
      rw [← hc, mul_assoc]
      gcongr
    calc tr ((1 - Q) * Φ (Q' * ρ₀ * Q'))
        ≤ ((Real.exp (β * (3 * lam / 2 * n)) : ℝ) : ℂ) * tr ((1 - Q) * gibbsWeight β H) := h4
      _ ≤ ((Real.exp (β * (3 * lam / 2 * n)) : ℝ) : ℂ) *
          (((Real.exp (-(β * (5 * lam / 2 * n)))) : ℝ) * (Module.finrank ℂ E : ℂ)) :=
          mul_le_mul_of_nonneg_left h5 (Complex.zero_le_real.2 (Real.exp_pos _).le)
      _ = ((Real.exp (β * (3 * lam / 2 * n)) * (Real.exp (-(β * (5 * lam / 2 * n))) *
          (Module.finrank ℂ E : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      _ ≤ (g : ℂ) := Complex.real_le_real.2 h6
  -- the leaked piece `(1 - Q') P ρ₀ P (1 - Q')`
  set Bm := (1 - Q') * P with hBmdef
  have hτ : tr ((1 - Q) * Φ (Bm * ρ₀ * star Bm)) ≤ ((W ^ 2 : ℝ) : ℂ) := by
    calc tr ((1 - Q) * Φ (Bm * ρ₀ * star Bm)) ≤ tr (Bm * ρ₀ * star Bm) :=
          hf_le_tr _ (star_right_conjugate_nonneg hρpos Bm)
      _ ≤ ((‖Bm‖ ^ 2 : ℝ) : ℂ) * tr ρ₀ := cf_tr_conj_le hρpos Bm
      _ = ((‖Bm‖ ^ 2 : ℝ) : ℂ) := by rw [hρ₀.2, mul_one]
      _ ≤ ((W ^ 2 : ℝ) : ℂ) :=
          Complex.real_le_real.2 (pow_le_pow_left₀ (norm_nonneg _) hwin 2)
  -- main bound, in the order of `ℂ`
  by_cases hW : 1 / 2 ≤ W
  · calc tr ((1 - Q) * Φ ρ₀) ≤ tr ρ₀ := hf_le_tr ρ₀ hρpos
      _ = ((1 : ℝ) : ℂ) := by rw [hρ₀.2, Complex.ofReal_one]
      _ ≤ ((2 * W + g : ℝ) : ℂ) := Complex.real_le_real.2 (by linarith)
  · replace hW : W < 1 / 2 := not_le.1 hW
    have hg2 : g ≤ 1 / 2 := by
      have : (Real.log 2 - β * lam) * n ≤ -Real.log 2 := by nlinarith
      calc g ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 this
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    have hP : star P = P := (cf_specProj_isSelfAdjoint H₀ _).star_eq
    have hQ' : star Q' = Q' := (cf_specProj_isSelfAdjoint H _).star_eq
    have e1 : Q' * P + Bm = P := by
      rw [hBmdef, ← add_mul, add_sub_cancel, one_mul]
    have e4 : Q' * P * ρ₀ * star (Q' * P) = Q' * ρ₀ * Q' := by
      rw [star_mul, hP, hQ']
      calc Q' * P * ρ₀ * (P * Q') = Q' * (P * ρ₀ * P) * Q' := by noncomm_ring
        _ = Q' * ρ₀ * Q' := by rw [hsupp]
    have hdec : ρ₀ ≤ ((1 + W : ℝ) : ℂ) • (Q' * ρ₀ * Q') +
        ((1 + W⁻¹ : ℝ) : ℂ) • (Bm * ρ₀ * star Bm) := by
      have := cf_conj_add_le hρpos (Q' * P) Bm hWpos
      rwa [e4, e1, hP, hsupp] at this
    have hmono := cf_tr_proj_mul_mono hR hRR (cf_map_mono Φ hΦpos hdec)
    rw [map_add, map_smul, map_smul, mul_add, mul_smul_comm, mul_smul_comm, cf_tr_add,
      cf_tr_smul, cf_tr_smul] at hmono
    have hreal : (1 + W) * g + (1 + W⁻¹) * W ^ 2 ≤ 2 * W + g := by
      have : (1 + W⁻¹) * W ^ 2 = W ^ 2 + W := by
        rw [add_mul, one_mul, sq, inv_mul_cancel_left₀ hWpos.ne']
      rw [this]
      nlinarith [mul_nonneg hWpos.le (by linarith : (0 : ℝ) ≤ 1 - g - W)]
    calc tr ((1 - Q) * Φ ρ₀) ≤ _ := hmono
      _ ≤ ((1 + W : ℝ) : ℂ) * (g : ℂ) + ((1 + W⁻¹ : ℝ) : ℂ) * ((W ^ 2 : ℝ) : ℂ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hσ (Complex.zero_le_real.2 (by positivity)))
          (mul_le_mul_of_nonneg_left hτ (Complex.zero_le_real.2 (by positivity)))
      _ = (((1 + W) * g + (1 + W⁻¹) * W ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ ≤ ((2 * W + g : ℝ) : ℂ) := Complex.real_le_real.2 hreal

end PassiveMemory
