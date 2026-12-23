-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Confinement
public import PassiveMemory.Proofs.Transfer
public import PassiveMemory.Proofs.Spectral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# The trace norm

The trace norm `‖X‖₁` is defined as the dual of the operator norm,
`‖X‖₁ = sup { |Tr(A X)| : ‖A‖ ≤ 1 }`. This file proves its basic properties:

* the duality bound `|Tr(A X)| ≤ ‖A‖ ‖X‖₁` and the converse test `traceNorm_le_of_forall`;
* it is a seminorm that is invariant under the adjoint;
* `‖V X W†‖₁ ≤ ‖V‖ ‖W‖ ‖X‖₁` for operators `V`, `W` into a second space;
* `‖X‖₁ = Tr X` for a positive operator `X`;
* a self-adjoint operator `Y` is a difference `Y₊ - Y₋` of positive operators with
  `‖Y‖₁ = Tr Y₊ + Tr Y₋`.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

/-! ### Traces -/

omit [CompleteSpace E] [CompleteSpace G] in
/-- The trace is cyclic, also for operators between two different spaces. -/
theorem tr_comp_comm (S : E →L[ℂ] G) (T : G →L[ℂ] E) : tr (S ∘L T) = tr (T ∘L S) := by
  simp only [tr]
  exact LinearMap.trace_comp_comm' _ _

/-- The trace of the adjoint is the complex conjugate of the trace. -/
theorem tr_adjoint (X : E →L[ℂ] E) :
    tr (ContinuousLinearMap.adjoint X) = (starRingEnd ℂ) (tr X) := by
  simp only [tr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E), map_sum,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

omit [CompleteSpace E] in
/-- The trace is bounded by the dimension times the operator norm. -/
theorem tn_norm_tr_le (B : E →L[ℂ] E) : ‖tr B‖ ≤ (Module.finrank ℂ E : ℝ) * ‖B‖ := by
  rw [tr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ E)]
  simp only [ContinuousLinearMap.coe_coe]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i, ‖⟪stdOrthonormalBasis ℂ E i, B (stdOrthonormalBasis ℂ E i)⟫_ℂ‖ ≤ ‖B‖ := by
    intro i
    calc _ ≤ ‖stdOrthonormalBasis ℂ E i‖ * ‖B (stdOrthonormalBasis ℂ E i)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖stdOrthonormalBasis ℂ E i‖ * (‖B‖ * ‖stdOrthonormalBasis ℂ E i‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ := by rw [OrthonormalBasis.norm_eq_one]; ring
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  simp

/-! ### The duality bound -/

/-- The set whose supremum defines the trace norm is bounded above. -/
theorem traceNorm_bddAbove (X : E →L[ℂ] E) :
    BddAbove {x : ℝ | ∃ A : E →L[ℂ] E, ‖A‖ ≤ 1 ∧ ‖tr (A * X)‖ = x} := by
  refine ⟨(Module.finrank ℂ E : ℝ) * ‖X‖, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  have hAX : ‖A * X‖ ≤ ‖X‖ :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (one_mul _))
  exact (tn_norm_tr_le _).trans (mul_le_mul_of_nonneg_left hAX (Nat.cast_nonneg _))

/-- `|Tr(A X)| ≤ ‖X‖₁` for a contraction `A`. -/
theorem tn_norm_tr_mul_le_traceNorm (A X : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) :
    ‖tr (A * X)‖ ≤ traceNorm X :=
  le_csSup (traceNorm_bddAbove X) ⟨A, hA, rfl⟩

/-- `|Tr(A X)| ≤ ‖A‖ ‖X‖₁`. -/
theorem norm_tr_mul_le (A X : E →L[ℂ] E) : ‖tr (A * X)‖ ≤ ‖A‖ * traceNorm X := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp [tr]
  have ha : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hinv : ‖((‖A‖⁻¹ : ℝ) : ℂ)‖ = ‖A‖⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
  have h1 : ‖((‖A‖⁻¹ : ℝ) : ℂ) • A‖ ≤ 1 := by
    rw [norm_smul, hinv, inv_mul_cancel₀ ha.ne']
  have h2 := tn_norm_tr_mul_le_traceNorm _ X h1
  rw [smul_mul_assoc, cf_tr_smul, norm_mul, hinv] at h2
  exact (inv_mul_le_iff₀ ha).1 h2

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- To bound the trace norm by `c`, bound `|Tr(A X)|` by `c` for every contraction `A`. -/
theorem traceNorm_le_of_forall {X : E →L[ℂ] E} {c : ℝ}
    (h : ∀ A : E →L[ℂ] E, ‖A‖ ≤ 1 → ‖tr (A * X)‖ ≤ c) : traceNorm X ≤ c :=
  csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem traceNorm_nonneg (X : E →L[ℂ] E) : 0 ≤ traceNorm X :=
  (norm_nonneg _).trans (tn_norm_tr_mul_le_traceNorm 0 X (by simp))

theorem traceNorm_zero : traceNorm (0 : E →L[ℂ] E) = 0 :=
  le_antisymm (traceNorm_le_of_forall fun A _ => by simp [tr]) (traceNorm_nonneg 0)

/-! ### Seminorm properties -/

theorem traceNorm_add_le (X Y : E →L[ℂ] E) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y :=
  traceNorm_le_of_forall fun A hA => by
    rw [mul_add, cf_tr_add]
    exact (norm_add_le _ _).trans (add_le_add (tn_norm_tr_mul_le_traceNorm A X hA)
      (tn_norm_tr_mul_le_traceNorm A Y hA))

/-- `‖c X‖₁ ≤ |c| ‖X‖₁`. -/
theorem tn_traceNorm_smul_le (c : ℂ) (X : E →L[ℂ] E) : traceNorm (c • X) ≤ ‖c‖ * traceNorm X :=
  traceNorm_le_of_forall fun A hA => by
    rw [mul_smul_comm, cf_tr_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (tn_norm_tr_mul_le_traceNorm A X hA) (norm_nonneg c)

theorem traceNorm_smul (c : ℂ) (X : E →L[ℂ] E) : traceNorm (c • X) = ‖c‖ * traceNorm X := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [traceNorm_zero]
  refine le_antisymm (tn_traceNorm_smul_le c X) ?_
  have h := tn_traceNorm_smul_le c⁻¹ (c • X)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  calc ‖c‖ * traceNorm X ≤ ‖c‖ * (‖c‖⁻¹ * traceNorm (c • X)) :=
        mul_le_mul_of_nonneg_left h hc'.le
    _ = traceNorm (c • X) := by rw [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul]

theorem traceNorm_neg (X : E →L[ℂ] E) : traceNorm (-X) = traceNorm X := by
  rw [← neg_one_smul ℂ X, traceNorm_smul, norm_neg, norm_one, one_mul]

theorem traceNorm_sub_le (X Y : E →L[ℂ] E) : traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  simpa only [sub_eq_add_neg, traceNorm_neg] using traceNorm_add_le X (-Y)

theorem traceNorm_sum_le {ι : Type*} (s : Finset ι) (X : ι → E →L[ℂ] E) :
    traceNorm (∑ i ∈ s, X i) ≤ ∑ i ∈ s, traceNorm (X i) := by
  classical
  refine Finset.induction_on s (by simp [traceNorm_zero]) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- `Tr(A X†)` is the complex conjugate of `Tr(A† X)`. -/
theorem tn_tr_mul_adjoint (A X : E →L[ℂ] E) :
    tr (A * ContinuousLinearMap.adjoint X) =
      (starRingEnd ℂ) (tr (ContinuousLinearMap.adjoint A * X)) := by
  rw [cf_tr_mul_comm (ContinuousLinearMap.adjoint A) X, ← tr_adjoint]
  congr 1
  simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]

/-- `‖X†‖₁ ≤ ‖X‖₁`. -/
theorem tn_traceNorm_adjoint_le (X : E →L[ℂ] E) :
    traceNorm (ContinuousLinearMap.adjoint X) ≤ traceNorm X :=
  traceNorm_le_of_forall fun A hA => by
    rw [tn_tr_mul_adjoint, Complex.norm_conj]
    exact tn_norm_tr_mul_le_traceNorm _ X (by rwa [LinearIsometryEquiv.norm_map])

/-- The trace norm is invariant under the adjoint. -/
theorem traceNorm_adjoint (X : E →L[ℂ] E) :
    traceNorm (ContinuousLinearMap.adjoint X) = traceNorm X :=
  le_antisymm (tn_traceNorm_adjoint_le X)
    (by simpa using tn_traceNorm_adjoint_le (ContinuousLinearMap.adjoint X))

/-- `‖V X W†‖₁ ≤ ‖V‖ ‖W‖ ‖X‖₁` for operators `V, W : E → G`. -/
theorem traceNorm_conj_le (V W : E →L[ℂ] G) (X : E →L[ℂ] E) :
    traceNorm (V ∘L X ∘L ContinuousLinearMap.adjoint W) ≤ ‖V‖ * ‖W‖ * traceNorm X := by
  refine traceNorm_le_of_forall fun A hA => ?_
  have htr : tr (A * (V ∘L X ∘L ContinuousLinearMap.adjoint W)) =
      tr ((ContinuousLinearMap.adjoint W ∘L A ∘L V) * X) := by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
      tr_comp_comm (A ∘L V ∘L X) (ContinuousLinearMap.adjoint W)
  have hnorm : ‖ContinuousLinearMap.adjoint W ∘L A ∘L V‖ ≤ ‖V‖ * ‖W‖ := by
    calc _ ≤ ‖ContinuousLinearMap.adjoint W‖ * (‖A‖ * ‖V‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖W‖ * (1 * ‖V‖) := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖V‖ * ‖W‖ := by ring
  rw [htr]
  exact (norm_tr_mul_le _ X).trans (mul_le_mul_of_nonneg_right hnorm (traceNorm_nonneg X))

/-! ### Positive and self-adjoint operators -/

omit [CompleteSpace E] in
/-- The real part of the trace of a positive operator is the sum of its eigenvalues. -/
theorem tn_re_tr_eq_sum {X : E →L[ℂ] E} (hX : X.IsPositive) :
    (tr X).re = ∑ i, hX.isSymmetric.eigenvalues rfl i :=
  hX.isSymmetric.re_trace_eq_sum_eigenvalues rfl

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The identity operator is a contraction. -/
theorem tn_norm_one_le : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

/-- The trace norm of a positive operator is its trace. -/
theorem traceNorm_of_isPositive {X : E →L[ℂ] E} (hX : X.IsPositive) :
    traceNorm X = (tr X).re := by
  refine le_antisymm (traceNorm_le_of_forall fun A hA => ?_) ?_
  · refine (tr_norm_tr_mul_le_sum A X hX rfl).trans ?_
    rw [tn_re_tr_eq_sum hX]
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right
      (hX.toLinearMap.nonneg_eigenvalues rfl i) ?_
    exact (A.le_opNorm _).trans (by rw [OrthonormalBasis.norm_eq_one, mul_one]; exact hA)
  · calc (tr X).re ≤ ‖tr X‖ := Complex.re_le_norm _
      _ = ‖tr (1 * X)‖ := by rw [one_mul]
      _ ≤ traceNorm X := tn_norm_tr_mul_le_traceNorm 1 X tn_norm_one_le

omit [CompleteSpace E] in
/-- A positive operator with trace zero is zero. -/
theorem eq_zero_of_isPositive_of_tr_re_eq_zero {X : E →L[ℂ] E} (hX : X.IsPositive)
    (h : (tr X).re = 0) : X = 0 := by
  have hzero : ∀ i, hX.isSymmetric.eigenvalues rfl i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hX.toLinearMap.nonneg_eigenvalues rfl j).1
      ((tn_re_tr_eq_sum hX).symm.trans h) i (Finset.mem_univ i)
  have hlin : (X : E →ₗ[ℂ] E) = 0 :=
    (hX.isSymmetric.eigenvectorBasis rfl).toBasis.ext fun i => by
      rw [OrthonormalBasis.coe_toBasis, hX.isSymmetric.apply_eigenvectorBasis, hzero i]
      simp
  ext x
  exact LinearMap.congr_fun hlin x

omit [CompleteSpace E] in
/-- The trace of a positive operator is a nonnegative real number. -/
theorem tr_re_nonneg_of_isPositive {X : E →L[ℂ] E} (hX : X.IsPositive) : 0 ≤ (tr X).re := by
  rw [tn_re_tr_eq_sum hX]
  exact Finset.sum_nonneg fun i _ => hX.toLinearMap.nonneg_eigenvalues rfl i

omit [CompleteSpace E] in
/-- The trace of a positive operator is real. -/
theorem tr_eq_re_of_isPositive {X : E →L[ℂ] E} (hX : X.IsPositive) :
    tr X = ((tr X).re : ℂ) := by
  have h := (Complex.nonneg_iff.1 (cf_tr_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hX))).2
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact h.symm)

/-- A self-adjoint operator is the difference of its positive and negative parts. -/
theorem tn_posPart_sub_negPart {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y) :
    Y = cfc (fun x : ℝ => max x 0) Y - cfc (fun x : ℝ => max (-x) 0) Y := by
  rw [← cfc_sub (fun x : ℝ => max x 0) (fun x : ℝ => max (-x) 0) Y (cf_continuousOn _ Y)
    (cf_continuousOn _ Y)]
  conv_lhs => rw [← cfc_id' ℝ Y hY]
  refine cfc_congr fun x _ => ?_
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), zero_sub, neg_neg]

/-- The sign of a self-adjoint operator times the operator is the sum of its positive and
negative parts. -/
theorem tn_sign_mul {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y) :
    cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) Y * Y =
      cfc (fun x : ℝ => max x 0) Y + cfc (fun x : ℝ => max (-x) 0) Y := by
  have h1 : cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) Y * Y =
      cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) Y * cfc (fun x : ℝ => x) Y := by
    rw [cfc_id' ℝ Y hY]
  rw [h1, ← cfc_mul _ _ Y (cf_continuousOn _ Y) (cf_continuousOn _ Y),
    ← cfc_add (a := Y) _ _ (cf_continuousOn _ Y) (cf_continuousOn _ Y)]
  refine cfc_congr fun x _ => ?_
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]
    ring
  · have hx' : x ≤ 0 := (not_le.1 hx).le
    rw [ite_eq_right hx, max_eq_right hx', max_eq_left (neg_nonneg.2 hx')]
    ring

omit [FiniteDimensional ℂ E] in
/-- The sign of a self-adjoint operator is a contraction. -/
theorem tn_norm_sign_le (Y : E →L[ℂ] E) :
    ‖cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) Y‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x _
  split <;> simp

/-- A self-adjoint operator `Y` is a difference of two positive operators `Y₊`, `Y₋` with
`‖Y‖₁ = Tr Y₊ + Tr Y₋` (its positive and negative parts). -/
theorem exists_pos_parts {Y : E →L[ℂ] E} (hY : IsSelfAdjoint Y) :
    ∃ Yp Ym : E →L[ℂ] E, Yp.IsPositive ∧ Ym.IsPositive ∧ Y = Yp - Ym ∧
      traceNorm Y = (tr Yp).re + (tr Ym).re := by
  have hp : (cfc (fun x : ℝ => max x 0) Y).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.1 (cfc_nonneg fun x _ => le_max_right _ _)
  have hm : (cfc (fun x : ℝ => max (-x) 0) Y).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.1 (cfc_nonneg fun x _ => le_max_right _ _)
  have hdec := tn_posPart_sub_negPart hY
  refine ⟨_, _, hp, hm, hdec, le_antisymm ?_ ?_⟩
  · calc traceNorm Y = traceNorm (cfc (fun x : ℝ => max x 0) Y - cfc (fun x : ℝ => max (-x) 0) Y) :=
          congrArg traceNorm hdec
      _ ≤ _ := traceNorm_sub_le _ _
      _ = _ := by rw [traceNorm_of_isPositive hp, traceNorm_of_isPositive hm]
  · calc (tr (cfc (fun x : ℝ => max x 0) Y)).re + (tr (cfc (fun x : ℝ => max (-x) 0) Y)).re
        = (tr (cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) Y * Y)).re := by
          rw [tn_sign_mul hY, cf_tr_add, Complex.add_re]
      _ ≤ ‖tr (cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) Y * Y)‖ := Complex.re_le_norm _
      _ ≤ traceNorm Y := tn_norm_tr_mul_le_traceNorm _ Y (tn_norm_sign_le Y)

end PassiveMemory
