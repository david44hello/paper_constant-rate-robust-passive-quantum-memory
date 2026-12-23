-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Energy cuts

Every scalar function restricts to a continuous function on the finite spectrum.
In particular the sharp cut at an eigenvalue includes the whole eigenspace.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open ContinuousLinearMap IsometricContinuousFunctionalCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

theorem finite_real_spectrum (A : E →L[ℂ] E) : (spectrum ℝ A).Finite := by
  rw [← spectrum.preimage_algebraMap ℂ, ContinuousLinearMap.spectrum_eq]
  exact (Module.End.finite_spectrum _).preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn

theorem continuousOn_spectrum (A : E →L[ℂ] E) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) :=
  (finite_real_spectrum A).continuousOn f

omit [FiniteDimensional ℂ E] in
theorem specProj_selfAdjoint (A : E →L[ℂ] E) (t : ℝ) : IsSelfAdjoint (specProj A t) :=
  cfc_predicate (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) A

theorem specProj_mul (A : E →L[ℂ] E) (s t : ℝ) :
    specProj A s * specProj A t = specProj A (min s t) := by
  unfold specProj
  rw [← cfc_mul _ _ _ (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
  apply cfc_congr
  intro x _
  by_cases hs : x ≤ s <;> by_cases ht : x ≤ t <;> simp [hs, ht]

theorem specProj_idem (A : E →L[ℂ] E) (t : ℝ) :
    specProj A t * specProj A t = specProj A t := by
  rw [specProj_mul, min_self]

omit [FiniteDimensional ℂ E] in
theorem norm_specProj_le (A : E →L[ℂ] E) (t : ℝ) : ‖specProj A t‖ ≤ 1 := by
  unfold specProj
  apply norm_cfc_le zero_le_one
  intro x _
  split <;> simp

variable {A : E →L[ℂ] E}

omit [FiniteDimensional ℂ E] in
theorem specProj_commute (hA : IsSelfAdjoint A) (t : ℝ) : Commute A (specProj A t) := by
  simpa only [cfc_id ℝ A hA, specProj] using
    cfc_commute_cfc (id : ℝ → ℝ) (fun x => if x ≤ t then 1 else 0) A

theorem one_sub_specProj (hA : IsSelfAdjoint A) (t : ℝ) :
    1 - specProj A t = cfc (fun x : ℝ => 1 - if x ≤ t then (1 : ℝ) else 0) A := by
  rw [cfc_sub _ _ _ (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
    cfc_const_one ℝ A hA, specProj]

theorem norm_one_sub_specProj_le (hA : IsSelfAdjoint A) (t : ℝ) : ‖1 - specProj A t‖ ≤ 1 := by
  rw [one_sub_specProj hA]
  apply norm_cfc_le zero_le_one
  intro x _
  split <;> simp

omit [FiniteDimensional ℂ E] in
theorem specProj_eq_one (hA : IsSelfAdjoint A) {t : ℝ} (ht : ‖A‖ ≤ t) : specProj A t = 1 := by
  unfold specProj
  refine (cfc_congr (g := fun _ => 1) ?_).trans (cfc_const_one ℝ A hA)
  intro x hx
  exact ite_eq_left ((le_abs_self _).trans ((norm_spectrum_le A hx hA).trans ht))

omit [FiniteDimensional ℂ E] in
theorem specProj_eq_zero (hA : IsSelfAdjoint A) {t : ℝ} (ht : t < -‖A‖) : specProj A t = 0 := by
  unfold specProj
  refine (cfc_congr (g := fun _ => 0) ?_).trans (cfc_const_zero ℝ A)
  intro x hx
  exact ite_eq_right (not_le.mpr (ht.trans_le ((neg_le_neg (norm_spectrum_le A hx hA)).trans
    (neg_abs_le x))))

/-- Upper bound on the low spectral subspace. -/
theorem specProj_le_energy (hA : IsSelfAdjoint A) (t : ℝ) (x : E) (hx : specProj A t x = x) :
    RCLike.re ⟪A x, x⟫_ℂ ≤ t * ‖x‖ ^ 2 := by
  let f : ℝ → ℝ := fun y => if y ≤ t then 1 else 0
  have h : A * specProj A t ≤ t • specProj A t := by
    have hm : cfc (fun y => y * f y) A ≤ cfc (fun y => t * f y) A := by
      apply cfc_mono _ (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)
      intro y _
      by_cases hy : y ≤ t <;> simp [f, hy]
    rw [cfc_mul (fun y : ℝ => y) f A (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
      cfc_id' ℝ A hA, cfc_const_mul t f A (continuousOn_spectrum _ _)] at hm
    exact hm
  have hq := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left x
  rw [sub_apply, ContinuousLinearMap.mul_def, comp_apply, ← algebraMap_smul ℂ t, smul_apply, hx, inner_sub_left,
    map_sub, sub_nonneg, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at hq
  exact hq

/-- Lower bound on the complementary spectral subspace. -/
theorem specProj_ge_energy (hA : IsSelfAdjoint A) (t : ℝ) (x : E)
    (hx : (1 - specProj A t) x = x) :
    t * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ := by
  let f : ℝ → ℝ := fun y => 1 - if y ≤ t then 1 else 0
  have h : t • (1 - specProj A t) ≤ A * (1 - specProj A t) := by
    rw [one_sub_specProj hA]
    have hm : cfc (fun y => t * f y) A ≤ cfc (fun y => y * f y) A := by
      apply cfc_mono _ (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)
      intro y _
      by_cases hy : y ≤ t
      · simp [f, hy]
      · simpa [f, hy] using (not_le.mp hy).le
    rw [cfc_mul (fun y : ℝ => y) f A (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
      cfc_id' ℝ A hA, cfc_const_mul t f A (continuousOn_spectrum _ _)] at hm
    exact hm
  have hq := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left x
  rw [sub_apply, ContinuousLinearMap.mul_def, comp_apply, ← algebraMap_smul ℂ t, smul_apply, hx, inner_sub_left,
    map_sub, sub_nonneg, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at hq
  exact hq

end PassiveMemory
