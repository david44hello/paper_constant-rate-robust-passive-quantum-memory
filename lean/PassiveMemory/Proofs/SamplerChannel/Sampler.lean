-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.SamplerChannel.Cone
public import PassiveMemory.Proofs.CkgAssembly
public import PassiveMemory.Proofs.CkgIntegrable
public import PassiveMemory.Proofs.CkgCohLeaves
public import PassiveMemory.Proofs.CkgDissLeaves
import Mathlib.Tactic.Module

/-!
# The Lindblad form of the sampler generators

For `β > 0`, `H = H†` and a measurable weight `γ` with values in `[0, 1]`, the generator is
`ℒ_β(X) = G X + X G† + Ψ(X)` with `G = -i B - K/2` and the completely positive map
`Ψ(X) = Σ_a ∫ γ(ω) Â^a(ω) X Â^a(ω)† dω`, and `Tr ℒ_β(X) = 0`.
-/

@[expose] public section

namespace PassiveMemory

open MeasureTheory
open scoped ComplexOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] in
/-- `K = Σ_a ∫ γ(ω) Â^a(ω)† Â^a(ω) dω` is self-adjoint for a nonnegative weight. -/
theorem ec_isSelfAdjoint_ckgK {ι : Type*} [Fintype ι] (β : ℝ) {γ : ℝ → ℝ} (hγ : ∀ ω, 0 ≤ γ ω)
    (H : E →L[ℂ] E) (A : ι → E →L[ℂ] E) : IsSelfAdjoint (ckgK β γ H A) := by
  refine IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun a _ => integral_nonneg fun ω => ?_)
  exact smul_nonneg (Complex.zero_le_real.2 (hγ ω)) (star_mul_self_nonneg _)

omit [FiniteDimensional ℂ E] in
/-- The eigenprojections are self-adjoint. -/
theorem ec_star_eigProj (H : E →L[ℂ] E) (x : ℝ) : star (eigProj H x) = eigProj H x :=
  (cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ H).star_eq

/-- The coherent term `B_γ` is self-adjoint for a nonnegative weight. -/
theorem ec_isSelfAdjoint_ckgCoherent {ι : Type*} [Fintype ι] (β : ℝ) {γ : ℝ → ℝ}
    (hγ : ∀ ω, 0 ≤ γ ω) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E) :
    IsSelfAdjoint (ckgCoherent β γ H A) := by
  have hK := (ec_isSelfAdjoint_ckgK β hγ H A).star_eq
  have hfin := (d56_heis_expand H hH).1
  rw [IsSelfAdjoint, ckgCoherent, j3_finsum_eq H (ckgK β γ H A) hfin
    (fun x y => ((Real.tanh (β * (x - y) / 4) : ℝ) : ℂ)), star_smul]
  have hS : star (∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset,
      ((Real.tanh (β * (x - y) / 4) : ℝ) : ℂ) • (eigProj H x * ckgK β γ H A * eigProj H y)) =
      -∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset,
        ((Real.tanh (β * (x - y) / 4) : ℝ) : ℂ) • (eigProj H x * ckgK β γ H A * eigProj H y) := by
    simp only [star_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_smul, star_mul, star_mul, ec_star_eigProj, ec_star_eigProj, hK, Complex.star_def,
      Complex.conj_ofReal, ← mul_assoc, ← neg_smul, ← Complex.ofReal_neg, ← Real.tanh_neg]
    congr 4
    ring
  rw [hS, smul_neg, ← neg_smul]
  congr 1
  simp
  ring

/-- Half the anticommutator, `Y ↦ (X ↦ ½ (Y X + X Y))`, as a continuous linear map. -/
noncomputable def ec_halfAnti : (E →L[ℂ] E) →L[ℂ] ECOp E :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) + (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip)

omit [FiniteDimensional ℂ E] in
/-- The value of half the anticommutator. -/
theorem ec_halfAnti_apply (Y X : E →L[ℂ] E) : ec_halfAnti Y X = (1 / 2 : ℂ) • (Y * X + X * Y) := rfl

/-- The weighted Lindblad term is the weighted sandwich minus half the anticommutator. -/
theorem ec_lindbladTerm_eq (c : ℂ) (J : E →L[ℂ] E) :
    c • LinearMap.toContinuousLinearMap (lindbladTerm J) =
      c • LinearMap.toContinuousLinearMap (sandwich J J) - ec_halfAnti (c • (star J * J)) := by
  refine ContinuousLinearMap.ext fun X => ?_
  change c • (sandwich J J X - (1 / 2 : ℂ) • (star J * J * X + X * (star J * J))) =
    c • sandwich J J X - (1 / 2 : ℂ) • (c • (star J * J) * X + X * c • (star J * J))
  simp only [smul_mul_assoc, mul_smul_comm]
  module

/-- One jump operator: the integrated Lindblad term is a completely positive map minus half the
anticommutator with `∫ γ(ω) Â(ω)† Â(ω) dω`. -/
theorem ec_dissipator_term {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ} (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : E →L[ℂ] E) :
    ∃ Ψ : ECOp E, IsCP (Ψ : SuperOp E E) ∧
      (∫ ω : ℝ, (γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTerm (oft β H A ω)) : ECOp E) =
        Ψ - ec_halfAnti (∫ ω : ℝ, (γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω)) := by
  obtain ⟨hK, hL, -⟩ := ckg_integrable β hβ H A hH γ hγm hγ
  have hD : Integrable fun ω : ℝ =>
      ec_halfAnti ((γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω)) :=
    (ec_halfAnti (E := E)).integrable_comp hK
  have hS : Integrable fun ω : ℝ =>
      (γ ω : ℂ) • LinearMap.toContinuousLinearMap (sandwich (oft β H A ω) (oft β H A ω)) := by
    exact (hL.add hD).congr (Filter.Eventually.of_forall fun ω =>
      eq_sub_iff_add_eq.1 (ec_lindbladTerm_eq (γ ω : ℂ) (oft β H A ω)))
  refine ⟨∫ ω : ℝ, (γ ω : ℂ) • LinearMap.toContinuousLinearMap
    (sandwich (oft β H A ω) (oft β H A ω)), ec_isCP_integral hS fun ω =>
      ec_isCP_smul (isCP_sandwich _) (hγ ω).1, ?_⟩
  have hc : ec_halfAnti (∫ ω : ℝ, (γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω)) =
      ∫ ω : ℝ, ec_halfAnti ((γ ω : ℂ) • (star (oft β H A ω) * oft β H A ω)) :=
    (ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (E := E →L[ℂ] E) (Fₗ := ECOp E)
      ec_halfAnti hK).symm
  rw [hc, ← integral_sub hS hD]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => ec_lindbladTerm_eq _ _)

/-- **The Lindblad form of the sampler:** `ℒ_β(X) = G X + X G† + Ψ(X)` with `Ψ` completely positive. -/
theorem ec_ckgGen_form {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ} (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E) :
    ∃ (G : E →L[ℂ] E) (Ψ : ECOp E), IsCP (Ψ : SuperOp E E) ∧
      ∀ X, ckgGen β γ H A X = G * X + X * star G + Ψ X := by
  choose Ψ hΨ hterm using fun a => ec_dissipator_term hβ hγm hγ hH (A a)
  have hKs := (ec_isSelfAdjoint_ckgK β (fun ω => (hγ ω).1) H A).star_eq
  have hBs := (ec_isSelfAdjoint_ckgCoherent β (fun ω => (hγ ω).1) hH A).star_eq
  refine ⟨(-Complex.I) • ckgCoherent β γ H A - (1 / 2 : ℂ) • ckgK β γ H A, ∑ a, Ψ a, ?_, fun X => ?_⟩
  · rw [ContinuousLinearMap.toLinearMap_sum]
    exact isCP_sum _ fun a _ => hΨ a
  · have hdiss : ckgDissipator β γ H A X = (∑ a, Ψ a) X - ec_halfAnti (ckgK β γ H A) X := by
      rw [ckgDissipator, LinearMap.sum_apply, ckgK, map_sum, _root_.sum_apply, _root_.sum_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hterm a]
      rfl
    have hgen : ckgGen β γ H A X = (-Complex.I) • (ckgCoherent β γ H A * X -
        X * ckgCoherent β γ H A) + ckgDissipator β γ H A X := rfl
    have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hgen, hdiss, ec_halfAnti_apply, star_sub, star_smul, star_smul, hBs, hKs, h2, star_neg,
      Complex.star_def, Complex.conj_I]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module

/-- The Heisenberg-picture generator annihilates the identity. -/
theorem ec_ckgGenDual_one {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ}
    (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (A : ι → E →L[ℂ] E) : ckgGenDual β γ H A 1 = 0 := by
  have hdiss : ckgDissipatorDual β γ H A 1 = 0 := by
    rw [ckgDissipatorDual, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    refine (ContinuousLinearMap.integral_apply
      (ckg_integrable β hβ H (A a) hH γ hγm hγ).2.2 1).trans ?_
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).trans (integral_zero _ _)
    refine (k2_integrand_apply _ _ _).trans ?_
    simp only [mul_one, one_mul]
    module
  have hgen : ckgGenDual β γ H A 1 = Complex.I • (ckgCoherent β γ H A * 1 -
      1 * ckgCoherent β γ H A) + ckgDissipatorDual β γ H A 1 := rfl
  rw [hgen, hdiss, mul_one, one_mul, sub_self, smul_zero, add_zero]

/-- The trace of `ℒ_β(X)` is zero. -/
theorem ec_tr_ckgGen {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) {γ : ℝ → ℝ}
    (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (A : ι → E →L[ℂ] E) (X : E →L[ℂ] E) : tr (ckgGen β γ H A X) = 0 := by
  have h := ca_isTraceDual_ckgGen β γ H A X 1
  rw [ec_ckgGenDual_one hβ hγm hγ hH A, zero_mul, one_mul] at h
  rw [h]
  simp [tr]

end PassiveMemory
