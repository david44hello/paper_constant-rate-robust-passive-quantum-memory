-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A commutator bound passes through a time integral

For a star algebra homomorphism `φ` out of the operators on a finite-dimensional space, operators
`D`, `Q`, and the map `Ψ(X) = (D φ(X) - φ(X) D) Q`, a pointwise bound `‖Ψ(F t)‖ ≤ g t` on `(0, ∞)`
with `g` integrable gives `‖Ψ(∫_0^∞ F)‖ ≤ ∫_0^∞ g`. The map `Ψ` is linear on a finite-dimensional
space, hence continuous, so it commutes with the Bochner integral when `F` is integrable; when `F`
is not integrable its integral is `0` and the right side is nonnegative.
-/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The commutator map `X ↦ (D φ(X) - φ(X) D) Q` as a linear map. -/
noncomputable def j7_commLM (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G) :
    (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G) where
  toFun X := (D * φ X - φ X * D) * Q
  map_add' X Y := by
    simp only [map_add, mul_add, add_mul]
    noncomm_ring
  map_smul' c X := by
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, RingHom.id_apply]

/-- The commutator map as a continuous linear map (its domain is finite-dimensional). -/
noncomputable def j7_commCLM (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G) :
    (E →L[ℂ] E) →L[ℂ] (G →L[ℂ] G) :=
  LinearMap.toContinuousLinearMap (j7_commLM φ D Q)

theorem j7_commCLM_apply (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G)
    (X : E →L[ℂ] E) : j7_commCLM φ D Q X = (D * φ X - φ X * D) * Q := by
  simp [j7_commCLM, j7_commLM]

omit [FiniteDimensional ℂ E] in
/-- The right side is nonnegative: it dominates norms on `(0, ∞)`. -/
theorem j7_integral_nonneg (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G)
    (F : ℝ → E →L[ℂ] E) (g : ℝ → ℝ)
    (hFg : ∀ t ∈ Set.Ioi (0 : ℝ), ‖(D * φ (F t) - φ (F t) * D) * Q‖ ≤ g t) :
    0 ≤ ∫ t in Set.Ioi (0 : ℝ), g t :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => (norm_nonneg _).trans (hFg t ht)

/-- The integrable case: the continuous linear map passes through the integral. -/
theorem j7_integrable_case (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G)
    (F : ℝ → E →L[ℂ] E) (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioi 0))
    (hFg : ∀ t ∈ Set.Ioi (0 : ℝ), ‖(D * φ (F t) - φ (F t) * D) * Q‖ ≤ g t)
    (hF : IntegrableOn F (Set.Ioi 0)) :
    ‖j7_commCLM φ D Q (∫ t in Set.Ioi (0 : ℝ), F t)‖ ≤ ∫ t in Set.Ioi (0 : ℝ), g t := by
  rw [← (j7_commCLM φ D Q).integral_comp_comm hF]
  refine norm_integral_le_of_norm_le hg ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  rw [j7_commCLM_apply]
  exact hFg t ht

/-- A commutator bound passes through the integral over `(0, ∞)`: if
`‖(D φ(F t) - φ(F t) D) Q‖ ≤ g t` for `t > 0` with `g` integrable on `(0, ∞)`, then the same bound
holds for `∫_0^∞ F` with `∫_0^∞ g` on the right. -/
theorem d56_comm_integral_pf (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G)
    (F : ℝ → E →L[ℂ] E) (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioi 0))
    (hFg : ∀ t ∈ Set.Ioi (0 : ℝ), ‖(D * φ (F t) - φ (F t) * D) * Q‖ ≤ g t) :
    ‖(D * φ (∫ t in Set.Ioi (0 : ℝ), F t) - φ (∫ t in Set.Ioi (0 : ℝ), F t) * D) * Q‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), g t := by
  by_cases hF : IntegrableOn F (Set.Ioi 0)
  · rw [← j7_commCLM_apply φ D Q]
    exact j7_integrable_case φ D Q F g hg hFg hF
  · simp only [integral_undef hF, map_zero, mul_zero, zero_mul, sub_self, norm_zero]
    exact j7_integral_nonneg φ D Q F g hFg

end PassiveMemory
