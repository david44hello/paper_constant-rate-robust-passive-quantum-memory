-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Windows
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! # Spectral windows with a reference space -/

public section
namespace PassiveMemory

open scoped TensorProduct
open ContinuousLinearMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The reverse norm bound follows by testing on a pure tensor with one nonzero vector. -/
theorem norm_rTensor_eq (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [Nontrivial R] (A : E →L[ℂ] E) : ‖A.rTensor R‖ = ‖A‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : R)
  refine le_antisymm (norm_rTensor_le _ _) (A.opNorm_le_bound (norm_nonneg (A.rTensor R)) fun x => ?_)
  have h := (A.rTensor R).le_opNorm (x ⊗ₜ[ℂ] y)
  rw [rTensor_tmul, TensorProduct.norm_tmul, TensorProduct.norm_tmul, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hy)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem reference_overlap_le (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    (P Q : E →L[ℂ] E) :
    ‖(1 - P.rTensor R) * Q.rTensor R‖ ≤ ‖(1 - P) * Q‖ := by
  have h := norm_rTensor_le R ((1 - P) * Q)
  rw [rTensor_mul, rTensor_sub, rTensor_one] at h
  exact h

theorem lemma_3_2_reference_proof (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (a b : ℝ) (hab : lam ≤ b - a) :
    ‖(1 - (specProj H₀ (b * n)).rTensor R) * (specProj (H₀ + V) (a * n)).rTensor R‖ ≤
      Real.exp (-(eta lam B) * n) ∧
    ‖(1 - (specProj (H₀ + V) (b * n)).rTensor R) * (specProj H₀ (a * n)).rTensor R‖ ≤
      Real.exp (-(eta lam B) * n) := by
  obtain ⟨h₁, h₂⟩ := lemma_3_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband a b hab
  exact ⟨(reference_overlap_le R _ _).trans h₁, (reference_overlap_le R _ _).trans h₂⟩

section Amplification

variable (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [CompleteSpace (E ⊗[ℂ] R)]

omit [FiniteDimensional ℂ E] in
/-- Tensoring operators with the identity is a unital star algebra homomorphism. -/
@[expose] noncomputable def referenceLift :
    (E →L[ℂ] E) →⋆ₐ[ℂ] ((E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) where
  toFun := fun A => A.rTensor R
  map_zero' := rTensor_zero _
  map_one' := rTensor_one _
  map_mul' := rTensor_mul _
  map_add' := rTensor_add _
  commutes' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, rTensor_smul, rTensor_one]
  map_star' := by
    intro A
    exact (adjoint_rTensor R A).symm

theorem specProj_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (F →L[ℂ] F)) {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (t : ℝ) :
    φ (specProj A t) = specProj (φ A) t := by
  have hc : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  exact StarAlgHom.map_cfc (S := ℂ) (R := ℝ) (A := E →L[ℂ] E) (B := F →L[ℂ] F) φ
    (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) A (continuousOn_spectrum A _) hc hA (hA.map φ)

theorem specProj_rTensor {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (t : ℝ) :
    (specProj A t).rTensor R = specProj (A.rTensor R) t :=
  specProj_map (referenceLift (E := E) R) hA t

theorem HasBandwidth.rTensor {A V : E →L[ℂ] E} {B : ℝ} (h : HasBandwidth A V B)
    (hA : IsSelfAdjoint A) : HasBandwidth (A.rTensor R) (V.rTensor R) B := by
  intro t
  rw [← specProj_rTensor R hA, ← specProj_rTensor R hA]
  have heq := congrArg (fun X : E →L[ℂ] E => X.rTensor R) (h t)
  rw [rTensor_mul, rTensor_mul, rTensor_sub, rTensor_one, rTensor_zero] at heq
  exact heq

end Amplification
end PassiveMemory
