-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Operators
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Superoperators, the trace norm and the diamond norm

A superoperator is a linear map from the operators on a finite-dimensional Hilbert space `E` to the
operators on a finite-dimensional Hilbert space `F`. This file defines

* the trace norm `‖X‖₁` of an operator, as the dual of the operator norm:
  `‖X‖₁ = sup { |Tr(A X)| : ‖A‖ ≤ 1 }`;
* the ampliation `Φ ⊗ id_R` of a superoperator `Φ` by a finite-dimensional reference space `R`;
* trace-preserving and completely positive superoperators, and channels (both properties);
* the bound `‖Φ‖_◇ ≤ δ` on the diamond norm: `‖(Φ ⊗ id_R)(X)‖₁ ≤ δ ‖X‖₁` for every
  finite-dimensional reference space `R` and every operator `X` on `E ⊗ R`.
-/

@[expose] public section

namespace PassiveMemory

open scoped TensorProduct

/-- The tensor product of two finite-dimensional Hilbert spaces is complete. -/
instance instCompleteSpaceTensor (E R : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] :
    CompleteSpace (E ⊗[ℂ] R) :=
  FiniteDimensional.complete ℂ _

/-- A superoperator: a linear map from the operators on `E` to the operators on `F`. -/
abbrev SuperOp (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] : Type _ :=
  (E →L[ℂ] E) →ₗ[ℂ] (F →L[ℂ] F)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

/-- The trace norm `‖X‖₁`, as the dual of the operator norm: the supremum of `|Tr(A X)|` over all
operators `A` with `‖A‖ ≤ 1`. (In finite dimensions this is `Tr √(X† X)`.) -/
noncomputable def traceNorm (X : E →L[ℂ] E) : ℝ :=
  sSup {x : ℝ | ∃ A : E →L[ℂ] E, ‖A‖ ≤ 1 ∧ ‖tr (A * X)‖ = x}

/-- The superoperator `X ↦ L X M†`, for operators `L, M : E → F`. A channel with Kraus operators
`K_a` is the sum of the superoperators `sandwich K_a K_a`. -/
noncomputable def sandwich (L M : E →L[ℂ] F) : SuperOp E F where
  toFun X := L ∘L X ∘L ContinuousLinearMap.adjoint M
  map_add' X Y := by
    simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  map_smul' c X := by
    simp [ContinuousLinearMap.smul_comp]

/-- The replacement superoperator `X ↦ Tr(X) σ`. -/
noncomputable def replaceChan (σ : E →L[ℂ] E) : SuperOp E E :=
  (LinearMap.toSpanSingleton ℂ (E →L[ℂ] E) σ) ∘ₗ (LinearMap.trace ℂ E) ∘ₗ
    (ContinuousLinearMap.coeLM ℂ)

/-- The embedding `E → E ⊗ R`, `e ↦ e ⊗ r`, for a vector `r` of the reference space. -/
noncomputable def tmulRight (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R : Type*}
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] (r : R) : E →L[ℂ] E ⊗[ℂ] R :=
  (TensorProduct.mkL ℂ E R).flip r

/-- The ampliation `Φ ⊗ id_R` of a superoperator `Φ`, in blocks with respect to an orthonormal basis
`|a⟩` of the reference space `R`:
`(Φ ⊗ id_R)(X) = Σ_{a,b} (I ⊗ |a⟩) Φ((I ⊗ ⟨a|) X (I ⊗ |b⟩)) (I ⊗ ⟨b|)`.
It is the linear map with `(Φ ⊗ id_R)(A ⊗ B) = Φ(A) ⊗ B`. -/
noncomputable def ampl (Φ : SuperOp E F) (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) : (F ⊗[ℂ] R) →L[ℂ] (F ⊗[ℂ] R) :=
  ∑ a, ∑ b, tmulRight F (stdOrthonormalBasis ℂ R a) ∘L
    Φ (ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R a)) ∘L X ∘L
      tmulRight E (stdOrthonormalBasis ℂ R b)) ∘L
    ContinuousLinearMap.adjoint (tmulRight F (stdOrthonormalBasis ℂ R b))

/-- `Φ` preserves the trace. -/
def IsTP (Φ : SuperOp E F) : Prop :=
  ∀ X : E →L[ℂ] E, tr (Φ X) = tr X

/-- `Φ` is completely positive: every ampliation `Φ ⊗ id_R` maps positive operators to positive
operators. -/
def IsCP (Φ : SuperOp E F) : Prop :=
  ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)), X.IsPositive → (ampl Φ R X).IsPositive

/-- A channel: a completely positive, trace-preserving superoperator (CPTP map). -/
def IsChannel (Φ : SuperOp E F) : Prop :=
  IsCP Φ ∧ IsTP Φ

/-- `Ψ` is the dual of `Φ` for the trace pairing (the Heisenberg picture of `Φ`):
`Tr(B Φ(A)) = Tr(Ψ(B) A)` for all `A`, `B`. -/
def IsTraceDual (Φ : SuperOp E F) (Ψ : SuperOp F E) : Prop :=
  ∀ (A : E →L[ℂ] E) (B : F →L[ℂ] F), tr (B * Φ A) = tr (Ψ B * A)

/-- The diamond norm of `Φ` is at most `δ`: for every finite-dimensional reference space `R` and
every operator `X` on `E ⊗ R`, `‖(Φ ⊗ id_R)(X)‖₁ ≤ δ ‖X‖₁`. -/
def DiamondLe (Φ : SuperOp E F) (δ : ℝ) : Prop :=
  ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)), traceNorm (ampl Φ R X) ≤ δ * traceNorm X

end PassiveMemory
