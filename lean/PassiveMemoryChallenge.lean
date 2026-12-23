-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Constant-rate passive quantum memories: the compared statements

The definitions come first, with the same imports, text and order as in `PassiveMemory/Defs.lean`. The main theorems follow
with open proofs. The library `PassiveMemory` proves them under the same names.
-/

@[expose] public section

namespace PassiveMemory

/-! ## Operators on a finite-dimensional Hilbert space -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- The spectral projection `1{A ≤ t}` of a self-adjoint operator `A`. The paper writes
`P_a = 1{H₀ ≤ a n}` and `Q_a = 1{H ≤ a n}`; these are `specProj H₀ (a * n)` and `specProj H (a * n)`. -/
noncomputable def specProj (A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  cfc (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) A

/-- The trace of an operator. -/
noncomputable def tr (A : E →L[ℂ] E) : ℂ :=
  LinearMap.trace ℂ E (A : E →ₗ[ℂ] E)

/-- The Gibbs weight `exp(-β H)` of a self-adjoint operator `H`. -/
noncomputable def gibbsWeight (β : ℝ) (H : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (fun x : ℝ => Real.exp (-β * x)) H

/-- The Gibbs state `σ_β = exp(-β H) / Tr exp(-β H)`. -/
noncomputable def gibbsState (β : ℝ) (H : E →L[ℂ] E) : E →L[ℂ] E :=
  (tr (gibbsWeight β H))⁻¹ • gibbsWeight β H

/-- A density operator: positive with trace one. -/
def IsDensity (ρ : E →L[ℂ] E) : Prop :=
  ρ.IsPositive ∧ tr ρ = 1

/-- The window exponent `η = λ log 2 / (2B)`. -/
noncomputable def eta (lam B : ℝ) : ℝ :=
  lam * Real.log 2 / (2 * B)

/-- The confinement exponent `κ₀ = min {η, log 2}`. -/
noncomputable def kappa0 (lam B : ℝ) : ℝ :=
  min (eta lam B) (Real.log 2)

end

/-! ## Superoperators, the trace norm and the diamond norm -/

section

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

/-- The linear map `E → E ⊗ R`, `e ↦ e ⊗ r`, for a vector `r` of the reference space. -/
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

end

/-! ## Heisenberg evolution -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- The Heisenberg evolution `S(t) = e^{itH} S e^{-itH}`. -/
noncomputable def heis (H S : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((t * Complex.I) • H) * S * NormedSpace.exp ((-(t * Complex.I)) • H)

end

/-! ## Local Lindblad generators -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- The generator `L(ρ) = -i γ [H, ρ] + Σ_μ T_μ ρ S_μ†` (Schrödinger picture). -/
noncomputable def lindbladLocal {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E)
    (T S : ι → E →L[ℂ] E) (ρ : E →L[ℂ] E) : E →L[ℂ] E :=
  (-(Complex.I * γ)) • (H * ρ - ρ * H) + ∑ μ, T μ * ρ * star (S μ)

end

/-! ## The Heisenberg-filtered class of Proposition 5.2 -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- `X = c · S₁(u₁) S₂(u₂)` with `|c| ≤ 1`, `S₁, S₂ ∈ 𝒮` and `|u₁|, |u₂| ≤ θ`, where
`S(u) = e^{iuH} S e^{-iuH}`. (When the identity belongs to `𝒮`, this covers one evolved operator and
the identity, the paper's "product of at most two".) -/
def IsEvolvedProduct (H : E →L[ℂ] E) (𝒮 : Set (E →L[ℂ] E)) (θ : ℝ) (X : E →L[ℂ] E) : Prop :=
  ∃ (c : ℂ) (S₁ S₂ : E →L[ℂ] E) (u₁ u₂ : ℝ), ‖c‖ ≤ 1 ∧ S₁ ∈ 𝒮 ∧ S₂ ∈ 𝒮 ∧ |u₁| ≤ θ ∧ |u₂| ≤ θ ∧
    X = c • (heis H S₁ u₁ * heis H S₂ u₂)

/-- The adjoint generator `Ld` lies in the Heisenberg-filtered class of Proposition 5.2 over the set
`𝒮` of operators, with first-moment mass at most `mass`:
`Ld(X) = i [K, X] + Σ_k ∫ W_k(τ)† X V_k(τ) μ_k(dτ)` with `K = Σ_l ∫ U_l(τ) ν_l(dτ)`, finite positive
measures `μ_k`, `ν_l`, `‖W_k(τ)‖ ≤ 1`, every `V_k(τ)` and `U_l(τ)` an evolved product with times at
most `θ(τ) ≥ 0`, and `Σ_k ∫ (1 + θ) dμ_k + Σ_l ∫ (1 + θ) dν_l ≤ mass`. -/
def InFilteredClass (H : E →L[ℂ] E) (𝒮 : Set (E →L[ℂ] E)) (Ld : SuperOp E E) (mass : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (κ κ' : Type) (_ : Fintype κ) (_ : Fintype κ')
    (μ : κ → MeasureTheory.Measure Ω) (ν : κ' → MeasureTheory.Measure Ω) (θ : Ω → ℝ)
    (W Vo : κ → Ω → E →L[ℂ] E) (U : κ' → Ω → E →L[ℂ] E),
    (∀ τ, 0 ≤ θ τ) ∧ (∀ k τ, ‖W k τ‖ ≤ 1) ∧
    (∀ k τ, IsEvolvedProduct H 𝒮 (θ τ) (Vo k τ)) ∧ (∀ l τ, IsEvolvedProduct H 𝒮 (θ τ) (U l τ)) ∧
    (∀ k, MeasureTheory.AEStronglyMeasurable (W k) (μ k)) ∧
    (∀ k, MeasureTheory.AEStronglyMeasurable (Vo k) (μ k)) ∧
    (∀ l, MeasureTheory.AEStronglyMeasurable (U l) (ν l)) ∧
    (∀ k, MeasureTheory.Integrable (fun τ => 1 + θ τ) (μ k)) ∧
    (∀ l, MeasureTheory.Integrable (fun τ => 1 + θ τ) (ν l)) ∧
    (∑ k, ∫ τ, (1 + θ τ) ∂(μ k)) + (∑ l, ∫ τ, (1 + θ τ) ∂(ν l)) ≤ mass ∧
    ∀ X : E →L[ℂ] E, Ld X =
      Complex.I • ((∑ l, ∫ τ, U l τ ∂(ν l)) * X - X * (∑ l, ∫ τ, U l τ ∂(ν l))) +
        ∑ k, ∫ τ, star (W k τ) * X * Vo k τ ∂(μ k)

end

/-! ## The Gibbs samplers of Chen, Kastoryano and Gilyén [CKG25] -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The Gaussian time filter `f(t) = e^{-t²/β²} / √(β √(π/2))` of [CKG25, Eq. (1.3)] with
`σ_E = 1/β`. -/
noncomputable def ckgFilter (β t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (Real.pi / 2))

/-- The filtered Fourier transform `F̂(ω) = (2π)^{-1/2} ∫ F(t) e^{-iωt} f(t) dt` of an
operator-valued function `F` (Lemma 5.3(a)). -/
noncomputable def filtTransform (β : ℝ) (F : ℝ → E →L[ℂ] E) (ω : ℝ) : E →L[ℂ] E :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
    ∫ t : ℝ, (Complex.exp (-((ω : ℂ) * t * Complex.I)) * (ckgFilter β t : ℂ)) • F t

/-- The operator Fourier transform `Â(ω) = (2π)^{-1/2} ∫ e^{itH} A e^{-itH} e^{-iωt} f(t) dt` of
[CKG25, Eq. (1.3)]. -/
noncomputable def oft (β : ℝ) (H A : E →L[ℂ] E) (ω : ℝ) : E →L[ℂ] E :=
  filtTransform β (heis H A) ω

/-- The Gaussian transition weight `γ_G(ω) = exp(-(βω + 1)²/2)` of [CKG25, Eq. (1.5)]. -/
noncomputable def gammaG (β ω : ℝ) : ℝ :=
  Real.exp (-((β * ω + 1) ^ 2) / 2)

/-- The shifted-Metropolis transition weight `γ_M(ω) = exp(-β max(ω + 1/(2β), 0))` of
[CKG25, Eq. (1.8)]. -/
noncomputable def gammaM (β ω : ℝ) : ℝ :=
  Real.exp (-(β * max (ω + 1 / (2 * β)) 0))

/-- A family of jump operators as in Section 5.3: invariant under taking adjoints with
multiplicities (a bijection `σ` of the index set with `A^{σ a} = (A^a)†`), and with
`Σ_a ‖A^a‖² ≤ 1`. -/
def IsJumpFamily {ι : Type*} [Fintype ι] (A : ι → E →L[ℂ] E) : Prop :=
  (∃ σ : ι ≃ ι, ∀ a, A (σ a) = star (A a)) ∧ ∑ a, ‖A a‖ ^ 2 ≤ 1

/-- The operator `K = Σ_a ∫ γ(ω) Â^a(ω)† Â^a(ω) dω` inside the anticommutator of [CKG25, Eq. (1.1)]
(the operator `R` of [CKG25, Lemma II.1]). -/
noncomputable def ckgK {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ a, ∫ ω : ℝ, (γ ω : ℂ) • (star (oft β H (A a) ω) * oft β H (A a) ω)

/-- The eigenprojection `1{H = x}` of a self-adjoint operator `H` (zero unless `x` is an
eigenvalue). -/
noncomputable def eigProj (H : E →L[ℂ] E) (x : ℝ) : E →L[ℂ] E :=
  cfc (fun y : ℝ => if y = x then (1 : ℝ) else 0) H

/-- The coherent term `B_γ` prescribed in the energy eigenbasis by [CKG25, Lemma II.1]:
"B = (i/2) Σ_ν tanh(βν/4) R_ν", with `R = K` and `R_ν = Σ_{E_k - E_j = ν} P_{E_k} R P_{E_j}`, i.e.
`B_γ = (i/2) Σ_{x, y} tanh(β (x - y)/4) 1{H = x} K 1{H = y}` (a finite sum over the spectrum). -/
noncomputable def ckgCoherent {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : E →L[ℂ] E :=
  (Complex.I / 2) • ∑ᶠ (x : ℝ) (y : ℝ),
    (Real.tanh (β * (x - y) / 4) : ℂ) • (eigProj H x * ckgK β γ H A * eigProj H y)

/-- The Lindblad term `ρ ↦ J ρ J† - ½ {J† J, ρ}` of one jump operator `J`. -/
noncomputable def lindbladTerm (J : E →L[ℂ] E) : SuperOp E E :=
  sandwich J J - (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (star J * J) + LinearMap.mulRight ℂ (star J * J))

/-- The Heisenberg-picture Lindblad term `X ↦ J† X J - ½ {J† J, X}` of one jump operator `J`. -/
noncomputable def lindbladTermDual (J : E →L[ℂ] E) : SuperOp E E :=
  sandwich (star J) (star J) -
    (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (star J * J) + LinearMap.mulRight ℂ (star J * J))

/-- The dissipative part of the CKG generator [CKG25, Eq. (1.1)]:
`Φ_γ(ρ) = Σ_a ∫ γ(ω) (Â^a(ω) ρ Â^a(ω)† - ½ {Â^a(ω)† Â^a(ω), ρ}) dω`, an integral of superoperators. -/
noncomputable def ckgDissipator {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : SuperOp E E :=
  ∑ a, ((∫ ω : ℝ, (γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTerm (oft β H (A a) ω)) :
    (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : SuperOp E E)

/-- The adjoint dissipator of Proposition 5.5:
`Φ_γ†(X) = Σ_a ∫ γ(ω) (Â^a(ω)† X Â^a(ω) - ½ {Â^a(ω)† Â^a(ω), X}) dω`. -/
noncomputable def ckgDissipatorDual {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : SuperOp E E :=
  ∑ a, ((∫ ω : ℝ, (γ ω : ℂ) • LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H (A a) ω)) :
    (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) : SuperOp E E)

/-- The CKG generator `ℒ_β(ρ) = -i [B_γ, ρ] + Φ_γ(ρ)` of [CKG25, Eq. (1.1)] (Schrödinger picture),
with the coherent term of [CKG25, Lemma II.1]. -/
noncomputable def ckgGen {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : SuperOp E E :=
  (-Complex.I) • (LinearMap.mulLeft ℂ (ckgCoherent β γ H A) -
      LinearMap.mulRight ℂ (ckgCoherent β γ H A)) + ckgDissipator β γ H A

/-- The adjoint CKG generator `ℒ_β†(X) = i [B_γ, X] + Φ_γ†(X)` (Heisenberg picture). -/
noncomputable def ckgGenDual {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E) : SuperOp E E :=
  Complex.I • (LinearMap.mulLeft ℂ (ckgCoherent β γ H A) -
      LinearMap.mulRight ℂ (ckgCoherent β γ H A)) + ckgDissipatorDual β γ H A

end

/-! ## Mixing times and the KMS spectral gap -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The trace-norm mixing time `t_mix^Tr(ε) = inf { t ≥ 0 : sup_ρ ½ ‖Φ_t(ρ) - σ‖₁ ≤ ε }`, with value
`∞` when no such `t` exists. -/
noncomputable def tmixTr (Φ : ℝ → SuperOp E E) (σ : E →L[ℂ] E) (ε : ℝ) : ENNReal :=
  sInf {τ : ENNReal | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = τ ∧
    ∀ ρ : E →L[ℂ] E, IsDensity ρ → traceNorm (Φ t ρ - σ) / 2 ≤ ε}

/-- The diamond-norm mixing time `t_mix^◇(ε) = inf { t ≥ 0 : ½ ‖Φ_t - R_σ‖_◇ ≤ ε }`, where
`R_σ(ρ) = Tr(ρ) σ` is the replacement channel, with value `∞` when no such `t` exists. -/
noncomputable def tmixDiamond (Φ : ℝ → SuperOp E E) (σ : E →L[ℂ] E) (ε : ℝ) : ENNReal :=
  sInf {τ : ENNReal | ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t = τ ∧
    DiamondLe (Φ t - replaceChan σ) (2 * ε)}

/-- The square root `σ^{1/2}` of a positive operator. -/
noncomputable def sqrtOp (σ : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (fun x : ℝ => Real.sqrt x) σ

/-- The KMS inner product `⟨A, B⟩_σ = Tr(σ^{1/2} A† σ^{1/2} B)`. -/
noncomputable def kmsInner (σ A B : E →L[ℂ] E) : ℂ :=
  tr (sqrtOp σ * star A * sqrtOp σ * B)

/-- KMS detailed balance of a generator `L` with adjoint `Ld` with respect to `σ`: `Ld` is the trace
dual of `L`, is self-adjoint for the KMS inner product, and `L(Γ(A)) = Γ(Ld(A))` with
`Γ(A) = σ^{1/2} A σ^{1/2}`. -/
def IsKMSDetailedBalance (σ : E →L[ℂ] E) (L Ld : SuperOp E E) : Prop :=
  IsTraceDual L Ld ∧ (∀ A B : E →L[ℂ] E, kmsInner σ A (Ld B) = kmsInner σ (Ld A) B) ∧
    ∀ A : E →L[ℂ] E, L (sqrtOp σ * A * sqrtOp σ) = sqrtOp σ * Ld A * sqrtOp σ

/-- The KMS spectral gap, the Rayleigh infimum
`inf { ⟨A, -L†(A)⟩_σ / ⟨A, A⟩_σ : A ≠ 0, Tr(σ A) = 0 }`. For a generator with KMS detailed balance whose
evolution consists of channels the quotients are not negative, so the infimum is a real one. -/
noncomputable def kmsGap (σ : E →L[ℂ] E) (Ld : SuperOp E E) : ℝ :=
  sInf {x : ℝ | ∃ A : E →L[ℂ] E, A ≠ 0 ∧ tr (σ * A) = 0 ∧
    (kmsInner σ A (-(Ld A))).re / (kmsInner σ A A).re = x}

end

/-! ## Binary CSS codes -/

section

open Matrix

/-- The Hamming weight of a binary vector. -/
def hw {m : ℕ} (x : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- The weight of the Pauli string `X(x) Z(z)`: the number of qubits on which it acts nontrivially. -/
def pauliWt {n : ℕ} (x z : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0).card

/-- A binary CSS code: parity-check matrices `H_X`, `H_Z` with `H_X H_Zᵀ = 0`. -/
structure CSSCode (n mX mZ : ℕ) where
  /-- The `X`-type checks (rows). -/
  HX : Matrix (Fin mX) (Fin n) (ZMod 2)
  /-- The `Z`-type checks (rows). -/
  HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)
  /-- `X`-checks and `Z`-checks commute. -/
  orth : HX * HZᵀ = 0

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The number of logical qubits `k = n - rank H_X - rank H_Z`. -/
noncomputable def k (C : CSSCode n mX mZ) : ℕ :=
  n - C.HX.rank - C.HZ.rank

/-- Distance at least `d`: every Pauli string `X(x) Z(z)` commuting with all checks
(`H_Z x = 0`, `H_X z = 0`) that is not in the stabilizer group (`x` in the row space of `H_X` and
`z` in the row space of `H_Z`) has weight at least `d`. -/
def DistAtLeast (C : CSSCode n mX mZ) (d : ℝ) : Prop :=
  ∀ x z : Fin n → ZMod 2, C.HZ *ᵥ x = 0 → C.HX *ᵥ z = 0 →
    ¬ (x ∈ Submodule.span (ZMod 2) (Set.range C.HX) ∧
        z ∈ Submodule.span (ZMod 2) (Set.range C.HZ)) →
    d ≤ (pauliWt x z : ℝ)

/-- Every check has Hamming weight at most `w` (first half of (Q1)). -/
def RowWtLe (C : CSSCode n mX mZ) (w : ℕ) : Prop :=
  (∀ a, hw (C.HX a) ≤ w) ∧ ∀ b, hw (C.HZ b) ≤ w

/-- Every qubit lies in at most `Δ` checks of `H_X` and `H_Z` combined (second half of (Q1)). -/
def IncidenceLe (C : CSSCode n mX mZ) (Δ : ℕ) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter fun a => C.HX a i ≠ 0).card +
    (Finset.univ.filter fun b => C.HZ b i ≠ 0).card ≤ Δ

/-- Neither check matrix has a zero row. -/
def NoZeroRows (C : CSSCode n mX mZ) : Prop :=
  (∀ a, C.HX a ≠ 0) ∧ ∀ b, C.HZ b ≠ 0

/-- (Q3), global linear soundness with constant `s`: every feasible syndrome `j = (H_Z x₀, H_X z₀)`
is produced by some Pauli string of weight at most `|j| / s`, where `|j| = |H_Z x₀| + |H_X z₀|`. -/
def Sound (C : CSSCode n mX mZ) (s : ℝ) : Prop :=
  ∀ x₀ z₀ : Fin n → ZMod 2, ∃ x z : Fin n → ZMod 2,
    C.HZ *ᵥ x = C.HZ *ᵥ x₀ ∧ C.HX *ᵥ z = C.HX *ᵥ z₀ ∧
    (pauliWt x z : ℝ) ≤ ((hw (C.HZ *ᵥ x₀) + hw (C.HX *ᵥ z₀) : ℕ) : ℝ) / s

end CSSCode

/-- The Hamming distance from `u` to the kernel of `M`. -/
noncomputable def distToKer {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) : ℕ :=
  sInf {r | ∃ y : Fin n → ZMod 2, M *ᵥ y = 0 ∧ hw (u - y) = r}

/-- The normalized soundness inequality `|M u| / m ≥ ρ · dist(u, ker M) / n` for all `u`. -/
def NormSound {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ : ℝ) : Prop :=
  ∀ u : Fin n → ZMod 2, ρ * (distToKer M u : ℝ) / n ≤ (hw (M *ᵥ u) : ℝ) / m

end

/-! ## Qubits, Pauli strings and the check Hamiltonian -/

section

open Matrix

/-- The space of `n` qubits. -/
abbrev Qubits (n : ℕ) : Type := EuclideanSpace ℂ (Fin n → ZMod 2)

/-- The sign `(-1)^{z·y}`. -/
def pauliSign {n : ℕ} (z y : Fin n → ZMod 2) : ℂ :=
  if z ⬝ᵥ y = 0 then 1 else -1

/-- The matrix of the Pauli string `X(x) Z(z)`: column `y` has the single entry `(-1)^{z·y}` in row
`y + x`. -/
def pauliMatrix {n : ℕ} (x z : Fin n → ZMod 2) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  fun y' y => if y' = y + x then pauliSign z y else 0

/-- The Pauli string `X(x) Z(z)` as an operator: `X(x) Z(z) |y⟩ = (-1)^{z·y} |y + x⟩`. -/
noncomputable def pauli {n : ℕ} (x z : Fin n → ZMod 2) : Qubits n →L[ℂ] Qubits n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n → ZMod 2) (pauliMatrix x z)

/-- The single-qubit Pauli `X_i`. -/
noncomputable def pauliX {n : ℕ} (i : Fin n) : Qubits n →L[ℂ] Qubits n :=
  pauli (Pi.single i 1) 0

/-- The single-qubit Pauli `Z_i`. -/
noncomputable def pauliZ {n : ℕ} (i : Fin n) : Qubits n →L[ℂ] Qubits n :=
  pauli 0 (Pi.single i 1)

/-- `T` is supported on the set `S` of qubits: it commutes with `X_i` and `Z_i` for every `i ∉ S`. -/
def SupportedOn {n : ℕ} (T : Qubits n →L[ℂ] Qubits n) (S : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ S → Commute T (pauliX i) ∧ Commute T (pauliZ i)

/-- The unnormalized violated-check Hamiltonian `H₀ = Σ_a (I - C_a)/2` of a CSS code, summed over
the `X`-checks `X(H_X a)` and the `Z`-checks `Z(H_Z b)`. -/
noncomputable def checkHam {n mX mZ : ℕ} (C : CSSCode n mX mZ) : Qubits n →L[ℂ] Qubits n :=
  (∑ a, (1 / 2 : ℂ) • (1 - pauli (C.HX a) 0)) + ∑ b, (1 / 2 : ℂ) • (1 - pauli 0 (C.HZ b))

end

/-! ## The minimum-weight syndrome decoder -/

section

open Matrix

/-- Syndromes `(j_Z, j_X)`. -/
abbrev Syndrome (mX mZ : ℕ) : Type := (Fin mZ → ZMod 2) × (Fin mX → ZMod 2)

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The syndrome `(H_Z x, H_X z)` of the Pauli string `X(x) Z(z)`. -/
def syndrome (C : CSSCode n mX mZ) (x z : Fin n → ZMod 2) : Syndrome mX mZ :=
  (C.HZ *ᵥ x, C.HX *ᵥ z)

/-- The feasible syndromes: those of some Pauli string. -/
noncomputable def feasible (C : CSSCode n mX mZ) : Finset (Syndrome mX mZ) :=
  Finset.univ.image fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) => C.syndrome p.1 p.2

/-- The code space projection `1{H₀ ≤ 0}`, onto the common `+1` eigenspace of all checks. -/
noncomputable def codeProj (C : CSSCode n mX mZ) : Qubits n →L[ℂ] Qubits n :=
  specProj (checkHam C) 0

/-- A fixed choice of minimum-weight representatives: for every feasible syndrome `j`, a Pauli
string `rep j` with syndrome `j` and minimum weight among all Pauli strings with syndrome `j`;
the zero syndrome has the identity. -/
structure MinWeightReps (C : CSSCode n mX mZ) where
  /-- The representative `(x, z)` of `X(x) Z(z)`. -/
  rep : Syndrome mX mZ → (Fin n → ZMod 2) × (Fin n → ZMod 2)
  rep_syndrome : ∀ j ∈ C.feasible, C.syndrome (rep j).1 (rep j).2 = j
  rep_min : ∀ j ∈ C.feasible, ∀ x z : Fin n → ZMod 2, C.syndrome x z = j →
    pauliWt (rep j).1 (rep j).2 ≤ pauliWt x z
  rep_zero : rep 0 = 0

end CSSCode

end

/-! ## The decoder as a channel -/

section

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The minimum-weight decoder as a channel on the physical operators, with values on the code space:
`𝒟(τ) = Σ_j Π E_j† τ E_j Π`. -/
noncomputable def decChan (C : CSSCode n mX mZ) (E : MinWeightReps C) : SuperOp (Qubits n) (Qubits n) :=
  ∑ j ∈ C.feasible, sandwich (C.codeProj * star (pauli (E.rep j).1 (E.rep j).2))
    (C.codeProj * star (pauli (E.rep j).1 (E.rep j).2))

end CSSCode

/-- The contractions supported on at most `r` qubits. -/
def localContractions (n r : ℕ) : Set (Qubits n →L[ℂ] Qubits n) :=
  {S | ‖S‖ ≤ 1 ∧ ∃ St : Finset (Fin n), SupportedOn S St ∧ St.card ≤ r}

end

/-! ## Stabilizer codes, the Pauli energy barrier and the reachability decoder -/

section

open Matrix

/-- A Pauli stabilizer code on `n` qubits with `m` check generators: check `a` is the operator
`C_a = ph_a · X(cx_a) Z(cz_a)`, which is Hermitian with `C_a² = 1`; the checks commute. -/
structure StabCode (n m : ℕ) where
  /-- The `X`-part of the checks. -/
  cx : Fin m → Fin n → ZMod 2
  /-- The `Z`-part of the checks. -/
  cz : Fin m → Fin n → ZMod 2
  /-- The phases of the checks. -/
  ph : Fin m → ℂ
  herm : ∀ a, IsSelfAdjoint (ph a • pauli (cx a) (cz a))
  sq : ∀ a, (ph a • pauli (cx a) (cz a)) * (ph a • pauli (cx a) (cz a)) = 1
  comm : ∀ a b, Commute (ph a • pauli (cx a) (cz a)) (ph b • pauli (cx b) (cz b))

namespace StabCode

variable {n m : ℕ}

/-- The check operator `C_a`. -/
noncomputable def check (S : StabCode n m) (a : Fin m) : Qubits n →L[ℂ] Qubits n :=
  S.ph a • pauli (S.cx a) (S.cz a)

/-- The violated-check Hamiltonian `H₀ = Σ_a (I - C_a)/2`. -/
noncomputable def ham (S : StabCode n m) : Qubits n →L[ℂ] Qubits n :=
  ∑ a, (1 / 2 : ℂ) • (1 - S.check a)

/-- The syndrome of the Pauli string `X(x) Z(z)`: coordinate `a` is `1` exactly when the string
anticommutes with the check `C_a`. -/
def syn (S : StabCode n m) (x z : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  fun a => S.cz a ⬝ᵥ x + S.cx a ⬝ᵥ z

/-- Every qubit lies in the support of at most `Δ` checks. -/
def IncidenceLe (S : StabCode n m) (Δ : ℕ) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter fun a => S.cx a i ≠ 0 ∨ S.cz a i ≠ 0).card ≤ Δ

/-- The Pauli string `X(x) Z(z)` lies in the stabilizer group up to a phase. -/
def InStab (S : StabCode n m) (x z : Fin n → ZMod 2) : Prop :=
  (x, z) ∈ Submodule.span (ZMod 2) (Set.range fun a => (S.cx a, S.cz a))

/-- `X(x) Z(z)` is reached from the identity by a single-qubit Pauli path all of whose energies are at
most `Estar`. -/
inductive Reach (S : StabCode n m) (Estar : ℕ) : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Prop
  | id : Reach S Estar 0 0
  | step {x z x' z' : Fin n → ZMod 2} : Reach S Estar x z → pauliWt (x' - x) (z' - z) ≤ 1 →
      hw (S.syn x' z') ≤ Estar → Reach S Estar x' z'

/-- The Pauli energy barrier is larger than `Estar`: every Pauli string with zero syndrome that is
reached from the identity by a single-qubit path of energies at most `Estar` lies in the stabilizer
group up to a phase. -/
def BarrierGt (S : StabCode n m) (Estar : ℕ) : Prop :=
  ∀ x z : Fin n → ZMod 2, S.Reach Estar x z → S.syn x z = 0 → S.InStab x z

/-- The Pauli energy barrier is at least `Eb`: `E_bar ≥ Eb`. -/
def BarrierAtLeast (S : StabCode n m) (Eb : ℝ) : Prop :=
  ∀ Estar : ℕ, (Estar : ℝ) < Eb → S.BarrierGt Estar

/-- The syndrome `j` is reachable below the level `Estar`. -/
def Reachable (S : StabCode n m) (Estar : ℕ) (j : Fin m → ZMod 2) : Prop :=
  ∃ x z : Fin n → ZMod 2, S.Reach Estar x z ∧ S.syn x z = j

/-- A fixed choice of reachable representatives: for every reachable syndrome `j` a Pauli string
`rep j` with syndrome `j` that is reached below the level `Estar`; the zero syndrome has the
identity. -/
structure ReachReps (S : StabCode n m) (Estar : ℕ) where
  /-- The representative `(x, z)` of `X(x) Z(z)`. -/
  rep : (Fin m → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2)
  rep_reach : ∀ j, S.Reachable Estar j → S.Reach Estar (rep j).1 (rep j).2
  rep_syn : ∀ j, S.Reachable Estar j → S.syn (rep j).1 (rep j).2 = j
  rep_zero : rep 0 = 0

/-- The sector projector `Π_j = Π_a (I + (-1)^{j_a} C_a)/2`. The code space is the sector of `0`. -/
noncomputable def sector (S : StabCode n m) (j : Fin m → ZMod 2) : Qubits n →L[ℂ] Qubits n :=
  (List.ofFn fun a => (1 / 2 : ℂ) • (1 + (if j a = 0 then (1 : ℂ) else -1) • S.check a)).prod

open Classical in
/-- The reachability decoder, with the logical space identified with the code space:
`𝒟_reach(ρ) = Σ_{j reachable} Π₀ E_j† Π_j ρ Π_j E_j Π₀ + Σ_{l not reachable} Tr(Π_l ρ) τ₀`.
The sums run over all sign patterns; a pattern that is no syndrome has the zero sector projector
whenever the code space is nonzero. -/
noncomputable def reachDec (S : StabCode n m) (Estar : ℕ) (Rp : S.ReachReps Estar)
    (τ₀ : Qubits n →L[ℂ] Qubits n) : SuperOp (Qubits n) (Qubits n) :=
  ∑ j : Fin m → ZMod 2, if S.Reachable Estar j then
      sandwich (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j)
        (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j)
    else replaceChan τ₀ ∘ₗ LinearMap.mulLeft ℂ (S.sector j)

end StabCode

end

/-! ## Perturbations, classes of dynamics, and what a memory does -/

section

open MeasureTheory Filter
open scoped InnerProductSpace InnerProduct

variable {n : ℕ}

/-- `V` is a perturbation of strength `ε`: `V = V†`, `‖V‖ ≤ ε n`, and `V` is a sum of terms on at most `r` qubits each. -/
def IsPerturbation (r : ℕ) (ε : ℝ) (V : Qubits n →L[ℂ] Qubits n) : Prop :=
  IsSelfAdjoint V ∧ ‖V‖ ≤ ε * n ∧ ∃ (κ : Type) (_ : Fintype κ) (v : κ → Qubits n →L[ℂ] Qubits n),
    (∀ j, ∃ A : Finset (Fin n), SupportedOn (v j) A ∧ A.card ≤ r) ∧ V = ∑ j, v j

/-- The channels `Φ_t` solve the master equation `∂_t Φ_t(X) = L_t(Φ_t(X))`, `Φ_0 = id`, in integrated form. -/
def Solves (Φ : ℝ → SuperOp (Qubits n) (Qubits n)) (L : ℝ → (Qubits n →L[ℂ] Qubits n) → Qubits n →L[ℂ] Qubits n) : Prop :=
  (∀ t, 0 ≤ t → IsChannel (Φ t)) ∧ ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
    IntervalIntegrable (fun u => L u (Φ u X)) volume 0 t ∧ Φ t X - X = ∫ u in (0 : ℝ)..t, L u (Φ u X)

/-- The dynamics of Theorem 1.1, in a form that contains the printed class: channels `Φ_t` that solve the integrated master
equation of `-i γ(u) [H, ρ] + Σ_μ T_μ(u) ρ S_μ(u)†`. Every `T_μ(u)` acts on at most `r` qubits, the `S_μ(u)` are arbitrary, and the sum
annihilates the trace. For almost every time the rates are at most `K`, and the Gibbs state of `H` at inverse temperature `β` is
annihilated. -/
def LocalDynamics (r : ℕ) (K β : ℝ) (H : Qubits n →L[ℂ] Qubits n) (Φ : ℝ → SuperOp (Qubits n) (Qubits n)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (γ : ℝ → ℝ) (T S : ℝ → ι → Qubits n →L[ℂ] Qubits n),
    (∀ u μ, ∃ A : Finset (Fin n), SupportedOn (T u μ) A ∧ A.card ≤ r) ∧ (∀ u, ∑ μ, star (S u μ) * T u μ = 0) ∧
    (∀ᵐ u ∂volume, 0 ≤ u → |γ u| ≤ K ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K ∧ lindbladLocal (γ u) H (T u) (S u) (gibbsState β H) = 0) ∧
    Solves Φ fun u => lindbladLocal (γ u) H (T u) (S u)

/-- The dynamics of Theorem 1.2(a): a generator in the Heisenberg-filtered class of Proposition 5.2 with first-moment mass at
most `K`, and an evolution that fixes the Gibbs state. -/
def FilteredDynamics (r : ℕ) (K β : ℝ) (H : Qubits n →L[ℂ] Qubits n) (Φ : ℝ → SuperOp (Qubits n) (Qubits n)) : Prop :=
  ∃ L Ld : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → Φ t (gibbsState β H) = gibbsState β H) ∧
    (∀ u, IsTraceDual (L u) (Ld u)) ∧
    (∀ᵐ u ∂volume, 0 ≤ u → Ld u 1 = 0 ∧ InFilteredClass H (localContractions n r) (Ld u) K) ∧ Solves Φ fun u => L u

/-- The jump operators and the weight of a sampler of [CKG25] as in Theorem 1.2(b): Gaussian or shifted-Metropolis weight,
jumps on at most `r` qubits each. -/
def IsSamplerData (r : ℕ) (β : ℝ) {ι : Type} [Fintype ι] (γ : ℝ → ℝ) (A : ι → Qubits n →L[ℂ] Qubits n) : Prop :=
  (γ = gammaG β ∨ γ = gammaM β) ∧ IsJumpFamily A ∧ ∀ a, ∃ S : Finset (Fin n), SupportedOn (A a) S ∧ S.card ≤ r

/-- The evolution `exp(t L)` of a superoperator `L`. -/
noncomputable def superExp (L : SuperOp (Qubits n) (Qubits n)) (t : ℝ) : SuperOp (Qubits n) (Qubits n) :=
  letI : NormedRing ((Qubits n →L[ℂ] Qubits n) →L[ℂ] (Qubits n →L[ℂ] Qubits n)) := ContinuousLinearMap.toNormedRing
  ((NormedSpace.exp ((t : ℂ) • LinearMap.toContinuousLinearMap L) :
    (Qubits n →L[ℂ] Qubits n) →L[ℂ] (Qubits n →L[ℂ] Qubits n)) : SuperOp (Qubits n) (Qubits n))

/-- The dynamics of Theorem 1.2(b): `Φ_t = exp(t κ ℒ_β)` for a sampler `ℒ_β` of [CKG25] built from `H`, with `0 < κ ≤ K`. -/
def SamplerDynamics (r : ℕ) (K β : ℝ) (H : Qubits n →L[ℂ] Qubits n) (Φ : ℝ → SuperOp (Qubits n) (Qubits n)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (γ : ℝ → ℝ) (A : ι → Qubits n →L[ℂ] Qubits n) (κ : ℝ), IsSamplerData r β γ A ∧ 0 < κ ∧ κ ≤ K ∧
    Φ = superExp ((κ : ℂ) • ckgGen β γ H A)

/-- The unitary evolution `ρ ↦ e^{-itH} ρ e^{itH}` of Theorem 1.2(c). -/
noncomputable def unitaryEvolution (H : Qubits n →L[ℂ] Qubits n) (t : ℝ) : SuperOp (Qubits n) (Qubits n) :=
  sandwich (NormedSpace.exp ((-(t * Complex.I)) • H)) (NormedSpace.exp ((-(t * Complex.I)) • H))

/-- A noise channel whose Kraus operators lie in the linear span of the Pauli strings of weight at most `w`. -/
def IsPauliNoise (w : ℝ) (N : SuperOp (Qubits n) (Qubits n)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (K : ι → Qubits n →L[ℂ] Qubits n), ∑ a, star (K a) * K a = 1 ∧ N = ∑ a, sandwich (K a) (K a) ∧
    ∀ a, K a ∈ Submodule.span ℂ {P : Qubits n →L[ℂ] Qubits n | ∃ x z, P = pauli x z ∧ (pauliWt x z : ℝ) ≤ w}

/-- The data of a quantum memory on `n` qubits: operators, a decoder, and the constants that the theorems use. The structure itself
imposes no law on them. The theorems are about the two memories `CSSCode.memory` and `StabCode.memory` below. -/
structure Memory (n : ℕ) where
  /-- The unperturbed Hamiltonian. -/
  H₀ : Qubits n →L[ℂ] Qubits n
  /-- The operator for the code space. Both memories below take the projection onto it. -/
  P : Qubits n →L[ℂ] Qubits n
  /-- The map for the decoder. The memories below take the minimum-weight and the reachability decoder. -/
  dec : SuperOp (Qubits n) (Qubits n)
  /-- The energy density `λ`: `ε₀ = λ / 4`, `β₀ = 2 log 2 / λ`. -/
  lam : ℝ
  /-- A bound for the weight of Pauli noise before storage. `Recovers` says that the decoder removes all noise up to it. -/
  noise : ℝ

namespace Memory

/-- The exponent `c = κ₀ / 8` with `B = max(1, r Δ)`. -/
noncomputable def rate (M : Memory n) (r Δ : ℕ) : ℝ := kappa0 M.lam (max 1 ((r : ℝ) * Δ)) / 8

/-- The channel `Φ` is stored with error `δ`, in diamond norm: for every encoding isometry `W` onto the code space, with or without
Pauli noise before the storage, and relative to the first decoding for every preparation with outputs in `ran P_{λ/2}`. -/
def Stores (M : Memory n) (Φ : SuperOp (Qubits n) (Qubits n)) (δ : ℝ) : Prop :=
  (∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [FiniteDimensional ℂ L] [CompleteSpace L]
    (W : L →L[ℂ] Qubits n), W† ∘L W = 1 → W ∘L W† = M.P →
      DiamondLe (sandwich (W†) (W†) ∘ₗ M.dec ∘ₗ Φ ∘ₗ sandwich W W - LinearMap.id) δ ∧ ∀ N, IsPauliNoise M.noise N →
        DiamondLe (sandwich (W†) (W†) ∘ₗ M.dec ∘ₗ Φ ∘ₗ N ∘ₗ sandwich W W - LinearMap.id) δ) ∧
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]
    (F : SuperOp K (Qubits n)), IsChannel F →
      (∀ τ, specProj M.H₀ (M.lam / 2 * n) * F τ * specProj M.H₀ (M.lam / 2 * n) = F τ) →
      DiamondLe (M.dec ∘ₗ Φ ∘ₗ F - M.dec ∘ₗ F) δ

/-- Pauli noise before storage: for every operator `τ` on the code space, `𝒩(τ)` lies in `ran P_{λ/2}`, and the decoder removes the
noise exactly, `𝒟(𝒩(τ)) = τ`. -/
def Recovers (M : Memory n) : Prop :=
  ∀ N, IsPauliNoise M.noise N → ∀ τ, M.P * τ * M.P = τ →
    specProj M.H₀ (M.lam / 2 * n) * N τ * specProj M.H₀ (M.lam / 2 * n) = N τ ∧ M.dec (N τ) = τ

/-- Storage with error `e^{-cn}` up to the time `e^{cn}`, for every perturbation of strength `ε₀ = λ / 4` with terms on at most `r`
qubits and every evolution in the class `D` for `H = H₀ + V`. -/
def Robust (M : Memory n) (r : ℕ) (c : ℝ) (D : (Qubits n →L[ℂ] Qubits n) → (ℝ → SuperOp (Qubits n) (Qubits n)) → Prop) : Prop :=
  ∀ V, IsPerturbation r (M.lam / 4) V → ∀ Φ, D (M.H₀ + V) Φ →
    ∀ t, 0 ≤ t → t ≤ Real.exp (c * n) → M.Stores (Φ t) (Real.exp (-c * n))

/-- Unitary storage as in Theorem 1.2(c), with `η = λ log 2 / (2B)`, `B = max(1, r Δ)`. -/
def RobustUnitary (M : Memory n) (r Δ : ℕ) : Prop :=
  ∀ ε, ε ≤ M.lam / 4 → ∀ V, IsPerturbation r ε V → ∀ t : ℝ, |t| ≤ Real.exp (eta M.lam (max 1 ((r : ℝ) * Δ)) * n / 2) →
    M.Stores (unitaryEvolution (M.H₀ + V) t) ((4 + 2 * ε * n) * Real.exp (-(eta M.lam (max 1 ((r : ℝ) * Δ)) * n / 2)))

/-- Slow mixing at accuracy `ε` for every evolution in the class `D`: two orthogonal codewords stay at trace distance at least
`1 - e^{-cn}` up to the time `e^{cn}`, and `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{cn}`. -/
def MixesSlowly (M : Memory n) (r : ℕ) (c β ε : ℝ)
    (D : (Qubits n →L[ℂ] Qubits n) → (ℝ → SuperOp (Qubits n) (Qubits n)) → Prop) : Prop :=
  ∀ V, IsPerturbation r (M.lam / 4) V → ∀ Φ, D (M.H₀ + V) Φ →
    (∀ x y : Qubits n, M.P x = x → M.P y = y → ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 → ∀ t, 0 ≤ t → t ≤ Real.exp (c * n) →
      1 - Real.exp (-c * n) ≤ traceNorm (Φ t ((innerSL ℂ x).smulRight x) - Φ t ((innerSL ℂ y).smulRight y)) / 2) ∧
    ENNReal.ofReal (Real.exp (c * n)) ≤ tmixTr Φ (gibbsState β (M.H₀ + V)) ε ∧
    tmixTr Φ (gibbsState β (M.H₀ + V)) ε ≤ tmixDiamond Φ (gibbsState β (M.H₀ + V)) ε

/-- `gap_KMS(L) ≤ g` for every time-independent generator `L` with KMS detailed balance whose evolution lies in the class `D`. -/
def GapLe (M : Memory n) (r : ℕ) (β g : ℝ)
    (D : (Qubits n →L[ℂ] Qubits n) → (ℝ → SuperOp (Qubits n) (Qubits n)) → Prop) : Prop :=
  ∀ V, IsPerturbation r (M.lam / 4) V → ∀ (L Ld : SuperOp (Qubits n) (Qubits n)) (Φ : ℝ → SuperOp (Qubits n) (Qubits n)),
    IsKMSDetailedBalance (gibbsState β (M.H₀ + V)) L Ld → Solves Φ (fun _ => L) → D (M.H₀ + V) Φ →
    kmsGap (gibbsState β (M.H₀ + V)) Ld ≤ g

/-- `gap_KMS(κ ℒ_β) ≤ g` for both samplers of [CKG25] built from `H = H₀ + V`, with jumps on at most `rA` qubits and `0 < κ ≤ K`. -/
def SamplerGapLe (M : Memory n) (r rA : ℕ) (K β g : ℝ) : Prop :=
  ∀ V, IsPerturbation r (M.lam / 4) V → ∀ (ι : Type) [Fintype ι] (γ : ℝ → ℝ) (A : ι → Qubits n →L[ℂ] Qubits n) (κ : ℝ),
    IsSamplerData rA β γ A → 0 < κ → κ ≤ K →
    kmsGap (gibbsState β (M.H₀ + V)) ((κ : ℂ) • ckgGenDual β γ (M.H₀ + V) A) ≤ g

end Memory

/-- The second half of (Q1), (Q3) and linear distance: qubit incidence at most `Δ`, soundness `s`, distance at least `d₀ n`. The bound
for the row weights in (Q1) is not asked for. -/
def CSSCode.IsGood {mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (s d₀ : ℝ) : Prop :=
  C.IncidenceLe Δ ∧ C.Sound s ∧ C.DistAtLeast (d₀ * n)

/-- A CSS code with its minimum-weight decoder, `λ = s d₀ / 80`. -/
noncomputable def CSSCode.memory {mX mZ : ℕ} (C : CSSCode n mX mZ) (R : C.MinWeightReps) (Δ : ℕ) (s d₀ : ℝ) : Memory n where
  H₀ := checkHam C
  P := C.codeProj
  dec := C.decChan R
  lam := s * d₀ / 80
  noise := n * min (s * d₀ / 80 / (2 * Δ)) (d₀ / 3)

/-- A stabilizer code with its reachability decoder at the level `⌊3bn/4⌋`, `λ = b / 32`. -/
noncomputable def StabCode.memory {m : ℕ} (S : StabCode n m) (Δ : ℕ) (b : ℝ) (R : S.ReachReps ⌊3 * b * n / 4⌋₊)
    (τ₀ : Qubits n →L[ℂ] Qubits n) : Memory n where
  H₀ := S.ham
  P := S.sector 0
  dec := S.reachDec ⌊3 * b * n / 4⌋₊ R τ₀
  lam := b / 32
  noise := b / 32 * n / (2 * Δ)

/-- A family of codes with the properties of [CHLT26, Theorem 1.2]: all lengths are positive, `n_i → ∞`, rate, linear distance, bounded
row and column weights, linearly many checks of both types, and the normalized soundness inequality for both check matrices. -/
structure IsLTCFamily (N mX mZ : ℕ → ℕ) (C : ∀ i, CSSCode (N i) (mX i) (mZ i)) (w : ℕ) (α δ ρ cm : ℝ) : Prop where
  pos : 1 ≤ w ∧ 0 < α ∧ 0 < δ ∧ 0 < ρ ∧ 0 < cm
  length_pos : ∀ i, 0 < N i
  top : Tendsto N atTop atTop
  k_ge : ∀ i, α * N i ≤ (C i).k
  dist : ∀ i, (C i).DistAtLeast (δ * N i)
  rows : ∀ i, (C i).RowWtLe w
  cols : ∀ i q, (Finset.univ.filter fun a => (C i).HX a q ≠ 0).card ≤ w ∧ (Finset.univ.filter fun b => (C i).HZ b q ≠ 0).card ≤ w
  checks : ∀ i, cm * N i ≤ mX i ∧ cm * N i ≤ mZ i
  sound : ∀ i, NormSound (C i).HX ρ ∧ NormSound (C i).HZ ρ

/-- **Cited result** [CHLT26, Theorem 1.2]: such a family exists. That the family is explicit and computable in polynomial time, as
the source says, is not part of this statement. -/
def CHLT26 : Prop :=
  ∃ N mX mZ C w α δ ρ cm, IsLTCFamily N mX mZ C w α δ ρ cm

end

/-! ## The three conclusions of Theorem 1.3 for one family of codes -/

section

open MeasureTheory Filter
open scoped InnerProductSpace InnerProduct

variable (N mX mZ : ℕ → ℕ) (C : ∀ i, CSSCode (N i) (mX i) (mZ i)) (w : ℕ) (δ s : ℝ) (r rdyn rA : ℕ) (K₀ α₀ c₀ : ℝ)

/-- The conclusion of **Theorem 1.3(i)** for one family of codes: Theorems 1.1 and 1.2 with one common exponent `c`, `Δ = 2w`,
`r_* = max(r, r_dyn, r_A)`, for all large members of the family, with the exact recovery from Pauli noise before storage. -/
def StorageOfFamily : Prop :=
  (∀ᶠ i in atTop, ∀ R : (C i).MinWeightReps, ((C i).memory R (2 * w) s δ).Recovers ∧
    ((C i).memory R (2 * w) s δ).RobustUnitary r (2 * w) ∧ ∀ β, 2 * Real.log 2 / (s * δ / 80) ≤ β →
      let M := (C i).memory R (2 * w) s δ
      M.Robust r (M.rate (max r (max rdyn rA)) (2 * w)) (LocalDynamics rdyn (K₀ * (N i : ℝ) ^ α₀) β) ∧
      M.Robust r (M.rate (max r (max rdyn rA)) (2 * w)) (FilteredDynamics (max r rA) (K₀ * (N i : ℝ) ^ α₀) β)) ∧
  ∀ β, 2 * Real.log 2 / (s * δ / 80) ≤ β → ∀ᶠ i in atTop, ∀ R : (C i).MinWeightReps,
    let M := (C i).memory R (2 * w) s δ
    M.Robust r (M.rate (max r (max rdyn rA)) (2 * w)) (SamplerDynamics rA ((N i : ℝ) ^ c₀) β)

/-- The conclusion of **Theorem 1.3(ii)**: an exponential lower bound for both mixing times, for every fixed accuracy `ε < 1/2`. -/
def SlowMixingOfFamily : Prop :=
  ∀ β ε : ℝ, 2 * Real.log 2 / (s * δ / 80) ≤ β → 0 < ε → ε < 1 / 2 → ∀ᶠ i in atTop, ∀ R : (C i).MinWeightReps,
    let M := (C i).memory R (2 * w) s δ
    ∀ D ∈ [LocalDynamics rdyn (K₀ * (N i : ℝ) ^ α₀) β, FilteredDynamics (max r rA) (K₀ * (N i : ℝ) ^ α₀) β,
      SamplerDynamics rA ((N i : ℝ) ^ c₀) β], M.MixesSlowly r (M.rate (max r (max rdyn rA)) (2 * w)) β ε D

/-- The conclusion of **Theorem 1.3(iii)**: an exponentially small KMS gap, for every fixed `c'' < c`. -/
def SmallGapOfFamily : Prop :=
  ∀ β c' : ℝ, 2 * Real.log 2 / (s * δ / 80) ≤ β →
    c' < kappa0 (s * δ / 80) (max 1 (((max r (max rdyn rA) : ℕ) : ℝ) * (2 * w : ℕ))) / 8 → ∀ᶠ i in atTop, ∀ R : (C i).MinWeightReps,
      let M := (C i).memory R (2 * w) s δ
      M.GapLe r β (Real.exp (-c' * N i)) (LocalDynamics rdyn (K₀ * (N i : ℝ) ^ α₀) β) ∧
      M.GapLe r β (Real.exp (-c' * N i)) (FilteredDynamics (max r rA) (K₀ * (N i : ℝ) ^ α₀) β) ∧
      M.SamplerGapLe r rA ((N i : ℝ) ^ c₀) β (Real.exp (-c' * N i))

end

open MeasureTheory Filter
open scoped InnerProductSpace InnerProduct

/-! ## The main theorems -/

/-- **Theorem 1.1**, with the exact recovery from Pauli noise before storage. `n₀` depends only on the constants, not on `V`, `β` or the
evolution. -/
theorem main_1_1 (Δ r rdyn : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      (C.memory R Δ s d₀).Recovers ∧ ∀ β, 2 * Real.log 2 / (s * d₀ / 80) ≤ β →
        (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rdyn) Δ) (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) := by sorry

/-- **Theorem 1.1 for locally testable codes**, with the usual normalized soundness `ρ` in place of (Q3): `s = ρ R₀ / w`
(Proposition 2.1). -/
theorem main_1_1_locally_testable (w Δ r rdyn : ℕ) (R₀ d₀ ρ K₀ α₀ : ℝ) (hw : 0 < w) (hR₀ : 0 < R₀) (hd₀ : 0 < d₀) (hρ : 0 < ρ)
    (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.RowWtLe w → C.IncidenceLe Δ → C.NoZeroRows →
      R₀ * n ≤ C.k → C.DistAtLeast (d₀ * n) → NormSound C.HX ρ → NormSound C.HZ ρ →
      (C.memory R Δ (ρ * R₀ / w) d₀).Recovers ∧ ∀ β, 2 * Real.log 2 / (ρ * R₀ / w * d₀ / 80) ≤ β →
        (C.memory R Δ (ρ * R₀ / w) d₀).Robust r ((C.memory R Δ (ρ * R₀ / w) d₀).rate (max r rdyn) Δ)
          (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) := by sorry

/-- **Theorem 1.2(a).** -/
theorem main_1_2_a (Δ r rA : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      ∀ β, 2 * Real.log 2 / (s * d₀ / 80) ≤ β → (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rA) Δ)
        (FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β) := by sorry

/-- **Theorem 1.2(b)**. `n₂` depends on the fixed `β`. -/
theorem main_1_2_b (Δ r rA : ℕ) (s d₀ c₀ β : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β) :
    ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rA) Δ) (SamplerDynamics rA ((n : ℝ) ^ c₀) β) := by sorry

/-- **Theorem 1.2(c)**, for `Δ ≥ 1` and `n > 10 (r Δ / s + r) / d₀`, in particular for every `n ≥ n_loc`. -/
theorem main_1_2_c (Δ r : ℕ) (hΔ : 0 < Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (n mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps)
    (hC : C.IsGood Δ s d₀) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n) : (C.memory R Δ s d₀).RobustUnitary r Δ := by sorry

section Instantiation

variable (N mX mZ : ℕ → ℕ) (C : ∀ i, CSSCode (N i) (mX i) (mZ i)) (w : ℕ) (δ s : ℝ) (r rdyn rA : ℕ) (K₀ α₀ c₀ : ℝ)
variable (α ρ cm : ℝ) (hC : IsLTCFamily N mX mZ C w α δ ρ cm) (hK₀ : 0 < K₀)
include hC hK₀

/-- **Theorem 1.3(i)** for every family with the properties of [CHLT26, Theorem 1.2], with `s = ρ c_m`, `Θ(n)` logical qubits and a
code space of dimension `2^k`. -/
theorem main_1_3_i :
    (∀ i, α * N i ≤ (C i).k ∧ (C i).k ≤ N i ∧
      Module.finrank ℂ (LinearMap.range ((C i).codeProj : Qubits (N i) →ₗ[ℂ] Qubits (N i))) = 2 ^ (C i).k) ∧
    StorageOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ := by sorry

/-- **Theorem 1.3(ii)** for every such family. -/
theorem main_1_3_ii : SlowMixingOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ := by sorry

/-- **Theorem 1.3(iii)** for every such family. -/
theorem main_1_3_iii : SmallGapOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ := by sorry

end Instantiation

/-- **Theorem 1.3**: such families exist, given [CHLT26, Theorem 1.2]. -/
theorem main_1_3 (hCHLT : CHLT26) (r rdyn rA : ℕ) (K₀ α₀ c₀ : ℝ) (hK₀ : 0 < K₀) :
    ∃ N mX mZ C w α δ ρ cm, IsLTCFamily N mX mZ C w α δ ρ cm ∧
      (∀ i, α * N i ≤ (C i).k ∧ (C i).k ≤ N i ∧
        Module.finrank ℂ (LinearMap.range ((C i).codeProj : Qubits (N i) →ₗ[ℂ] Qubits (N i))) = 2 ^ (C i).k) ∧
      StorageOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ ∧ SlowMixingOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ ∧
      SmallGapOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ := by sorry

/-- **Theorem 1.4**: every stabilizer code with qubit incidence at most `Δ` and a linear Pauli energy barrier, with the
reachability decoder: the exact recovery from Pauli noise, and storage for the local and the filtered dynamics. -/
theorem main_1_4 (Δ r rdyn rA : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) → IsDensity τ₀ →
      S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      let M := S.memory Δ b R τ₀
      M.Recovers ∧ ∀ β, 2 * Real.log 2 / (b / 32) ≤ β →
        M.Robust r (M.rate (max r rdyn) Δ) (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) ∧
        M.Robust r (M.rate (max r rA) Δ) (FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β) := by sorry

/-- **Theorem 1.4**, unitary storage, for every `n ≥ n_loc^bar = 1 + ⌈max(4(rΔ + 1)/b, B/λ)⌉`. -/
theorem main_1_4_unitary (Δ r : ℕ) (b : ℝ) (hb : 0 < b) (n m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊)
    (τ₀ : Qubits n →L[ℂ] Qubits n) (hΔ : S.IncidenceLe Δ) (hE : S.BarrierAtLeast (b * n))
    (hτ₀ : IsDensity τ₀) (hτ₀' : S.sector 0 * τ₀ * S.sector 0 = τ₀)
    (hn : 1 + ⌈max (4 * ((r : ℝ) * Δ + 1) / b) (max 1 ((r : ℝ) * Δ) / (b / 32))⌉₊ ≤ n) : (S.memory Δ b R τ₀).RobustUnitary r Δ := by sorry

/-- **Theorem 1.4**, the statements for a fixed inverse temperature: the samplers, and "Moreover", mixing and gap for all three classes. -/
theorem main_1_4_fixed_temperature (Δ r rdyn rA : ℕ) (b K₀ α₀ c₀ β ε c' : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β) (hε : 0 < ε ∧ ε < 1 / 2)
    (hc' : c' < kappa0 (b / 32) (max 1 (((max r (max rdyn rA) : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → IsDensity τ₀ →
      S.sector 0 * τ₀ * S.sector 0 = τ₀ → 2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n)) →
      let M := S.memory Δ b R τ₀
      M.Robust r (M.rate (max r rA) Δ) (SamplerDynamics rA ((n : ℝ) ^ c₀) β) ∧
      (∀ D ∈ [LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β, FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β,
        SamplerDynamics rA ((n : ℝ) ^ c₀) β], M.MixesSlowly r (M.rate (max r (max rdyn rA)) Δ) β ε D) ∧
      M.GapLe r β (Real.exp (-c' * n)) (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) ∧
      M.GapLe r β (Real.exp (-c' * n)) (FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β) ∧
      M.SamplerGapLe r rA ((n : ℝ) ^ c₀) β (Real.exp (-c' * n)) := by sorry

end PassiveMemory
