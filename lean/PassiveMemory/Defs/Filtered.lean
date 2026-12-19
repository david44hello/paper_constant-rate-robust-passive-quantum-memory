-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Channels
public import PassiveMemory.Defs.Evolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The bounded-first-moment Heisenberg-filtered class

The class of generators of Proposition 5.2. The adjoint generator has the form
`L†(X) = i [K, X] + Σ_k ∫ W_k(τ)† X V_k(τ) μ_k(dτ)`, `K = Σ_l ∫ U_l(τ) ν_l(dτ)`,
where each `V_k(τ)` and `U_l(τ)` is a product of two Heisenberg-evolved operators `S(u)` with `S` in a
given set `𝒮` and `|u| ≤ θ(τ)`. A complex measure is written as a positive finite measure times a
phase, and the phase (a scalar of modulus at most one) is part of the operator.
-/

@[expose] public section

namespace PassiveMemory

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

end PassiveMemory
