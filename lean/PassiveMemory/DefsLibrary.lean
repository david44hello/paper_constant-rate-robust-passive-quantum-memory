-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs

/-!
# Definitions that only the library uses

No main theorem mentions them: the bandwidth condition, the decoded observables, and the Heisenberg pictures of the two decoders.
-/

@[expose] public section

namespace PassiveMemory

open Matrix

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- The bandwidth condition: `A` maps the spectral subspace `{H₀ ≤ t}` into `{H₀ ≤ t + B}`
for every real `t`, i.e. `A` has no matrix elements between `H₀`-eigenspaces whose energies differ
by more than `B` upward. (For self-adjoint `A` this is the two-sided condition.) -/
def HasBandwidth (H₀ A : E →L[ℂ] E) (B : ℝ) : Prop :=
  ∀ t : ℝ, (1 - specProj H₀ (t + B)) * A * specProj H₀ t = 0

end Operators

section Codes

variable {n mX mZ : ℕ}

namespace CSSCode

/-- The decoded observable `D = Σ_j E_j A E_j†` of an operator `A` on the code space, summed over
the feasible syndromes with their fixed representatives `E_j`. -/
noncomputable def decObs (C : CSSCode n mX mZ) (E : MinWeightReps C) (A : Qubits n →L[ℂ] Qubits n) :
    Qubits n →L[ℂ] Qubits n :=
  ∑ j ∈ C.feasible, pauli (E.rep j).1 (E.rep j).2 * A * star (pauli (E.rep j).1 (E.rep j).2)

/-- The Heisenberg picture of the decoder: `𝒟†(A) = Σ_j E_j Π A Π E_j†`. For an operator `A` on the
code space this is the decoded observable `decObs`. -/
noncomputable def decChanDual (C : CSSCode n mX mZ) (E : MinWeightReps C) :
    SuperOp (Qubits n) (Qubits n) :=
  ∑ j ∈ C.feasible, sandwich (pauli (E.rep j).1 (E.rep j).2 * C.codeProj)
    (pauli (E.rep j).1 (E.rep j).2 * C.codeProj)

end CSSCode

/-- The decay exponent `c = κ₀ / 8` of the main theorems, where `κ₀ = min {η, log 2}`,
`η = λ log 2 / (2B)`, `λ = s d₀ / 80` and `B = max(1, r_* Δ)`. -/
noncomputable def cRate (s d₀ : ℝ) (rstar Δ : ℕ) : ℝ :=
  kappa0 (s * d₀ / 80) (max 1 ((rstar : ℝ) * Δ)) / 8

end Codes

section Stabilizer

variable {n m : ℕ}

namespace StabCode

open Classical in
/-- The Heisenberg picture of the reachability decoder:
`𝒟_reach†(A) = Σ_{j reachable} Π_j E_j Π₀ A Π₀ E_j† Π_j + Σ_{l not reachable} Tr(τ₀ A) Π_l`. -/
noncomputable def reachDecDual (S : StabCode n m) (Estar : ℕ) (Rp : S.ReachReps Estar)
    (τ₀ : Qubits n →L[ℂ] Qubits n) : SuperOp (Qubits n) (Qubits n) :=
  ∑ j : Fin m → ZMod 2, if S.Reachable Estar j then
      sandwich (S.sector j * pauli (Rp.rep j).1 (Rp.rep j).2 * S.sector 0)
        (S.sector j * pauli (Rp.rep j).1 (Rp.rep j).2 * S.sector 0)
    else replaceChan (S.sector j) ∘ₗ LinearMap.mulLeft ℂ τ₀

end StabCode

end Stabilizer

section Reference

open scoped TensorProduct

/-- `Qubits n ⊗ R` is finite-dimensional, hence complete. -/
instance instCompleteSpaceQubitsTensor (n : ℕ) (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] : CompleteSpace (Qubits n ⊗[ℂ] R) :=
  FiniteDimensional.complete ℂ _

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The decoded observable `D = Σ_j (E_j ⊗ I) A (E_j ⊗ I)†` of an operator `A` on
`Qubits n ⊗ R`, summed over the feasible syndromes with their fixed representatives `E_j`. -/
noncomputable def decObsRef (C : CSSCode n mX mZ) (E : MinWeightReps C) (R : Type*)
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R) :=
  ∑ j ∈ C.feasible, (pauli (E.rep j).1 (E.rep j).2).rTensor R * A *
    star ((pauli (E.rep j).1 (E.rep j).2).rTensor R)

end CSSCode

end Reference

end PassiveMemory
