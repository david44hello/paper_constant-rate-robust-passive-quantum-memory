-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Decoder
public import PassiveMemory.Defs.Channels

/-!
# The minimum-weight decoder as a channel

The code space `𝒞 = ran Π` (`Π = 1{H₀ ≤ 0}`) carries the logical information. With the logical space
identified with the code space, the minimum-weight decoder is the channel
`𝒟(τ) = Σ_j Π E_j† τ E_j Π`, the sum over the feasible syndromes `j` with their fixed
representatives `E_j`: it measures the syndrome, applies the correction and returns the state on the
code space. For an encoding isometry `W : ℋ_log → ℋ_phys` with `W W† = Π`, the paper's decoder
`ℬ(ℋ_phys) → ℬ(ℋ_log)` is `τ ↦ W† 𝒟(τ) W`, and the encoding is `τ ↦ W τ W†`.
-/

@[expose] public section

namespace PassiveMemory

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The minimum-weight decoder as a channel on the physical operators, with values on the code space:
`𝒟(τ) = Σ_j Π E_j† τ E_j Π`. -/
noncomputable def decChan (C : CSSCode n mX mZ) (E : MinWeightReps C) : SuperOp (Qubits n) (Qubits n) :=
  ∑ j ∈ C.feasible, sandwich (C.codeProj * star (pauli (E.rep j).1 (E.rep j).2))
    (C.codeProj * star (pauli (E.rep j).1 (E.rep j).2))

/-- The Heisenberg picture of the decoder: `𝒟†(A) = Σ_j E_j Π A Π E_j†`. For an operator `A` on the
code space this is the decoded observable `decObs`. -/
noncomputable def decChanDual (C : CSSCode n mX mZ) (E : MinWeightReps C) :
    SuperOp (Qubits n) (Qubits n) :=
  ∑ j ∈ C.feasible, sandwich (pauli (E.rep j).1 (E.rep j).2 * C.codeProj)
    (pauli (E.rep j).1 (E.rep j).2 * C.codeProj)

end CSSCode

/-- The contractions supported on at most `r` qubits. -/
def localContractions (n r : ℕ) : Set (Qubits n →L[ℂ] Qubits n) :=
  {S | ‖S‖ ≤ 1 ∧ ∃ St : Finset (Fin n), SupportedOn S St ∧ St.card ≤ r}

/-- The decay exponent `c = κ₀ / 8` of the main theorems, where `κ₀ = min {η, log 2}`,
`η = λ log 2 / (2B)`, `λ = s d₀ / 80` and `B = max(1, r_* Δ)`. -/
noncomputable def cRate (s d₀ : ℝ) (rstar Δ : ℕ) : ℝ :=
  kappa0 (s * d₀ / 80) (max 1 ((rstar : ℝ) * Δ)) / 8

end PassiveMemory
