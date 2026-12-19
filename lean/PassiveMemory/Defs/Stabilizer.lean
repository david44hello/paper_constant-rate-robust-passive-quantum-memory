-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Qubits
public import PassiveMemory.Defs.Channels

/-!
# Pauli stabilizer codes, the Pauli energy barrier and the reachability decoder

A Pauli stabilizer code on `n` qubits is given by `m` commuting Hermitian Pauli check operators
`C_a = ph_a · X(cx_a) Z(cz_a)` with `C_a² = 1`. Its check Hamiltonian is `H₀ = Σ_a (I - C_a)/2`. The
syndrome of a Pauli string `X(x) Z(z)` is the vector of the checks it anticommutes with, and its
energy is the weight of that syndrome. For a sign pattern `j`, the sector projector `Π_j` is the
product of the projectors `(I + (-1)^{j_a} C_a)/2`; the code space is the sector of `j = 0`.

A single-qubit Pauli path changes a Pauli string on at most one qubit per step. A Pauli string is
reachable below the level `E` when such a path leads to it from the identity with all energies at
most `E`. The Pauli energy barrier exceeds `E` when every reachable Pauli string with zero syndrome
lies in the stabilizer group up to a phase. The reachability decoder corrects every reachable
syndrome by its fixed reachable representative and replaces every other sector by a fixed logical
state `τ₀`.
-/

@[expose] public section

namespace PassiveMemory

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

end PassiveMemory
