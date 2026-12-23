-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.StabBand

/-!
# The bounds `0 ≤ H₀ ≤ Δ n` on the check Hamiltonian

The check Hamiltonian `H₀ = Σ_a (I - C_a)/2` is a sum of terms `(I - C_a)/2` of self-adjoint
involutions `C_a`, each lying between `0` and `1`. Split `H₀` into the terms of the checks that
meet some qubit and the terms of the checks that meet no qubit.

* CSS codes: a row that meets no qubit is the zero row, whose check is the identity, so its term
  vanishes. Every other row meets a qubit, and each qubit lies in at most `Δ` checks, so at most
  `Δ n` terms remain; hence `0 ≤ H₀ ≤ Δ n`.
* Pauli stabilizer codes: every check is a nontrivial Pauli string by assumption, so every check
  meets a qubit and the same count gives `0 ≤ H₀ ≤ Δ n`.
-/

public section
namespace PassiveMemory

open scoped InnerProductSpace
open ContinuousLinearMap

variable {n mX mZ m : ℕ}

/-- For a CSS code, the terms of the checks that meet no qubit vanish: such a check is the zero
row, whose Pauli string is the identity. -/
theorem h13_css_far_univ (C : CSSCode n mX mZ) : qb_far C Finset.univ = 0 := by
  have hX : ∀ a ∈ qb_farSet C.HX Finset.univ, qb_termX C a = 0 := by
    intro a ha
    have h0 : C.HX a = 0 := funext fun i => qb_mem_farSet ha i (Finset.mem_univ i)
    rw [qb_termX, h0, qb_pauli_zero_zero, sub_self, smul_zero]
  have hZ : ∀ b ∈ qb_farSet C.HZ Finset.univ, qb_termZ C b = 0 := by
    intro b hb
    have h0 : C.HZ b = 0 := funext fun i => qb_mem_farSet hb i (Finset.mem_univ i)
    rw [qb_termZ, h0, qb_pauli_zero_zero, sub_self, smul_zero]
  rw [qb_far, Finset.sum_eq_zero hX, Finset.sum_eq_zero hZ, add_zero]

/-- The bounds `0 ≤ H₀ ≤ Δ n` for a CSS code with combined qubit incidence at most `Δ`. -/
theorem h13_css_bounds (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ) (x : Qubits n) :
    0 ≤ RCLike.re ⟪checkHam C x, x⟫_ℂ ∧
      RCLike.re ⟪checkHam C x, x⟫_ℂ ≤ (Δ : ℝ) * n * ‖x‖ ^ 2 := by
  have hb := qb_near_bounds C Δ hinc Finset.univ x
  rw [Finset.card_univ, Fintype.card_fin] at hb
  rw [qb_checkHam_split C Finset.univ, h13_css_far_univ, zero_add]
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  ring

/-- For a stabilizer code whose checks are nontrivial Pauli strings, every check meets a qubit. -/
theorem h13_stab_farSet_univ (S : StabCode n m) (hS : ∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) :
    h9_farSet S Finset.univ = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  have hv := (Finset.mem_filter.1 ha).2
  rcases hS a with h | h
  · exact h (funext fun i => (hv i (Finset.mem_univ i)).1)
  · exact h (funext fun i => (hv i (Finset.mem_univ i)).2)

/-- The bounds `0 ≤ H₀ ≤ Δ n` for a stabilizer code with qubit incidence at most `Δ` whose checks
are nontrivial Pauli strings. -/
theorem h13_stab_bounds (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (hS : ∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) (x : Qubits n) :
    0 ≤ RCLike.re ⟪S.ham x, x⟫_ℂ ∧ RCLike.re ⟪S.ham x, x⟫_ℂ ≤ (Δ : ℝ) * n * ‖x‖ ^ 2 := by
  have hb := h9_near_bounds S Δ hinc Finset.univ x
  rw [Finset.card_univ, Fintype.card_fin] at hb
  rw [h9_ham_split S Finset.univ, h9_far, h13_stab_farSet_univ S hS, Finset.sum_empty, zero_add]
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  ring

/-- **Appendix B**, the bounds `0 ≤ H₀ ≤ Δ n` on the check Hamiltonian: for a CSS code with combined
qubit incidence at most `Δ`, and for a Pauli stabilizer code with qubit incidence at most `Δ` whose
checks are nontrivial Pauli strings. -/
theorem app_b_check_bounds_proof {n : ℕ} (Δ : ℕ) :
    (∀ (mX mZ : ℕ) (C : CSSCode n mX mZ), C.IncidenceLe Δ → ∀ x : Qubits n,
      0 ≤ RCLike.re ⟪checkHam C x, x⟫_ℂ ∧ RCLike.re ⟪checkHam C x, x⟫_ℂ ≤ (Δ : ℝ) * n * ‖x‖ ^ 2) ∧
    ∀ (m : ℕ) (S : StabCode n m), S.IncidenceLe Δ → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) →
      ∀ x : Qubits n,
      0 ≤ RCLike.re ⟪S.ham x, x⟫_ℂ ∧ RCLike.re ⟪S.ham x, x⟫_ℂ ≤ (Δ : ℝ) * n * ‖x‖ ^ 2 :=
  ⟨fun _ _ C hinc x => h13_css_bounds C Δ hinc x,
    fun _ S hinc hS x => h13_stab_bounds S Δ hinc hS x⟩

end PassiveMemory
