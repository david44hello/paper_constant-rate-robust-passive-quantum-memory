-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.DecoderPauli

/-!
# Bandwidth of local operators for the check Hamiltonian of a Pauli stabilizer code

Let `T` be supported on a set `S` of qubits. Split the check Hamiltonian `H₀ = Σ_a (I - C_a)/2`
as `H₀ = F + N`, where `F` collects the terms of the checks whose support misses `S` and `N` the
terms of the checks whose support meets `S`.

* A check missing `S` is a phase times `X(x) Z(z)` with `x`, `z` vanishing on `S`; such strings
  commute with every operator supported on `S`. Hence `[T, F] = 0` and `[T†, F] = 0`.
* The checks are commuting self-adjoint involutions, so `F` is self-adjoint and commutes with `H₀`.
* Each term `(I - C_a)/2` lies between `0` and `1`, and at most `|S| Δ` checks meet `S` (each qubit
  of `S` lies in at most `Δ` checks), so `0 ≤ N ≤ |S| Δ`.

The abstract bandwidth step for such a split then gives the bandwidth `B ≥ |S| Δ` of `T` and `T†`.
-/

@[expose] public section

namespace PassiveMemory

open scoped InnerProductSpace
open ContinuousLinearMap

variable {n m : ℕ}

/-- The term `(I - C_a)/2` of the check Hamiltonian. -/
noncomputable def h9_term (S : StabCode n m) (a : Fin m) : Qubits n →L[ℂ] Qubits n :=
  (1 / 2 : ℂ) • (1 - S.check a)

/-- The checks whose support misses the set `Sq` of qubits. -/
def h9_farSet (S : StabCode n m) (Sq : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun a => ∀ i ∈ Sq, S.cx a i = 0 ∧ S.cz a i = 0

/-- The checks whose support meets the set `Sq` of qubits. -/
def h9_nearSet (S : StabCode n m) (Sq : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun a => ¬ ∀ i ∈ Sq, S.cx a i = 0 ∧ S.cz a i = 0

/-- The terms of the checks whose support misses `Sq`. -/
noncomputable def h9_far (S : StabCode n m) (Sq : Finset (Fin n)) : Qubits n →L[ℂ] Qubits n :=
  ∑ a ∈ h9_farSet S Sq, h9_term S a

/-- The terms of the checks whose support meets `Sq`. -/
noncomputable def h9_near (S : StabCode n m) (Sq : Finset (Fin n)) : Qubits n →L[ℂ] Qubits n :=
  ∑ a ∈ h9_nearSet S Sq, h9_term S a

theorem h9_ham_eq (S : StabCode n m) : S.ham = ∑ a, h9_term S a := rfl

theorem h9_ham_split (S : StabCode n m) (Sq : Finset (Fin n)) :
    S.ham = h9_far S Sq + h9_near S Sq := by
  rw [h9_ham_eq, h9_far, h9_near, h9_farSet, h9_nearSet]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem h9_check_selfAdjoint (S : StabCode n m) (a : Fin m) : IsSelfAdjoint (S.check a) :=
  S.herm a

theorem h9_check_sq (S : StabCode n m) (a : Fin m) : S.check a * S.check a = 1 :=
  S.sq a

theorem h9_term_selfAdjoint (S : StabCode n m) (a : Fin m) : IsSelfAdjoint (h9_term S a) :=
  qb_term_selfAdjoint _ (h9_check_selfAdjoint S a)

theorem h9_term_comm (S : StabCode n m) (a b : Fin m) :
    Commute (h9_term S a) (h9_term S b) :=
  qb_term_commute (S.comm a b)

theorem h9_ham_selfAdjoint (S : StabCode n m) : IsSelfAdjoint S.ham := by
  rw [h9_ham_eq]
  exact isSelfAdjoint_sum (R := Qubits n →L[ℂ] Qubits n) _ fun a _ => h9_term_selfAdjoint S a

theorem h9_far_selfAdjoint (S : StabCode n m) (Sq : Finset (Fin n)) :
    IsSelfAdjoint (h9_far S Sq) :=
  isSelfAdjoint_sum (R := Qubits n →L[ℂ] Qubits n) _ fun a _ => h9_term_selfAdjoint S a

/-- The far part commutes with the check Hamiltonian, since all check terms commute. -/
theorem h9_far_commute_ham (S : StabCode n m) (Sq : Finset (Fin n)) :
    Commute (h9_far S Sq) S.ham := by
  rw [h9_ham_eq, h9_far]
  exact Commute.sum_left _ _ _ fun a _ =>
    Commute.sum_right _ _ _ fun b _ => h9_term_comm S a b

/-- An operator supported on `Sq` commutes with every check whose support misses `Sq`. -/
theorem h9_supported_commute_check (S : StabCode n m) {Sq : Finset (Fin n)}
    {T : Qubits n →L[ℂ] Qubits n} (hT : SupportedOn T Sq) {a : Fin m}
    (ha : a ∈ h9_farSet S Sq) : Commute T (S.check a) := by
  have hv := (Finset.mem_filter.1 ha).2
  have hX := qb_commute_pauli_X hT (S.cx a) fun i hi => (hv i hi).1
  have hZ := qb_commute_pauli_Z hT (S.cz a) fun i hi => (hv i hi).2
  rw [StabCode.check, dec_XZ]
  exact (hX.mul_right hZ).smul_right _

/-- An operator supported on `Sq` commutes with the far part. -/
theorem h9_supported_commute_far (S : StabCode n m) {Sq : Finset (Fin n)}
    {T : Qubits n →L[ℂ] Qubits n} (hT : SupportedOn T Sq) : Commute T (h9_far S Sq) := by
  rw [h9_far]
  exact Commute.sum_right _ _ _ fun a ha =>
    qb_commute_term (h9_supported_commute_check S hT ha)

/-- At most `|Sq| Δ` checks meet `Sq`. -/
theorem h9_nearSet_card (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (Sq : Finset (Fin n)) : (h9_nearSet S Sq).card ≤ Sq.card * Δ := by
  have hsub : h9_nearSet S Sq ⊆
      Sq.biUnion fun i => Finset.univ.filter fun a => S.cx a i ≠ 0 ∨ S.cz a i ≠ 0 := by
    intro a ha
    simp only [h9_nearSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at ha
    obtain ⟨i, hi, hai⟩ := ha
    refine Finset.mem_biUnion.2 ⟨i, hi, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  calc (h9_nearSet S Sq).card
      ≤ ∑ i ∈ Sq, (Finset.univ.filter fun a => S.cx a i ≠ 0 ∨ S.cz a i ≠ 0).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Sq, Δ := Finset.sum_le_sum fun i _ => hinc i
    _ = Sq.card * Δ := by rw [Finset.sum_const, smul_eq_mul]

/-- The near part lies between `0` and `|Sq| Δ`. -/
theorem h9_near_bounds (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (Sq : Finset (Fin n)) (y : Qubits n) :
    0 ≤ RCLike.re ⟪h9_near S Sq y, y⟫_ℂ ∧
      RCLike.re ⟪h9_near S Sq y, y⟫_ℂ ≤ (Sq.card : ℝ) * Δ * ‖y‖ ^ 2 := by
  have hb := qb_sum_bounds (h9_nearSet S Sq) (h9_term S) y
    fun a => qb_term_bounds _ (h9_check_selfAdjoint S a) (h9_check_sq S a) y
  have hc : ((h9_nearSet S Sq).card : ℝ) ≤ (Sq.card : ℝ) * Δ := by
    exact_mod_cast h9_nearSet_card S Δ hinc Sq
  have hy : 0 ≤ ‖y‖ ^ 2 := by positivity
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hc hy

theorem h9_inner_split (S : StabCode n m) (Sq : Finset (Fin n)) (y : Qubits n) :
    RCLike.re ⟪S.ham y, y⟫_ℂ =
      RCLike.re ⟪h9_far S Sq y, y⟫_ℂ + RCLike.re ⟪h9_near S Sq y, y⟫_ℂ := by
  rw [h9_ham_split S Sq, add_apply, inner_add_left, map_add]

/-- **Section 7**, property (P1), bandwidth of operators supported on `Sq`. -/
theorem sec_7_bandwidth_proof {n m : ℕ} (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (Sq : Finset (Fin n)) (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T Sq) (B : ℝ)
    (hB : (Sq.card : ℝ) * Δ ≤ B) :
    HasBandwidth S.ham T B ∧ HasBandwidth S.ham (star T) B := by
  have hH := h9_ham_selfAdjoint S
  have hF := h9_far_selfAdjoint S Sq
  have hc := h9_far_commute_ham S Sq
  have hTF := h9_supported_commute_far S hT
  have hle : ∀ y : Qubits n, RCLike.re ⟪h9_far S Sq y, y⟫_ℂ ≤ RCLike.re ⟪S.ham y, y⟫_ℂ := by
    intro y
    rw [h9_inner_split S Sq]
    linarith [(h9_near_bounds S Δ hinc Sq y).1]
  have hge : ∀ y : Qubits n, RCLike.re ⟪S.ham y, y⟫_ℂ ≤
      RCLike.re ⟪h9_far S Sq y, y⟫_ℂ + B * ‖y‖ ^ 2 := by
    intro y
    rw [h9_inner_split S Sq]
    have h1 := (h9_near_bounds S Δ hinc Sq y).2
    have h2 : (Sq.card : ℝ) * Δ * ‖y‖ ^ 2 ≤ B * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  have hTF' : Commute (star T) (h9_far S Sq) := by
    simpa [hF.star_eq] using hTF.star_star
  exact ⟨qb_hasBandwidth_of_split _ _ _ hH hF hc hTF B hle hge,
    qb_hasBandwidth_of_split _ _ _ hH hF hc hTF' B hle hge⟩

end PassiveMemory
