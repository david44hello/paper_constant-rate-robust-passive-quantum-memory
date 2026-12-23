-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.StabSectors
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Linear distance and linear energy confinement give a linear Pauli energy barrier

The example of Section 7. Take a path of single-qubit steps from the identity with energies below `κ t₀`, where
`t₀ = min(⌊d/2⌋, ⌊γ n⌋)`. Its distance from the stabilizer group changes by at most one per step. If it reached `t₀`, then every
other Pauli string with zero syndrome would have distance at least `d - t₀ ≥ t₀`, so the energy would be at least `κ t₀` by
confinement. So the distance stays below `t₀`, and the path cannot end at a string of zero syndrome outside the stabilizer group.
-/

public section

namespace PassiveMemory

variable {n m : ℕ}

/-- The weight of a product of two Pauli strings is at most the sum of the weights. -/
theorem pauliWt_add_le (x z x' z' : Fin n → ZMod 2) : pauliWt (x + x') (z + z') ≤ pauliWt x z + pauliWt x' z' := by
  unfold pauliWt
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra h
  push Not at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rw [h1, h2, h3, h4] at hi
  simp at hi

/-- Pauli strings are their own inverses up to a phase. -/
theorem bits_sub_eq_add (x y : Fin n → ZMod 2) : x - y = x + y := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  generalize x i = a
  generalize y i = b
  revert a b
  decide

/-- The checks have zero syndrome, because they commute. -/
theorem syn_check (S : StabCode n m) (a : Fin m) : S.syn (S.cx a) (S.cz a) = 0 := by
  funext b
  by_contra h
  change ¬S.syn (S.cx a) (S.cz a) b = 0 at h
  have h1 := ss_pauli_check S (S.cx a) (S.cz a) b
  rw [ite_eq_right h] at h1
  replace h1 : pauli (S.cx a) (S.cz a) * S.check b = -(S.check b * pauli (S.cx a) (S.cz a)) := h1.trans (by module)
  have h2 : S.check a * S.check b = -(S.check b * S.check a) := by
    change (S.ph a • pauli (S.cx a) (S.cz a)) * S.check b = -(S.check b * (S.ph a • pauli (S.cx a) (S.cz a)))
    rw [smul_mul_assoc, h1, mul_smul_comm, smul_neg]
  have h3 : S.check a * S.check b = 0 := by
    rw [← (ss_check_comm S a b).eq] at h2
    have h5 : S.check a * S.check b = (1 / 2 : ℂ) • (S.check a * S.check b + S.check a * S.check b) := by module
    rw [h5]
    nth_rewrite 1 [h2]
    rw [neg_add_cancel, smul_zero]
  have h4 : (1 : Qubits n →L[ℂ] Qubits n) = 0 := by
    calc (1 : Qubits n →L[ℂ] Qubits n) = S.check a * S.check a * (S.check b * S.check b) := by
          rw [ss_check_sq, ss_check_sq, one_mul]
      _ = S.check a * (S.check a * S.check b) * S.check b := by simp only [mul_assoc]
      _ = 0 := by rw [h3, mul_zero, zero_mul]
  exact one_ne_zero h4

/-- Elements of the stabilizer group have zero syndrome. -/
theorem syn_eq_zero_of_inStab (S : StabCode n m) {x z : Fin n → ZMod 2} (h : S.InStab x z) : S.syn x z = 0 := by
  have key : ∀ p ∈ Submodule.span (ZMod 2) (Set.range fun a => (S.cx a, S.cz a)), S.syn p.1 p.2 = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp => obtain ⟨a, rfl⟩ := hp; exact syn_check S a
    | zero => exact ss_syn_zero S
    | add p q _ _ hp hq => rw [Prod.fst_add, Prod.snd_add, ss_syn_add, hp, hq, add_zero]
    | smul c p _ hp =>
      rcases (by revert c; decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
      · rw [zero_smul]; exact ss_syn_zero S
      · rwa [one_smul]
  exact key _ h

theorem sec_7_example_proof (S : StabCode n m) (d : ℕ) (κ g : ℝ)
    (hdist : ∀ x z, S.syn x z = 0 → ¬ S.InStab x z → d ≤ pauliWt x z)
    (hconf : ∀ (x z : Fin n → ZMod 2) (t : ℕ),
      IsLeast {w | ∃ x' z', S.syn x' z' = 0 ∧ w = pauliWt (x - x') (z - z')} t → (t : ℝ) ≤ g → κ * t ≤ hw (S.syn x z)) :
    S.BarrierAtLeast (κ * (min (d / 2) ⌊g⌋₊ : ℕ)) := by
  intro Estar hE
  set t₀ := min (d / 2) ⌊g⌋₊ with ht₀
  have hpos : 0 < t₀ := by
    rcases Nat.eq_zero_or_pos t₀ with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hE
      exact absurd hE (not_lt.mpr (Nat.cast_nonneg _))
    · exact h
  have hd2 : 2 * t₀ ≤ d := by omega
  have hg : (t₀ : ℝ) ≤ g := by
    have h1 : 0 < ⌊g⌋₊ := hpos.trans_le (min_le_right _ _)
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Nat.pos_of_floor_pos h1).le)
  -- every other string with zero syndrome is far away
  have hfar : ∀ x z s s' y w, S.InStab s s' → S.syn y w = 0 → ¬ S.InStab y w →
      d ≤ pauliWt (x - s) (z - s') + pauliWt (x - y) (z - w) := by
    intro x z s s' y w hs hy hyn
    have h1 : S.syn (s + y) (s' + w) = 0 := by rw [ss_syn_add, syn_eq_zero_of_inStab S hs, hy, add_zero]
    have h2 : ¬ S.InStab (s + y) (s' + w) := fun h => hyn (by
      have h3 := Submodule.sub_mem _ h hs
      rwa [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left] at h3)
    refine (hdist _ _ h1 h2).trans ?_
    have h3 := pauliWt_add_le (x - s) (z - s') (x - y) (z - w)
    have e : ∀ a b c : Fin n → ZMod 2, a - b + (a - c) = b + c := fun a b c => by
      rw [bits_sub_eq_add, bits_sub_eq_add, add_add_add_comm, ← bits_sub_eq_add a a, sub_self, zero_add]
    rwa [e, e] at h3
  have key : ∀ x z, S.Reach Estar x z → ∃ s s', S.InStab s s' ∧ pauliWt (x - s) (z - s') < t₀ := by
    intro x z h
    induction h with
    | id => exact ⟨0, 0, Submodule.zero_mem _, by simpa [pauliWt] using hpos⟩
    | @step x z x' z' _ hstep hen ih =>
      obtain ⟨s, s', hs, hlt⟩ := ih
      by_contra hno
      push Not at hno
      have h1 : pauliWt (x' - s) (z' - s') ≤ t₀ := by
        have h2 := pauliWt_add_le (x' - x) (z' - z) (x - s) (z - s')
        rw [sub_add_sub_cancel, sub_add_sub_cancel] at h2
        omega
      have h3 := le_antisymm h1 (hno s s' hs)
      have hleast : IsLeast {w | ∃ y y', S.syn y y' = 0 ∧ w = pauliWt (x' - y) (z' - y')} t₀ := by
        refine ⟨⟨s, s', syn_eq_zero_of_inStab S hs, h3.symm⟩, ?_⟩
        rintro w ⟨y, y', hy, rfl⟩
        by_cases hyS : S.InStab y y'
        · exact hno y y' hyS
        · have h4 := hfar x' z' s s' y y' hs hy hyS
          omega
      have h5 := hconf x' z' t₀ hleast hg
      have h6 : (hw (S.syn x' z') : ℝ) ≤ Estar := by exact_mod_cast hen
      linarith
  intro x z hr hsyn
  obtain ⟨s, s', hs, hlt⟩ := key x z hr
  by_contra hn
  have h1 := hfar x z s s' x z hs hsyn hn
  have h2 : pauliWt (x - x) (z - z) = 0 := by simp [pauliWt]
  omega

end PassiveMemory
