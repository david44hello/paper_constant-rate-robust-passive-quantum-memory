-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.QubitBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Minimum-weight representatives and the distance bound for local errors -/

@[expose] public section
namespace PassiveMemory

open Matrix

variable {n mX mZ : ℕ}
local notation "Bits" => Fin n → ZMod 2
local notation "Op" => Qubits n →L[ℂ] Qubits n
local notation "Words" => ((Fin n → ZMod 2) × (Fin n → ZMod 2))

variable (C : CSSCode n mX mZ)

theorem dec_mem (x z : Bits) : C.syndrome x z ∈ C.feasible :=
  Finset.mem_image.mpr ⟨(x,z), Finset.mem_univ _, rfl⟩

theorem dec_syndrome_add (x z y w : Bits) :
    C.syndrome (x + y) (z + w) = C.syndrome x z + C.syndrome y w := by
  simp [CSSCode.syndrome, mulVec_add, Prod.mk_add_mk]

theorem dec_syndrome_zero : C.syndrome 0 0 = 0 := by
  simp [CSSCode.syndrome]

theorem dec_syndrome_eq (x z y w : Bits) :
    C.syndrome (x + y) (z + w) = 0 ↔ C.syndrome x z = C.syndrome y w := by
  rw [dec_syndrome_add]
  have hh (j : Syndrome mX mZ) : j + j = 0 := Prod.ext (qb_add_self _) (qb_add_self _)
  constructor
  · intro h
    exact add_right_cancel (h.trans (hh _).symm)
  · intro h
    rw [h, hh]

/-- Representatives exist even when the listed checks have linear dependencies. -/
theorem dec_reps_exist : Nonempty C.MinWeightReps := by
  classical
  let weight := fun p : Words => pauliWt p.1 p.2
  have h (j : Syndrome mX mZ) : ∃ p : Words,
      (j = 0 → p = 0) ∧ (j ∈ C.feasible → C.syndrome p.1 p.2 = j ∧
        ∀ x z, C.syndrome x z = j → weight p ≤ pauliWt x z) := by
    by_cases hj : j = 0
    · subst j
      refine ⟨0, fun _ => rfl, fun _ => ⟨dec_syndrome_zero C, fun _ _ _ => ?_⟩⟩
      simp [weight, pauliWt]
    by_cases hm : j ∈ C.feasible
    · let F := Finset.univ.filter fun p : Words => C.syndrome p.1 p.2 = j
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hm
      obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image F weight
        ⟨p, Finset.mem_filter.mpr ⟨hp, he⟩⟩
      refine ⟨q, fun h' => (hj h').elim, fun _ => ⟨(Finset.mem_filter.mp hq).2, ?_⟩⟩
      exact fun x z h' => hmin (x,z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    · exact ⟨0, fun _ => rfl, fun h' => (hm h').elim⟩
  choose rep hr using h
  exact ⟨⟨rep, fun j hj => ((hr j).2 hj).1, fun j hj => ((hr j).2 hj).2, (hr 0).1 rfl⟩⟩

theorem dec_wt_add (x z y w : Bits) :
    pauliWt (x + y) (z + w) ≤ pauliWt x z + pauliWt y w := by
  unfold pauliWt
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at *
  by_contra! he
  simp [he.1.1, he.1.2, he.2.1, he.2.2] at hi

theorem dec_hw_add {m : ℕ} (x y : Fin m → ZMod 2) : hw (x + y) ≤ hw x + hw y := by
  unfold hw
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at *
  by_contra! he
  simp [he.1, he.2] at hi

theorem dec_hw_near {m : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (S : Finset (Fin n))
    (x : Bits) (hx : ∀ i, i ∉ S → x i = 0) :
    hw (M *ᵥ x) ≤ (qb_nearSet M S).card := by
  apply Finset.card_le_card
  intro a ha
  simp only [qb_nearSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  apply (Finset.mem_filter.mp ha).2
  change ∑ i, M a i * x i = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · rw [h i hi, zero_mul]
  · rw [hx i hi, mul_zero]

def dec_energyWt (j : Syndrome mX mZ) : ℕ := hw j.1 + hw j.2

theorem dec_energy_shift (Δ : ℕ) (hinc : C.IncidenceLe Δ) (j : Syndrome mX mZ)
    (S : Finset (Fin n)) (x z : Bits) (h : ∀ i, i ∉ S → x i = 0 ∧ z i = 0) :
    dec_energyWt (C.syndrome x z + j) ≤ dec_energyWt j + S.card * Δ := by
  have hz := dec_hw_near C.HZ S x (fun i hi => (h i hi).1)
  have hx := dec_hw_near C.HX S z (fun i hi => (h i hi).2)
  have hj := qb_near_card C Δ hinc S
  change hw (C.HZ *ᵥ x + j.1) + hw (C.HX *ᵥ z + j.2) ≤ (hw j.1 + hw j.2) + _
  exact (add_le_add (dec_hw_add _ _) (dec_hw_add _ _)).trans (by omega)

theorem dec_rep_bound (E : C.MinWeightReps) {s : ℝ} (hsound : C.Sound s)
    (j : Syndrome mX mZ) (hj : j ∈ C.feasible) :
    (pauliWt (E.rep j).1 (E.rep j).2 : ℝ) ≤ dec_energyWt j / s := by
  obtain ⟨⟨u,v⟩, _, he⟩ := Finset.mem_image.mp hj
  change C.syndrome u v = j at he
  obtain ⟨x,z,hx,hz,hw⟩ := hsound u v
  have he' : C.syndrome x z = j := (Prod.ext hx hz : C.syndrome x z = C.syndrome u v).trans he
  have hle : (pauliWt (E.rep j).1 (E.rep j).2 : ℝ) ≤ pauliWt x z := by
    exact_mod_cast E.rep_min j hj x z he'
  refine hle.trans ?_
  rw [← he]
  exact hw

/-- The transition between the two chosen corrections has trivial syndrome. -/
theorem dec_transition_syndrome (E : C.MinWeightReps) (j : Syndrome mX mZ) (hj : j ∈ C.feasible)
    (x z : Bits) (k : Syndrome mX mZ) (hk : k ∈ C.feasible) (he : C.syndrome x z + j = k) :
    C.syndrome ((E.rep k).1 + (x + (E.rep j).1)) ((E.rep k).2 + (z + (E.rep j).2)) = 0 := by
  rw [dec_syndrome_eq, dec_syndrome_add, E.rep_syndrome k hk, E.rep_syndrome j hj, he]

/-- Both corrections are small by soundness, including the one after the local shift. -/
theorem dec_transition_weight (E : C.MinWeightReps) (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (j : Syndrome mX mZ) (hj : j ∈ C.feasible)
    (hjlow : (dec_energyWt j : ℝ) ≤ s * d₀ / 5 * n)
    (S : Finset (Fin n)) (hS : S.card ≤ r) (x z : Bits) (hxz : ∀ i, i ∉ S → x i = 0 ∧ z i = 0)
    (k : Syndrome mX mZ) (hk : k ∈ C.feasible) (he : C.syndrome x z + j = k) :
    (pauliWt ((E.rep k).1 + (x + (E.rep j).1)) ((E.rep k).2 + (z + (E.rep j).2)) : ℝ) <
      d₀ * n := by
  have hshift : (dec_energyWt k : ℝ) ≤ dec_energyWt j + (r : ℝ) * Δ := by
    rw [← he]
    exact_mod_cast (dec_energy_shift C Δ hinc j S x z hxz).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right Δ hS) _)
  have hwt : pauliWt x z ≤ r := by
    refine (Finset.card_le_card ?_).trans hS
    intro i hi
    by_contra hi'
    have h := hxz i hi'
    exact ((Finset.mem_filter.mp hi).2).elim (fun he' => he' h.1) (fun he' => he' h.2)
  have htri := (dec_wt_add (E.rep k).1 (E.rep k).2 (x + (E.rep j).1) (z + (E.rep j).2)).trans
    (Nat.add_le_add_left ((dec_wt_add x z (E.rep j).1 (E.rep j).2).trans
      (Nat.add_le_add_right hwt _)) _)
  have he₁ := dec_rep_bound C E hsound k hk
  have he₂ := dec_rep_bound C E hsound j hj
  have htri' : (pauliWt ((E.rep k).1 + (x + (E.rep j).1))
      ((E.rep k).2 + (z + (E.rep j).2)) : ℝ) ≤
      (pauliWt (E.rep k).1 (E.rep k).2 : ℝ) + (r + (pauliWt (E.rep j).1 (E.rep j).2 : ℝ)) := by
    exact_mod_cast htri
  have hsmall := (div_lt_iff₀ hd₀).mp hn
  have hsep := div_le_div_of_nonneg_right hjlow hs.le
  rw [show s * d₀ / 5 * n / s = d₀ * n / 5 by field_simp] at hsep
  have hkbound := div_le_div_of_nonneg_right hshift hs.le
  rw [add_div] at hkbound
  have hnpos : 0 < d₀ * n := by
    rw [mul_comm]
    exact lt_of_le_of_lt (by positivity) hsmall
  linarith only [hsmall, hsep, htri', he₁, he₂, hkbound, hnpos]

end PassiveMemory
