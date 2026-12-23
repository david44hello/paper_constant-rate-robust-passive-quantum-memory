-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Check counts and soundness of a binary CSS code

**Counts.** A qubit whose column in `H_X` is zero carries the weight-one logical candidate
`Z(e_i)`; distance at least `2` forces `e_i` into the row space of `H_Z`. These unit vectors are
linearly independent, so their number is at most `rank H_Z`, and every remaining qubit lies in the
support of some row of `H_X`. Hence `k ≤ n - rank H_Z ≤ w m_X`, and symmetrically `k ≤ w m_Z`.
Double counting the check–qubit incidences gives `m_X + m_Z ≤ Δ n` when no row is zero.

**Soundness.** For a syndrome `(H_Z x₀, H_X z₀)` take a minimum-weight preimage on each side; its
weight is the distance to the kernel, which the normalized soundness inequality bounds by the
syndrome weight over `ρ c_m`.
-/

@[expose] public section

namespace PassiveMemory

open Matrix

/-! ### Elementary weight facts -/

/-- The Pauli weight is at most the sum of the weights of the `X` and `Z` parts. -/
theorem css_pauliWt_le {n : ℕ} (x z : Fin n → ZMod 2) : pauliWt x z ≤ hw x + hw z := by
  unfold pauliWt hw
  rw [Finset.filter_or]
  exact Finset.card_union_le _ _

/-- `Z(e_i)` has Pauli weight one. -/
theorem css_pauliWt_zero_single {n : ℕ} (i : Fin n) :
    pauliWt (0 : Fin n → ZMod 2) (Pi.single i 1) = 1 := by
  unfold pauliWt
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases hj : j = i <;> simp [hj]

/-- `X(e_i)` has Pauli weight one. -/
theorem css_pauliWt_single_zero {n : ℕ} (i : Fin n) :
    pauliWt (Pi.single i 1) (0 : Fin n → ZMod 2) = 1 := by
  unfold pauliWt
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases hj : j = i <;> simp [hj]

/-- A nonzero vector has weight at least one. -/
theorem css_one_le_hw {n : ℕ} {x : Fin n → ZMod 2} (hx : x ≠ 0) : 1 ≤ hw x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  unfold hw
  exact Finset.card_pos.mpr ⟨i, by simpa using hi⟩

/-! ### Rank and support counting -/

/-- If the unit vectors `e_i`, `i ∈ L`, lie in the row space of `M`, then `|L| ≤ rank M`. -/
theorem css_card_le_rank {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (L : Finset (Fin n))
    (h : ∀ i ∈ L, (Pi.single i 1 : Fin n → ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range M)) :
    L.card ≤ M.rank := by
  rw [Matrix.rank_eq_finrank_span_row (R := ZMod 2)]
  let S := Submodule.span (ZMod 2) (Set.range M.row)
  let b : L → S := fun i => ⟨Pi.single i.1 1, h i.1 i.2⟩
  have hb : LinearIndependent (ZMod 2) b := by
    apply LinearIndependent.of_comp S.subtype
    have hcomp : (S.subtype ∘ b) = (Pi.basisFun (ZMod 2) (Fin n)) ∘ (fun i : L => i.1) := by
      funext i
      simp [b]
    rw [hcomp]
    exact (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent.comp _ Subtype.val_injective
  simpa using hb.fintype_card_le_finrank

/-- The number of qubits with a nonzero column in `M` is at most the total row weight. -/
theorem css_card_nonzero_cols_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (Finset.univ.filter fun i => ∃ a, M a i ≠ 0).card ≤ ∑ a, hw (M a) := by
  calc (Finset.univ.filter fun i => ∃ a, M a i ≠ 0).card
      ≤ (Finset.univ.biUnion fun a => Finset.univ.filter fun i => M a i ≠ 0).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨a, ha⟩ := hi
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨a, ha⟩
    _ ≤ ∑ a, hw (M a) := Finset.card_biUnion_le

/-- The total row weight is at most `m w` when every row has weight at most `w`. -/
theorem css_sum_hw_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (w : ℕ)
    (h : ∀ a, hw (M a) ≤ w) : ∑ a, hw (M a) ≤ m * w := by
  calc ∑ a, hw (M a) ≤ ∑ _a : Fin m, w := Finset.sum_le_sum fun a _ => h a
    _ = m * w := by simp

/-- Double counting: the total row weight equals the total column weight. -/
theorem css_sum_hw_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∑ a, hw (M a) = ∑ i, (Finset.univ.filter fun a => M a i ≠ 0).card := by
  simp only [hw, Finset.card_filter]
  exact Finset.sum_comm

/-- If every unit vector killed by `M` lies in the row space of `N`, then
`n - rank N` is at most the total row weight of `M`. -/
theorem css_sub_rank_le {m m' n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (N : Matrix (Fin m') (Fin n) (ZMod 2))
    (h : ∀ i, M *ᵥ Pi.single i 1 = 0 →
      (Pi.single i 1 : Fin n → ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range N)) :
    n - N.rank ≤ ∑ a, hw (M a) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => ∃ a, M a i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hL := css_card_le_rank N (Finset.univ.filter fun i => ¬ ∃ a, M a i ≠ 0) fun i hi => by
    apply h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hi
    rw [Matrix.mulVec_single_one]
    funext a
    exact hi a
  have hP := css_card_nonzero_cols_le M
  omega

/-! ### Logical candidates of weight one -/

/-- Distance `≥ 2`: if column `i` of `H_X` is zero then `e_i` lies in the row space of `H_Z`. -/
theorem css_single_mem_span_Z {n mX mZ : ℕ} (C : CSSCode n mX mZ) (hd : C.DistAtLeast 2)
    (i : Fin n) (hi : C.HX *ᵥ Pi.single i 1 = 0) :
    (Pi.single i 1 : Fin n → ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range C.HZ) := by
  by_contra hne
  have h := hd 0 (Pi.single i 1) (Matrix.mulVec_zero _) hi (fun hh => hne hh.2)
  rw [css_pauliWt_zero_single] at h
  norm_num at h

/-- Distance `≥ 2`: if column `i` of `H_Z` is zero then `e_i` lies in the row space of `H_X`. -/
theorem css_single_mem_span_X {n mX mZ : ℕ} (C : CSSCode n mX mZ) (hd : C.DistAtLeast 2)
    (i : Fin n) (hi : C.HZ *ᵥ Pi.single i 1 = 0) :
    (Pi.single i 1 : Fin n → ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range C.HX) := by
  by_contra hne
  have h := hd (Pi.single i 1) 0 hi (Matrix.mulVec_zero _) (fun hh => hne hh.1)
  rw [css_pauliWt_single_zero] at h
  norm_num at h

/-- `k ≤ m_X w`. -/
theorem css_k_le_mX {n mX mZ : ℕ} (C : CSSCode n mX mZ) (w : ℕ) (hrow : C.RowWtLe w)
    (hd : C.DistAtLeast 2) : C.k ≤ mX * w := by
  have h1 := css_sub_rank_le C.HX C.HZ (css_single_mem_span_Z C hd)
  have h2 := css_sum_hw_le C.HX w hrow.1
  unfold CSSCode.k
  omega

/-- `k ≤ m_Z w`. -/
theorem css_k_le_mZ {n mX mZ : ℕ} (C : CSSCode n mX mZ) (w : ℕ) (hrow : C.RowWtLe w)
    (hd : C.DistAtLeast 2) : C.k ≤ mZ * w := by
  have h1 := css_sub_rank_le C.HZ C.HX (css_single_mem_span_X C hd)
  have h2 := css_sum_hw_le C.HZ w hrow.2
  unfold CSSCode.k
  omega

/-- `m_X + m_Z ≤ Δ n` when no row is zero and every qubit meets at most `Δ` checks. -/
theorem css_mX_add_mZ_le {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (hz : C.NoZeroRows) : mX + mZ ≤ Δ * n := by
  have h1 : mX ≤ ∑ a, hw (C.HX a) := by
    calc mX = ∑ _a : Fin mX, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => css_one_le_hw (hz.1 a)
  have h2 : mZ ≤ ∑ b, hw (C.HZ b) := by
    calc mZ = ∑ _b : Fin mZ, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun b _ => css_one_le_hw (hz.2 b)
  have h3 : ∑ a, hw (C.HX a) + ∑ b, hw (C.HZ b) ≤ Δ * n := by
    rw [css_sum_hw_eq, css_sum_hw_eq, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _i : Fin n, Δ := Finset.sum_le_sum fun i _ => hinc i
      _ = Δ * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  omega

/-- **Proposition 2.1**, counts: under (Q1)–(Q2), `d ≥ 2` and no zero rows,
`min(m_X, m_Z) ≥ R₀ n / w` and `m_X + m_Z ≤ Δ n`. -/
theorem prop_2_1_counts_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (w Δ : ℕ) (R₀ : ℝ) (hw : 0 < w)
    (hrow : C.RowWtLe w) (hinc : C.IncidenceLe Δ) (hk : R₀ * n ≤ C.k) (hd : C.DistAtLeast 2)
    (hz : C.NoZeroRows) :
    R₀ * n / w ≤ mX ∧ R₀ * n / w ≤ mZ ∧ mX + mZ ≤ Δ * n := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hX : (C.k : ℝ) ≤ mX * w := by exact_mod_cast css_k_le_mX C w hrow hd
  have hZ : (C.k : ℝ) ≤ mZ * w := by exact_mod_cast css_k_le_mZ C w hrow hd
  refine ⟨?_, ?_, css_mX_add_mZ_le C Δ hinc hz⟩
  · rw [div_le_iff₀ hw']
    linarith
  · rw [div_le_iff₀ hw']
    linarith

/-! ### Soundness -/

/-- A minimum-weight preimage of the syndrome `M u` has weight `distToKer M u`. -/
theorem css_exists_min {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Fin n → ZMod 2) :
    ∃ x : Fin n → ZMod 2, M *ᵥ x = M *ᵥ u ∧ hw x = distToKer M u := by
  have hne : {r | ∃ y : Fin n → ZMod 2, M *ᵥ y = 0 ∧ hw (u - y) = r}.Nonempty :=
    ⟨hw (u - 0), 0, M.mulVec_zero, rfl⟩
  obtain ⟨y, hy, hyr⟩ := Nat.sInf_mem hne
  refine ⟨u - y, ?_, hyr⟩
  rw [Matrix.mulVec_sub, hy, sub_zero]

/-- Normalized soundness with `m ≥ c_m n` bounds the distance to the kernel by
`|M u| / (ρ c_m)`. -/
theorem css_dist_le_of_normSound {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ cm : ℝ)
    (hρ : 0 < ρ) (hcm : 0 < cm) (hn : 0 < n) (hm : cm * n ≤ m) (hM : NormSound M ρ)
    (u : Fin n → ZMod 2) :
    (distToKer M u : ℝ) ≤ (hw (M *ᵥ u) : ℝ) / (ρ * cm) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have h := hM u
  rw [div_le_div_iff₀ hn' hm'] at h
  rw [le_div_iff₀ (by positivity)]
  have key : (distToKer M u : ℝ) * (ρ * cm) * n ≤ hw (M *ᵥ u) * n := by
    calc (distToKer M u : ℝ) * (ρ * cm) * n = ρ * distToKer M u * (cm * n) := by ring
      _ ≤ ρ * distToKer M u * m := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := h
  exact le_of_mul_le_mul_right key hn'

/-- **Proposition 2.1**, soundness, general form: if `min(m_X, m_Z) ≥ c_m n` and both check matrices
satisfy the normalized soundness inequality with constant `ρ`, then (Q3) holds with `s = ρ c_m`. -/
theorem prop_2_1_sound_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (ρ cm : ℝ) (hρ : 0 < ρ)
    (hcm : 0 < cm) (hn : 0 < n) (hmX : cm * n ≤ mX) (hmZ : cm * n ≤ mZ) (hX : NormSound C.HX ρ)
    (hZ : NormSound C.HZ ρ) :
    C.Sound (ρ * cm) := by
  intro x₀ z₀
  obtain ⟨x, hx, hxw⟩ := css_exists_min C.HZ x₀
  obtain ⟨z, hz, hzw⟩ := css_exists_min C.HX z₀
  refine ⟨x, z, hx, hz, ?_⟩
  have bx := css_dist_le_of_normSound C.HZ ρ cm hρ hcm hn hmZ hZ x₀
  have bz := css_dist_le_of_normSound C.HX ρ cm hρ hcm hn hmX hX z₀
  rw [← hxw] at bx
  rw [← hzw] at bz
  have hp : (pauliWt x z : ℝ) ≤ hw x + hw z := by exact_mod_cast css_pauliWt_le x z
  push_cast
  rw [add_div]
  linarith

/-- **Proposition 2.1**, soundness: under (Q1)–(Q2), `d ≥ 2`, no zero rows and the normalized
soundness inequality for both check matrices, (Q3) holds with `s = ρ R₀ / w`. -/
theorem prop_2_1_sound_rate_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (w Δ : ℕ) (R₀ ρ : ℝ)
    (hw : 0 < w) (hR₀ : 0 < R₀) (hρ : 0 < ρ) (hn : 0 < n) (hrow : C.RowWtLe w)
    (hinc : C.IncidenceLe Δ) (hk : R₀ * n ≤ C.k) (hd : C.DistAtLeast 2) (hz : C.NoZeroRows)
    (hX : NormSound C.HX ρ) (hZ : NormSound C.HZ ρ) :
    C.Sound (ρ * R₀ / w) := by
  obtain ⟨hmX, hmZ, -⟩ := prop_2_1_counts_proof C w Δ R₀ hw hrow hinc hk hd hz
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [mul_div_assoc]
  refine prop_2_1_sound_proof C ρ (R₀ / w) hρ (div_pos hR₀ hw') hn ?_ ?_ hX hZ
  · rw [div_mul_eq_mul_div]
    exact hmX
  · rw [div_mul_eq_mul_div]
    exact hmZ

end PassiveMemory
