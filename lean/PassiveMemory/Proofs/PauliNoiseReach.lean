-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.ReachDecoder
public import PassiveMemory.Proofs.BarrierCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pre-storage Pauli noise is corrected by the reachability decoder

Let `Π₀` be the code space projector of a Pauli stabilizer code with qubit incidence at most `Δ`, and
let `K` be an operator in the span of the Pauli strings of weight at most `λ n / (2Δ)`.

* A Pauli string `F` of weight `w` maps the code space into the sector of its syndrome, whose energy
  is at most `w Δ ≤ λ n / 2`; hence `P K Π₀ = K Π₀` for `P = 1{H₀ ≤ λ n / 2}`, and the noisy code
  states lie in `ran P`.
* Such a string is reached from the identity one qubit at a time with all energies at most
  `w Δ ≤ E_*`. So its syndrome `j` is reachable, every unreachable sector `l` has `Π_l K Π₀ = 0`, and
  `E_j† F` is a reachable string of zero syndrome. The barrier puts it in the stabilizer group, so it
  acts on the code space by a scalar. By linearity, `Π₀ E_j† Π_j K Π₀ = φ(j) Π₀` for every `j`.
* Consequently the decoder returns `(Σ_{j reachable} |φ(j)|²) τ` on `K τ K†`. Inserting
  `Σ_j Π_j = 1` and `Π_j = (Π_j E_j Π₀)(Π₀ E_j† Π_j)` for reachable `j` gives
  `Π₀ K† K Π₀ = (Σ_{j reachable} |φ(j)|²) Π₀`, and the normalization `Σ_a K_a† K_a = 1` makes the
  total weight act as the identity on the code space.
-/

public section
namespace PassiveMemory

open ContinuousLinearMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The energy budget: a weight of at most `λ n / (2Δ)` times the incidence `Δ` is at most
`λ n / 2`, with `λ = b / 32`. -/
theorem h14_budget {b : ℝ} (hb : 0 < b) (N w Δ : ℕ) (hw : (w : ℝ) ≤ b / 32 * N / (2 * Δ)) :
    ((w * Δ : ℕ) : ℝ) ≤ b / 32 / 2 * N := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp only [mul_zero, Nat.cast_zero]
    positivity
  · have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    have hΔne : (Δ : ℝ) ≠ 0 := hΔ'.ne'
    push_cast
    calc (w : ℝ) * Δ ≤ b / 32 * N / (2 * Δ) * Δ := mul_le_mul_of_nonneg_right hw hΔ'.le
      _ = b / 32 / 2 * N := by field_simp

variable {n m : ℕ}
local notation "Bits" => Fin n → ZMod 2
local notation "Op" => Qubits n →L[ℂ] Qubits n
local notation "Syn" => Fin m → ZMod 2

theorem h14_zero_smul (X : Op) : (0 : ℂ) • X = 0 := zero_smul ℂ X

theorem h14_add_smul (a b : ℂ) (X : Op) : (a + b) • X = a • X + b • X := add_smul a b X

theorem h14_sum_smul {α : Type*} (s : Finset α) (f : α → ℂ) (X : Op) :
    (∑ i ∈ s, f i) • X = ∑ i ∈ s, f i • X := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, h14_zero_smul]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h14_add_smul, ih]

theorem h14_star_smul (c : ℂ) (X : Op) : star (c • X) = star c • star X := star_smul c X

/-- A Pauli string vanishes off its support. -/
theorem h14_supp (x z : Bits) :
    ∀ i, i ∉ (Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0) → x i = 0 ∧ z i = 0 := by
  intro i hi
  simpa [Finset.mem_filter, not_or] using hi

section Code

variable (S : StabCode n m)

/-- A Pauli string whose weight times the incidence is at most `E_*` is reached below `E_*`, by
switching on its qubits one at a time. -/
theorem h14_reach (Δ : ℕ) (hinc : S.IncidenceLe Δ) {Estar : ℕ} (x z : Bits)
    (hE : pauliWt x z * Δ ≤ Estar) : S.Reach Estar x z := by
  have h := h11_reach_add S Δ (pauliWt x z) hinc (Estar := Estar) StabCode.Reach.id 0
    (by rw [h11_hw_zero, zero_add]; exact hE)
    (Sq := Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0) le_rfl (h14_supp x z)
    (xH := 0) (zH := 0) (fun _ _ => ⟨rfl, rfl⟩) (zero_add _).symm
  simpa using h

/-! ### The noisy code states have low energy -/

/-- A Pauli string of low syndrome weight maps the code space into the low-energy subspace. -/
theorem h14_pauli_low (t : ℝ) (x z : Bits) (ht : (hw (S.syn x z) : ℝ) ≤ t) :
    specProj S.ham t * (pauli x z * S.sector 0) = pauli x z * S.sector 0 := by
  rw [ss_pauli_sector, zero_add, ← mul_assoc, ss_specProj_sector, ite_eq_left ht]

/-- The same holds for every operator in the span of such Pauli strings. -/
theorem h14_span_low (t : ℝ) {W : Set Op} {K : Op} (hK : K ∈ Submodule.span ℂ W)
    (hW : ∀ Q ∈ W, ∃ x z : Bits, Q = pauli x z ∧ (hw (S.syn x z) : ℝ) ≤ t) :
    specProj S.ham t * (K * S.sector 0) = K * S.sector 0 := by
  induction hK using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨x, z, rfl, h⟩ := hW Q hQ
    exact h14_pauli_low S t x z h
  | zero => rw [zero_mul, mul_zero]
  | add A B _ _ hA hB => rw [add_mul, mul_add, hA, hB]
  | smul c A _ hA => rw [smul_mul_assoc, mul_smul_comm, hA]

/-- Operators mapping the code space into `ran P` keep `K τ K†` inside `ran P`. -/
theorem h14_first (t : ℝ) {ι : Type*} [Fintype ι] (Kr : ι → Op)
    (hlow : ∀ a, specProj S.ham t * (Kr a * S.sector 0) = Kr a * S.sector 0) (τ : Op)
    (hτ : S.sector 0 * τ * S.sector 0 = τ) :
    specProj S.ham t * (∑ a, Kr a * τ * star (Kr a)) * specProj S.ham t =
      ∑ a, Kr a * τ * star (Kr a) := by
  have hP : star (S.sector 0) = S.sector 0 := (ss_sector_selfAdjoint S 0).star_eq
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hr : star (Kr a * S.sector 0) * specProj S.ham t = star (Kr a * S.sector 0) := by
    have h := congrArg star (hlow a)
    rwa [star_mul, (specProj_selfAdjoint S.ham t).star_eq] at h
  calc _ = specProj S.ham t * (Kr a * S.sector 0) * τ *
        (star (Kr a * S.sector 0) * specProj S.ham t) := by
        conv_lhs => rw [← hτ]
        simp only [star_mul, hP, mul_assoc]
    _ = Kr a * S.sector 0 * τ * star (Kr a * S.sector 0) := by rw [hr, hlow a]
    _ = _ := by
        conv_rhs => rw [← hτ]
        simp only [star_mul, hP, mul_assoc]

/-! ### The correction acts by scalars on the code space -/

/-- A Pauli string maps the code space into the sector of its syndrome only. -/
theorem h14_block_ne (x z : Bits) (j : Syn) (hj : j ≠ S.syn x z) :
    S.sector j * pauli x z * S.sector 0 = 0 := by
  rw [mul_assoc, ss_pauli_sector, zero_add, ← mul_assoc, ss_sector_orth S j _ hj, zero_mul]

/-- A reachable Pauli string has no component in an unreachable sector. -/
theorem h14_unreach (Estar : ℕ) (x z : Bits) (hr : S.Reach Estar x z) (j : Syn)
    (hj : ¬ S.Reachable Estar j) : S.sector j * pauli x z * S.sector 0 = 0 :=
  h14_block_ne S x z j fun h => hj ⟨x, z, hr, h.symm⟩

/-- For a reachable Pauli string `F` and every pattern `j`, `Π₀ E_j† Π_j F Π₀` is a multiple
of `Π₀`: it vanishes unless `j` is the syndrome of `F`, and then `E_j† F` is a reachable string
of zero syndrome, which the barrier puts in the stabilizer group. -/
theorem h14_scalar {Estar : ℕ} (hbar : S.BarrierGt Estar) (Rp : S.ReachReps Estar) (x z : Bits)
    (hr : S.Reach Estar x z) (j : Syn) :
    ∃ c : ℂ, S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * pauli x z *
      S.sector 0 = c • S.sector 0 := by
  by_cases hj : j = S.syn x z
  · have hjr : S.Reachable Estar j := ⟨x, z, hr, hj.symm⟩
    have hs := Rp.rep_syn j hjr
    have hu := h11_reach_unique S (Rp.rep_reach j hjr) hr (hs.trans hj)
    have hsu : S.syn ((Rp.rep j).1 + x) ((Rp.rep j).2 + z) = 0 := by
      rw [ss_syn_add, hs, hj, qb_add_self]
    obtain ⟨c, hc, -⟩ := h11_stab_scalar S hsu (hbar _ _ hu hsu)
    obtain ⟨s, hs3⟩ := h11_triple (Rp.rep j).1 (Rp.rep j).2 x z 0 0
    simp only [add_zero, qb_pauli_zero_zero, mul_one] at hs3
    refine ⟨s * c, ?_⟩
    calc S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * pauli x z * S.sector 0
        = S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) *
            (S.sector j * pauli x z * S.sector 0) := by simp only [mul_assoc]
      _ = S.sector 0 * ((star (pauli (Rp.rep j).1 (Rp.rep j).2) * pauli x z) * S.sector 0) := by
          rw [h11_K_eq S j x z hj.symm]
          simp only [mul_assoc]
      _ = (s * c) • S.sector 0 := by
          rw [hs3, smul_mul_assoc, hc, smul_smul, mul_smul_comm, ss_sector_idem]
  · refine ⟨0, ?_⟩
    calc S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * pauli x z * S.sector 0
        = S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) *
            (S.sector j * pauli x z * S.sector 0) := by simp only [mul_assoc]
      _ = 0 := by rw [h14_block_ne S x z j hj, mul_zero]
      _ = (0 : ℂ) • S.sector 0 := (h14_zero_smul _).symm

/-- In the span of reachable Pauli strings, unreachable sectors receive nothing from the code
space. -/
theorem h14_span_unreach {Estar : ℕ} {W : Set Op} {K : Op} (hK : K ∈ Submodule.span ℂ W)
    (hW : ∀ Q ∈ W, ∃ x z : Bits, Q = pauli x z ∧ S.Reach Estar x z) (j : Syn)
    (hj : ¬ S.Reachable Estar j) : S.sector j * K * S.sector 0 = 0 := by
  induction hK using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨x, z, rfl, h⟩ := hW Q hQ
    exact h14_unreach S Estar x z h j hj
  | zero => rw [mul_zero, zero_mul]
  | add A B _ _ hA hB => rw [mul_add, add_mul, hA, hB, add_zero]
  | smul c A _ hA => rw [mul_smul_comm, smul_mul_assoc, hA, smul_zero]

/-- The scalar action extends by linearity to the span of reachable Pauli strings. -/
theorem h14_span_scalar {Estar : ℕ} (hbar : S.BarrierGt Estar) (Rp : S.ReachReps Estar)
    {W : Set Op} {K : Op} (hK : K ∈ Submodule.span ℂ W)
    (hW : ∀ Q ∈ W, ∃ x z : Bits, Q = pauli x z ∧ S.Reach Estar x z) :
    ∃ φ : Syn → ℂ, ∀ j, S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * K *
      S.sector 0 = φ j • S.sector 0 := by
  induction hK using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨x, z, rfl, h⟩ := hW Q hQ
    choose φ hφ using h14_scalar S hbar Rp x z h
    exact ⟨φ, hφ⟩
  | zero => exact ⟨0, fun j => by rw [mul_zero, zero_mul, Pi.zero_apply, h14_zero_smul]⟩
  | add A B _ _ hA hB =>
    obtain ⟨φ, hφ⟩ := hA
    obtain ⟨ψ, hψ⟩ := hB
    exact ⟨φ + ψ, fun j => by rw [mul_add, add_mul, hφ j, hψ j, Pi.add_apply, h14_add_smul]⟩
  | smul c A _ hA =>
    obtain ⟨φ, hφ⟩ := hA
    exact ⟨c • φ, fun j => by
      rw [mul_smul_comm, smul_mul_assoc, hφ j, Pi.smul_apply, smul_smul, smul_eq_mul]⟩

/-! ### The decoder inverts the noise -/

open Classical in
/-- The reachability decoder, term by term. -/
theorem h14_dec_apply {Estar : ℕ} (Rp : S.ReachReps Estar) (τ₀ X : Op) :
    S.reachDec Estar Rp τ₀ X = ∑ j, if S.Reachable Estar j then
      (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j) * X *
        star (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j)
      else tr (S.sector j * X) • τ₀ := by
  unfold StabCode.reachDec
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact h10_sandwich_apply _ _ X
  · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, h10_replaceChan_apply]

/-- If `L K Π₀ = c Π₀`, then `L K τ K† L† = |c|² τ` for every `τ` on the code space. -/
theorem h14_conj_scalar (L K : Op) (c : ℂ) (h : L * K * S.sector 0 = c • S.sector 0) (τ : Op)
    (hτ : S.sector 0 * τ * S.sector 0 = τ) :
    L * (K * τ * star K) * star L = (star c * c) • τ := by
  have hP : star (S.sector 0) = S.sector 0 := (ss_sector_selfAdjoint S 0).star_eq
  calc L * (K * τ * star K) * star L
      = (L * K * S.sector 0) * τ * star (L * K * S.sector 0) := by
        conv_lhs => rw [← hτ]
        simp only [star_mul, hP, mul_assoc]
    _ = (c • S.sector 0) * τ * star (c • S.sector 0) := by rw [h]
    _ = (star c * c) • τ := by
        rw [h14_star_smul, hP, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hτ, smul_smul,
          mul_comm c]

open Classical in
/-- The decoder applied to `K τ K†` returns `(Σ_{j reachable} |φ(j)|²) τ`. -/
theorem h14_dec_term {Estar : ℕ} (Rp : S.ReachReps Estar) (τ₀ K : Op) (φ : Syn → ℂ)
    (hφ : ∀ j, S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * K *
      S.sector 0 = φ j • S.sector 0)
    (hu : ∀ j, ¬ S.Reachable Estar j → S.sector j * K * S.sector 0 = 0)
    (τ : Op) (hτ : S.sector 0 * τ * S.sector 0 = τ) :
    S.reachDec Estar Rp τ₀ (K * τ * star K) =
      (∑ j, if S.Reachable Estar j then star (φ j) * φ j else 0) • τ := by
  rw [h14_dec_apply, h14_sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · exact h14_conj_scalar S _ K (φ j) (hφ j) τ hτ
  · have h0 : S.sector j * (K * τ * star K) = 0 := by
      rw [show S.sector j * (K * τ * star K) =
          (S.sector j * K * S.sector 0) * (τ * S.sector 0 * star K) by
        conv_lhs => rw [← hτ]
        simp only [mul_assoc], hu j hj, zero_mul]
    rw [h0, h10_tr_zero, h14_zero_smul, h14_zero_smul]

open Classical in
/-- Inserting `Σ_j Π_j = 1` gives `Π₀ K† K Π₀ = (Σ_{j reachable} |φ(j)|²) Π₀`. -/
theorem h14_norm_term {Estar : ℕ} (Rp : S.ReachReps Estar) (K : Op) (φ : Syn → ℂ)
    (hφ : ∀ j, S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * K *
      S.sector 0 = φ j • S.sector 0)
    (hu : ∀ j, ¬ S.Reachable Estar j → S.sector j * K * S.sector 0 = 0) :
    S.sector 0 * (star K * K) * S.sector 0 =
      (∑ j, if S.Reachable Estar j then star (φ j) * φ j else 0) • S.sector 0 := by
  have hP : star (S.sector 0) = S.sector 0 := (ss_sector_selfAdjoint S 0).star_eq
  have h1 : star K * K = ∑ j, star K * S.sector j * K := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ss_sector_sum, mul_one]
  rw [h1, Finset.mul_sum, Finset.sum_mul, h14_sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hPj : star (S.sector j) = S.sector j := (ss_sector_selfAdjoint S j).star_eq
  split_ifs with hj
  · have hsq := h10_reach_sq S Estar Rp j hj
    calc S.sector 0 * (star K * S.sector j * K) * S.sector 0
        = S.sector 0 * (star K * (S.sector j * pauli (Rp.rep j).1 (Rp.rep j).2 * S.sector 0 *
            (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j)) * K) *
            S.sector 0 := by rw [hsq]
      _ = star (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * K *
            S.sector 0) * (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j *
            K * S.sector 0) := by
          simp only [star_mul, star_star, hP, hPj, mul_assoc]
      _ = star (φ j • S.sector 0) * (φ j • S.sector 0) := by rw [hφ j]
      _ = (star (φ j) * φ j) • S.sector 0 := by
          rw [h14_star_smul, hP, smul_mul_assoc, mul_smul_comm, smul_smul, ss_sector_idem]
  · calc S.sector 0 * (star K * S.sector j * K) * S.sector 0
        = star (S.sector j * K * S.sector 0) * (S.sector j * K * S.sector 0) := by
          conv_lhs => rw [← ss_sector_idem S j]
          simp only [star_mul, hP, hPj, mul_assoc]
      _ = 0 := by rw [hu j hj, mul_zero]
      _ = (0 : ℂ) • S.sector 0 := (h14_zero_smul _).symm

open Classical in
/-- The decoder inverts the noise on the code space. -/
theorem h14_second {Estar : ℕ} (Rp : S.ReachReps Estar) (τ₀ : Op) {ι : Type*} [Fintype ι]
    (Kr : ι → Op) (φ : ι → Syn → ℂ)
    (hφ : ∀ a j, S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * Kr a *
      S.sector 0 = φ a j • S.sector 0)
    (hu : ∀ a j, ¬ S.Reachable Estar j → S.sector j * Kr a * S.sector 0 = 0)
    (hsum : ∑ a, star (Kr a) * Kr a = 1) (τ : Op) (hτ : S.sector 0 * τ * S.sector 0 = τ) :
    S.reachDec Estar Rp τ₀ (∑ a, Kr a * τ * star (Kr a)) = τ := by
  have hP : (∑ a, ∑ j, if S.Reachable Estar j then star (φ a j) * φ a j else 0) • S.sector 0 =
      S.sector 0 := by
    have h := congrArg (fun X => S.sector 0 * X * S.sector 0) hsum
    simp only [Finset.mul_sum, Finset.sum_mul, mul_one, ss_sector_idem] at h
    rw [h14_sum_smul]
    refine (Finset.sum_congr rfl (fun a _ => ?_)).trans h
    exact (h14_norm_term S Rp (Kr a) (φ a) (hφ a) (hu a)).symm
  calc S.reachDec Estar Rp τ₀ (∑ a, Kr a * τ * star (Kr a))
      = ∑ a, (∑ j, if S.Reachable Estar j then star (φ a j) * φ a j else 0) • τ := by
        rw [map_sum]
        exact Finset.sum_congr rfl
          (fun a _ => h14_dec_term S Rp τ₀ (Kr a) (φ a) (hφ a) (hu a) τ hτ)
    _ = ((∑ a, ∑ j, if S.Reachable Estar j then star (φ a j) * φ a j else 0) • S.sector 0) * τ *
          S.sector 0 := by
        rw [← h14_sum_smul, smul_mul_assoc, smul_mul_assoc, hτ]
    _ = τ := by rw [hP, hτ]

end Code

/-- **Theorem 1.4**, pre-storage Pauli noise for the reachability decoder. -/
theorem thm_1_4_pauli_noise_proof {n m : ℕ} (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (b : ℝ) (hb : 0 < b) (Estar : ℕ) (hlow : b / 32 / 2 * n ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n) {ι : Type*} [Fintype ι]
    (Kr : ι → Qubits n →L[ℂ] Qubits n)
    (hKr : ∀ a, Kr a ∈ Submodule.span ℂ {P : Qubits n →L[ℂ] Qubits n |
      ∃ x z : Fin n → ZMod 2, P = pauli x z ∧ (pauliWt x z : ℝ) ≤ b / 32 * n / (2 * Δ)})
    (hsum : ∑ a, star (Kr a) * Kr a = 1) (τ : Qubits n →L[ℂ] Qubits n)
    (hτ : S.sector 0 * τ * S.sector 0 = τ) :
    specProj S.ham (b / 32 / 2 * n) * (∑ a, Kr a * τ * star (Kr a)) *
        specProj S.ham (b / 32 / 2 * n) = ∑ a, Kr a * τ * star (Kr a) ∧
      S.reachDec Estar Rp τ₀ (∑ a, Kr a * τ * star (Kr a)) = τ := by
  have hE : ∀ x z : Fin n → ZMod 2, (pauliWt x z : ℝ) ≤ b / 32 * n / (2 * Δ) →
      ((pauliWt x z * Δ : ℕ) : ℝ) ≤ b / 32 / 2 * n := fun x z hw => h14_budget hb n _ Δ hw
  have hR : ∀ x z : Fin n → ZMod 2, (pauliWt x z : ℝ) ≤ b / 32 * n / (2 * Δ) →
      S.Reach Estar x z := fun x z hw =>
    h14_reach S Δ hinc x z (by exact_mod_cast (hE x z hw).trans hlow)
  have hlowK : ∀ a, specProj S.ham (b / 32 / 2 * n) * (Kr a * S.sector 0) =
      Kr a * S.sector 0 := fun a =>
    h14_span_low S _ (hKr a) (fun Q hQ => by
      obtain ⟨x, z, rfl, hw⟩ := hQ
      exact ⟨x, z, rfl, (Nat.cast_le.mpr (ss_hw_syn_le S Δ hinc x z)).trans (hE x z hw)⟩)
  have hφ : ∀ a, ∃ φ : (Fin m → ZMod 2) → ℂ, ∀ j,
      S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j * Kr a * S.sector 0 =
        φ j • S.sector 0 := fun a =>
    h14_span_scalar S hbar Rp (hKr a) (fun Q hQ => by
      obtain ⟨x, z, rfl, hw⟩ := hQ
      exact ⟨x, z, rfl, hR x z hw⟩)
  choose φ hφ using hφ
  have hu : ∀ a j, ¬ S.Reachable Estar j → S.sector j * Kr a * S.sector 0 = 0 := fun a j hj =>
    h14_span_unreach S (hKr a) (fun Q hQ => by
      obtain ⟨x, z, rfl, hw⟩ := hQ
      exact ⟨x, z, rfl, hR x z hw⟩) j hj
  exact ⟨h14_first S _ Kr hlowK τ hτ, h14_second S Rp τ₀ Kr φ hφ hu hsum τ hτ⟩

end PassiveMemory
