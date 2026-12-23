-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.DecoderCommutator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pre-storage Pauli noise is corrected exactly

Let `Π` be the code projection and let `K` be an operator in the span of the Pauli strings of
weight at most `n min{λ/(2Δ), d₀/3}`.

* A Pauli string of weight `w` violates at most `w Δ` checks, so `K Π = P K Π` with
  `P = 1{H₀ ≤ λ n / 2}`; hence the noisy code states lie in `ran P`.
* For every feasible syndrome `j`, `Π E_j† K Π = φ(j) Π` with a scalar `φ(j)`: for a Pauli string
  `F`, either `j` is not the syndrome of `F` and the syndrome blocks are orthogonal, or `E_j† F` has
  zero syndrome and weight at most `2 wt(F) < d₀ n`, so it fixes every codeword.
* Consequently the decoder returns `(Σ_j |φ(j)|²) τ` on `K τ K†`, and inserting
  `Σ_j E_j Π E_j† = 1` gives `Π K† K Π = (Σ_j |φ(j)|²) Π`; the normalization `Σ_a K_a† K_a = 1`
  makes the total weight act as the identity on the code space.
-/

public section
namespace PassiveMemory

open Matrix ContinuousLinearMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The energy budget: weight times incidence stays below half the energy gap. -/
theorem h5_energy_budget {s d₀ : ℝ} (hs : 0 < s) (hd₀ : 0 < d₀) (N w Δ : ℕ)
    (hw : (w : ℝ) ≤ N * min (s * d₀ / 80 / (2 * Δ)) (d₀ / 3)) :
    ((w * Δ : ℕ) : ℝ) ≤ s * d₀ / 80 / 2 * N := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp only [mul_zero, Nat.cast_zero]
    positivity
  · have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    have hΔne : (Δ : ℝ) ≠ 0 := hΔ'.ne'
    have h1 : (w : ℝ) ≤ N * (s * d₀ / 80 / (2 * Δ)) :=
      hw.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
    push_cast
    calc (w : ℝ) * Δ ≤ N * (s * d₀ / 80 / (2 * Δ)) * Δ := mul_le_mul_of_nonneg_right h1 hΔ'.le
      _ = s * d₀ / 80 / 2 * N := by field_simp

variable {n mX mZ : ℕ}
local notation "Bits" => Fin n → ZMod 2
local notation "Op" => Qubits n →L[ℂ] Qubits n
local notation "Syn" => Syndrome mX mZ

theorem h5_wt_le_n (x z : Bits) : pauliWt x z ≤ n := by
  unfold pauliWt
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem h5_wt_zero {x z : Bits} (h : pauliWt x z = 0) : x = 0 ∧ z = 0 := by
  unfold pauliWt at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have hi (i : Fin n) : x i = 0 ∧ z i = 0 := by
    have := h (Finset.mem_univ i)
    simpa [not_or] using this
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩

theorem h5_sandwich (L M X : Op) : sandwich L M X = L * X * star M := by
  ext v : 1
  rfl

theorem h5_zero_smul (X : Op) : (0 : ℂ) • X = 0 := zero_smul ℂ X

theorem h5_add_smul (a b : ℂ) (X : Op) : (a + b) • X = a • X + b • X := add_smul a b X

theorem h5_sum_smul {α : Type*} (s : Finset α) (f : α → ℂ) (X : Op) :
    (∑ i ∈ s, f i) • X = ∑ i ∈ s, f i • X := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, h5_zero_smul]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h5_add_smul, ih]

theorem h5_star_smul (c : ℂ) (X : Op) : star (c • X) = star c • star X := star_smul c X

section Code
variable (C : CSSCode n mX mZ)
local notation "P" => C.codeProj

/-- A Pauli string violates at most its weight times the incidence bound many checks. -/
theorem h5_energy_le (Δ : ℕ) (hinc : C.IncidenceLe Δ) (x z : Bits) :
    hw (C.HZ *ᵥ x) + hw (C.HX *ᵥ z) ≤ pauliWt x z * Δ := by
  have h := dec_energy_shift C Δ hinc 0 (Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0) x z
    (fun i hi => by simpa using hi)
  rw [add_zero, show dec_energyWt (0 : Syn) = 0 by simp [dec_energyWt, hw], zero_add] at h
  exact h

/-- A low-weight Pauli string maps the code space into the low-energy subspace. -/
theorem h5_pauli_low (Δ : ℕ) (hinc : C.IncidenceLe Δ) (t : ℝ) (x z : Bits)
    (hxz : ((pauliWt x z * Δ : ℕ) : ℝ) ≤ t) :
    specProj (checkHam C) t * (pauli x z * P) = pauli x z * P := by
  ext v : 1
  have hv := dec_codeword C v
  change specProj (checkHam C) t (pauli x z (P v)) = pauli x z (P v)
  rw [dec_cut C (P v) hv.1 hv.2 x z t,
    ite_eq_left ((Nat.cast_le.mpr (h5_energy_le C Δ hinc x z)).trans hxz)]

/-- The same holds for every operator in the span of such Pauli strings. -/
theorem h5_span_low (Δ : ℕ) (hinc : C.IncidenceLe Δ) (t : ℝ) {S : Set Op} {K : Op}
    (hK : K ∈ Submodule.span ℂ S)
    (hS : ∀ Q ∈ S, ∃ x z : Bits, Q = pauli x z ∧ ((pauliWt x z * Δ : ℕ) : ℝ) ≤ t) :
    specProj (checkHam C) t * (K * P) = K * P := by
  induction hK using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨x, z, rfl, h⟩ := hS Q hQ
    exact h5_pauli_low C Δ hinc t x z h
  | zero => rw [zero_mul, mul_zero]
  | add A B _ _ hA hB => rw [add_mul, mul_add, hA, hB]
  | smul c A _ hA => rw [smul_mul_assoc, mul_smul_comm, hA]

/-- Operators mapping the code space into `ran Q` keep `K τ K†` inside `ran Q`. -/
theorem h5_first (t : ℝ) {ι : Type*} [Fintype ι] (Kr : ι → Op)
    (hlow : ∀ a, specProj (checkHam C) t * (Kr a * P) = Kr a * P) (τ : Op)
    (hτ : P * τ * P = τ) :
    specProj (checkHam C) t * (∑ a, Kr a * τ * star (Kr a)) * specProj (checkHam C) t =
      ∑ a, Kr a * τ * star (Kr a) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hr : star (Kr a * P) * specProj (checkHam C) t = star (Kr a * P) := by
    have h := congrArg star (hlow a)
    rwa [star_mul, (specProj_selfAdjoint (checkHam C) t).star_eq] at h
  calc _ = specProj (checkHam C) t * (Kr a * P) * τ *
        (star (Kr a * P) * specProj (checkHam C) t) := by
        conv_lhs => rw [← hτ]
        simp only [star_mul, dec_proj_star, mul_assoc]
    _ = Kr a * P * τ * star (Kr a * P) := by rw [hr, hlow a]
    _ = _ := by
        conv_rhs => rw [← hτ]
        simp only [star_mul, dec_proj_star, mul_assoc]

/-- A zero-syndrome Pauli string of weight at most `2 n d₀ / 3` fixes every codeword. -/
theorem h5_small_trivial {d₀ : ℝ} (hd₀ : 0 < d₀) (hdist : C.DistAtLeast (d₀ * n)) (x z : Bits)
    (hsyn : C.syndrome x z = 0) (hwt : (pauliWt x z : ℝ) ≤ 2 * (n * (d₀ / 3))) :
    pauli x z * P = P := by
  rcases Nat.eq_zero_or_pos (pauliWt x z) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ := h5_wt_zero h0
    rw [qb_pauli_zero_zero, one_mul]
  · have hn : (0 : ℝ) < n := by exact_mod_cast hpos.trans_le (h5_wt_le_n x z)
    exact dec_small_trivial C hdist x z hsyn (by nlinarith [mul_pos hd₀ hn])

variable (E : C.MinWeightReps)

/-- On the code space, a correction followed by a low-weight Pauli string acts as a scalar. -/
theorem h5_pauli_scalar {d₀ : ℝ} (hd₀ : 0 < d₀) (hdist : C.DistAtLeast (d₀ * n)) (x z : Bits)
    (hwt : (pauliWt x z : ℝ) ≤ n * (d₀ / 3)) (j : Syn) :
    ∃ c : ℂ, j ∈ C.feasible → P * star (pauli (E.rep j).1 (E.rep j).2) * pauli x z * P = c • P := by
  by_cases hj : j ∈ C.feasible
  swap
  · exact ⟨0, fun h => (hj h).elim⟩
  by_cases he : j = C.syndrome x z
  · have hsyn : C.syndrome ((E.rep j).1 + x) ((E.rep j).2 + z) = 0 := by
      rw [dec_syndrome_eq, E.rep_syndrome j hj]
      exact he
    have hmin := E.rep_min j hj x z he.symm
    have hsum : (pauliWt ((E.rep j).1 + x) ((E.rep j).2 + z) : ℝ) ≤ pauliWt x z + pauliWt x z := by
      exact_mod_cast (dec_wt_add (E.rep j).1 (E.rep j).2 x z).trans (Nat.add_le_add_right hmin _)
    have ht := h5_small_trivial C hd₀ hdist _ _ hsyn (by linarith)
    refine ⟨dec_sign ((E.rep j).2 ⬝ᵥ (E.rep j).1) * dec_sign ((E.rep j).2 ⬝ᵥ x), fun _ => ?_⟩
    rw [mul_assoc C.codeProj, dec_star_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, ht,
      dec_proj_idem]
  · refine ⟨0, fun _ => ?_⟩
    ext v : 1
    have hv := dec_codeword C v
    have hb := dec_block_cut C (P v) hv.1 hv.2 (E.rep j).1 (E.rep j).2 x z
    rw [E.rep_syndrome j hj, ite_eq_right he] at hb
    rw [h5_zero_smul, _root_.zero_apply]
    exact hb

/-- The scalar action extends by linearity to the span of low-weight Pauli strings. -/
theorem h5_span_scalar {d₀ : ℝ} (hd₀ : 0 < d₀) (hdist : C.DistAtLeast (d₀ * n)) {S : Set Op}
    {K : Op} (hK : K ∈ Submodule.span ℂ S)
    (hS : ∀ Q ∈ S, ∃ x z : Bits, Q = pauli x z ∧ (pauliWt x z : ℝ) ≤ n * (d₀ / 3)) :
    ∃ φ : Syn → ℂ, ∀ j ∈ C.feasible,
      P * star (pauli (E.rep j).1 (E.rep j).2) * K * P = φ j • P := by
  induction hK using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨x, z, rfl, h⟩ := hS Q hQ
    choose φ hφ using h5_pauli_scalar C E hd₀ hdist x z h
    exact ⟨φ, hφ⟩
  | zero => exact ⟨0, fun j _ => by rw [mul_zero, zero_mul, Pi.zero_apply, h5_zero_smul]⟩
  | add A B _ _ hA hB =>
    obtain ⟨φ, hφ⟩ := hA
    obtain ⟨ψ, hψ⟩ := hB
    exact ⟨φ + ψ, fun j hj => by rw [mul_add, add_mul, hφ j hj, hψ j hj, Pi.add_apply, h5_add_smul]⟩
  | smul c A _ hA =>
    obtain ⟨φ, hφ⟩ := hA
    exact ⟨c • φ, fun j hj => by
      rw [mul_smul_comm, smul_mul_assoc, hφ j hj, Pi.smul_apply, smul_smul, smul_eq_mul]⟩

/-- The decoder applied to `K τ K†` returns `(Σ_j |φ(j)|²) τ`. -/
theorem h5_dec_term (K : Op) (φ : Syn → ℂ)
    (hφ : ∀ j ∈ C.feasible, P * star (pauli (E.rep j).1 (E.rep j).2) * K * P = φ j • P)
    (τ : Op) (hτ : P * τ * P = τ) :
    C.decChan E (K * τ * star K) = (∑ j ∈ C.feasible, star (φ j) * φ j) • τ := by
  unfold CSSCode.decChan
  rw [LinearMap.sum_apply, h5_sum_smul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h5_sandwich]
  calc _ = (P * star (pauli (E.rep j).1 (E.rep j).2) * K * P) * τ *
        star (P * star (pauli (E.rep j).1 (E.rep j).2) * K * P) := by
        conv_lhs => rw [← hτ]
        simp only [star_mul, star_star, dec_proj_star, mul_assoc]
    _ = _ := by
        rw [hφ j hj, h5_star_smul, dec_proj_star, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hτ,
          smul_smul, mul_comm (φ j)]

/-- Inserting `Σ_j E_j Π E_j† = 1` gives `Π K† K Π = (Σ_j |φ(j)|²) Π`. -/
theorem h5_norm_term (K : Op) (φ : Syn → ℂ)
    (hφ : ∀ j ∈ C.feasible, P * star (pauli (E.rep j).1 (E.rep j).2) * K * P = φ j • P) :
    P * (star K * K) * P = (∑ j ∈ C.feasible, star (φ j) * φ j) • P := by
  have hPP (X : Op) : P * (P * X) = P * X := by rw [← mul_assoc, dec_proj_idem]
  have h1 : star K * K = star K * C.decObs E P * K := by rw [dec_identity, mul_one]
  rw [h1]
  unfold CSSCode.decObs
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, h5_sum_smul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hs : P * star K * pauli (E.rep j).1 (E.rep j).2 * P = star (φ j) • P := by
    have h := congrArg star (hφ j hj)
    simpa only [star_mul, star_star, dec_proj_star, h5_star_smul, mul_assoc] using h
  calc _ = (P * star K * pauli (E.rep j).1 (E.rep j).2 * P) *
        (P * star (pauli (E.rep j).1 (E.rep j).2) * K * P) := by
        simp only [mul_assoc, hPP]
    _ = _ := by
        rw [hs, hφ j hj, smul_mul_assoc, mul_smul_comm, smul_smul, dec_proj_idem]

/-- The decoder inverts the noise on the code space. -/
theorem h5_second {ι : Type*} [Fintype ι] (Kr : ι → Op) (φ : ι → Syn → ℂ)
    (hφ : ∀ a, ∀ j ∈ C.feasible,
      P * star (pauli (E.rep j).1 (E.rep j).2) * Kr a * P = φ a j • P)
    (hsum : ∑ a, star (Kr a) * Kr a = 1) (τ : Op) (hτ : P * τ * P = τ) :
    C.decChan E (∑ a, Kr a * τ * star (Kr a)) = τ := by
  have hP : (∑ a, ∑ j ∈ C.feasible, star (φ a j) * φ a j) • P = P := by
    have h := congrArg (fun X => P * X * P) hsum
    simp only [Finset.mul_sum, Finset.sum_mul, mul_one, dec_proj_idem] at h
    rw [h5_sum_smul]
    refine (Finset.sum_congr rfl (fun a _ => ?_)).trans h
    exact (h5_norm_term C E (Kr a) (φ a) (hφ a)).symm
  calc C.decChan E (∑ a, Kr a * τ * star (Kr a))
      = ∑ a, (∑ j ∈ C.feasible, star (φ a j) * φ a j) • τ := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun a _ => h5_dec_term C E (Kr a) (φ a) (hφ a) τ hτ)
    _ = ((∑ a, ∑ j ∈ C.feasible, star (φ a j) * φ a j) • P) * τ * P := by
        rw [← h5_sum_smul, smul_mul_assoc, smul_mul_assoc, hτ]
    _ = τ := by rw [hP, hτ]

end Code

/-- **Theorem 1.1**, last sentence (pre-storage Pauli noise). -/
theorem thm_1_1_pauli_noise_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hdist : C.DistAtLeast (d₀ * n)) {ι : Type*} [Fintype ι] (Kr : ι → Qubits n →L[ℂ] Qubits n)
    (hKr : ∀ a, Kr a ∈ Submodule.span ℂ {P : Qubits n →L[ℂ] Qubits n |
      ∃ x z : Fin n → ZMod 2, P = pauli x z ∧
        (pauliWt x z : ℝ) ≤ n * min (s * d₀ / 80 / (2 * Δ)) (d₀ / 3)})
    (hsum : ∑ a, star (Kr a) * Kr a = 1) (τ : Qubits n →L[ℂ] Qubits n)
    (hτ : C.codeProj * τ * C.codeProj = τ) :
    specProj (checkHam C) (s * d₀ / 80 / 2 * n) * (∑ a, Kr a * τ * star (Kr a)) *
        specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ∑ a, Kr a * τ * star (Kr a) ∧
      C.decChan E (∑ a, Kr a * τ * star (Kr a)) = τ := by
  have hlow : ∀ a, specProj (checkHam C) (s * d₀ / 80 / 2 * n) * (Kr a * C.codeProj) =
      Kr a * C.codeProj := fun a =>
    h5_span_low C Δ hinc _ (hKr a) (fun Q hQ => by
      obtain ⟨x, z, rfl, hw⟩ := hQ
      exact ⟨x, z, rfl, h5_energy_budget hs hd₀ n _ Δ hw⟩)
  have hφ : ∀ a, ∃ φ : Syndrome mX mZ → ℂ, ∀ j ∈ C.feasible,
      C.codeProj * star (pauli (E.rep j).1 (E.rep j).2) * Kr a * C.codeProj =
        φ j • C.codeProj := fun a =>
    h5_span_scalar C E hd₀ hdist (hKr a) (fun Q hQ => by
      obtain ⟨x, z, rfl, hw⟩ := hQ
      exact ⟨x, z, rfl,
        hw.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))⟩)
  choose φ hφ using hφ
  exact ⟨h5_first C _ Kr hlow τ hτ, h5_second C E Kr φ hφ hsum τ hτ⟩

end PassiveMemory
