-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Spectral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Order.OrderClosed

/-!
# Bandwidth of local operators for the CSS check Hamiltonian

**Abstract step.** Let `H₀ = F + N` with `F`, `H₀` self-adjoint and commuting, `0 ≤ N ≤ B` and
`[T, F] = 0`. The low subspace `{H₀ ≤ t}` lies in `{F ≤ t}`, which `T` preserves, and on `{F ≤ t}`
we have `H₀ ≤ t + B`; so `T` maps `{H₀ ≤ t}` into `{H₀ ≤ t + B}`. The boundary cases are handled by
raising each spectral cut slightly, which does not change the projection since the spectrum is
finite.

**Pauli algebra.** `X`-strings multiply by adding their bit strings, likewise `Z`-strings; both are
self-adjoint involutions, and an `X`-string commutes with a `Z`-string of even overlap. An `X`- or
`Z`-string vanishing on `S` is a product of single-qubit Paulis off `S`, hence commutes with every
operator supported on `S`.

**Split.** Write `H₀ = F + N`, where `N` collects the terms `(1 - C_a)/2` of the checks meeting `S`.
Each term lies between `0` and `1`, and at most `|S| Δ` checks meet `S`, so `0 ≤ N ≤ |S| Δ`.
The bandwidth of `T†` follows from the same step, since `T†` also commutes with `F`.

Lemma 3.2 on qubits follows from the abstract Lemma 3.2 with `B = max 1 (r Δ)`: each `v_j` has
bandwidth `|S_j| Δ ≤ B`, and bandwidth is monotone in `B` and closed under finite sums.
-/

@[expose] public section

namespace PassiveMemory

section Abstract

open scoped InnerProductSpace Topology
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- A spectral cut can be raised a little without changing the projection. -/
theorem qb_specProj_gap (A : E →L[ℂ] E) (t : ℝ) :
    ∃ δ > 0, specProj A (t + δ) = specProj A t := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ x ∈ spectrum ℝ A, t < x → t + δ < x := by
    refine (eventually_mem_nhdsWithin).and ?_
    rw [(finite_real_spectrum A).eventually_all]
    intro x _
    by_cases h : t < x
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 h))] with δ hδ _
      linarith
    · exact Filter.Eventually.of_forall fun δ h' => absurd h' h
  obtain ⟨δ, hδ0, hδ⟩ := hev.exists
  refine ⟨δ, hδ0, ?_⟩
  unfold specProj
  apply cfc_congr
  intro x hx
  by_cases h1 : x ≤ t
  · simp [h1, show x ≤ t + δ by linarith]
  · have := hδ x hx (not_le.mp h1)
    simp [h1, show ¬ x ≤ t + δ by linarith]

theorem qb_one_sub_idem (A : E →L[ℂ] E) (t : ℝ) :
    (1 - specProj A t) * (1 - specProj A t) = 1 - specProj A t := by
  rw [sub_mul, one_mul, mul_sub, mul_one, specProj_idem, sub_self, sub_zero]

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem qb_eq_zero_of_energy {x : E} {a b c : ℝ} (hab : b < a) (h1 : a * ‖x‖ ^ 2 ≤ c)
    (h2 : c ≤ b * ‖x‖ ^ 2) : x = 0 := by
  by_contra hx
  have : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
  nlinarith

/-- If `F ≤ H₀` and they commute, the low subspace of `H₀` lies in the low subspace of `F`. -/
theorem qb_low_in_low (H₀ F : E →L[ℂ] E) (hH : IsSelfAdjoint H₀) (hF : IsSelfAdjoint F)
    (hc : Commute F H₀) (hle : ∀ x, RCLike.re ⟪F x, x⟫_ℂ ≤ RCLike.re ⟪H₀ x, x⟫_ℂ) (t : ℝ) :
    specProj F t * specProj H₀ t = specProj H₀ t := by
  obtain ⟨δ, hδ, hG⟩ := qb_specProj_gap F t
  have hPG : Commute (specProj H₀ t) (1 - specProj F t) :=
    (Commute.one_right _).sub_right ((hc.cfc_real _).symm.cfc_real _)
  have hop1 : (1 - specProj F t) * ((1 - specProj F t) * specProj H₀ t) =
      (1 - specProj F t) * specProj H₀ t := by
    rw [← mul_assoc, qb_one_sub_idem]
  have hop2 : specProj H₀ t * ((1 - specProj F t) * specProj H₀ t) =
      (1 - specProj F t) * specProj H₀ t := by
    rw [← mul_assoc, hPG.eq, mul_assoc, specProj_idem]
  ext x
  have hw1 : (1 - specProj F (t + δ)) (((1 - specProj F t) * specProj H₀ t) x) =
      ((1 - specProj F t) * specProj H₀ t) x := by
    rw [hG]; exact DFunLike.congr_fun hop1 x
  have hw2 : specProj H₀ t (((1 - specProj F t) * specProj H₀ t) x) =
      ((1 - specProj F t) * specProj H₀ t) x := DFunLike.congr_fun hop2 x
  have hw : ((1 - specProj F t) * specProj H₀ t) x = 0 :=
    qb_eq_zero_of_energy (a := t + δ) (b := t) (by linarith)
      ((specProj_ge_energy hF (t + δ) _ hw1).trans (hle _)) (specProj_le_energy hH t _ hw2)
  rw [sub_mul, one_mul, sub_apply, sub_eq_zero] at hw
  exact hw.symm

/-- If `H₀ ≤ F + B` and they commute, the high subspace of `H₀` above `t + B` misses the
low subspace of `F`. -/
theorem qb_high_kills_low (H₀ F : E →L[ℂ] E) (hH : IsSelfAdjoint H₀) (hF : IsSelfAdjoint F)
    (hc : Commute F H₀) (B : ℝ)
    (hge : ∀ x, RCLike.re ⟪H₀ x, x⟫_ℂ ≤ RCLike.re ⟪F x, x⟫_ℂ + B * ‖x‖ ^ 2) (t : ℝ) :
    (1 - specProj H₀ (t + B)) * specProj F t = 0 := by
  obtain ⟨δ, hδ, hQ⟩ := qb_specProj_gap H₀ (t + B)
  have hPG : Commute (specProj F t) (1 - specProj H₀ (t + B)) :=
    (Commute.one_right _).sub_right ((hc.symm.cfc_real _).symm.cfc_real _)
  have hop1 : (1 - specProj H₀ (t + B)) * ((1 - specProj H₀ (t + B)) * specProj F t) =
      (1 - specProj H₀ (t + B)) * specProj F t := by
    rw [← mul_assoc, qb_one_sub_idem]
  have hop2 : specProj F t * ((1 - specProj H₀ (t + B)) * specProj F t) =
      (1 - specProj H₀ (t + B)) * specProj F t := by
    rw [← mul_assoc, hPG.eq, mul_assoc, specProj_idem]
  ext x
  have hz1 : (1 - specProj H₀ (t + B + δ)) (((1 - specProj H₀ (t + B)) * specProj F t) x) =
      ((1 - specProj H₀ (t + B)) * specProj F t) x := by
    rw [hQ]; exact DFunLike.congr_fun hop1 x
  have hz2 : specProj F t (((1 - specProj H₀ (t + B)) * specProj F t) x) =
      ((1 - specProj H₀ (t + B)) * specProj F t) x := DFunLike.congr_fun hop2 x
  have hz : ((1 - specProj H₀ (t + B)) * specProj F t) x = 0 := by
    refine qb_eq_zero_of_energy (a := t + B + δ) (b := t + B) (by linarith)
      (specProj_ge_energy hH (t + B + δ) _ hz1) ?_
    have := specProj_le_energy hF t _ hz2
    have := hge (((1 - specProj H₀ (t + B)) * specProj F t) x)
    linarith
  simpa using hz

/-- The abstract bandwidth step. -/
theorem qb_hasBandwidth_of_split (H₀ F T : E →L[ℂ] E) (hH : IsSelfAdjoint H₀)
    (hF : IsSelfAdjoint F) (hc : Commute F H₀) (hT : Commute T F) (B : ℝ)
    (hle : ∀ x, RCLike.re ⟪F x, x⟫_ℂ ≤ RCLike.re ⟪H₀ x, x⟫_ℂ)
    (hge : ∀ x, RCLike.re ⟪H₀ x, x⟫_ℂ ≤ RCLike.re ⟪F x, x⟫_ℂ + B * ‖x‖ ^ 2) :
    HasBandwidth H₀ T B := by
  intro t
  have h1 := qb_low_in_low H₀ F hH hF hc hle t
  have h2 := qb_high_kills_low H₀ F hH hF hc B hge t
  have hTG : Commute T (specProj F t) := (hT.symm.cfc_real _).symm
  rw [← h1, ← mul_assoc, mul_assoc (1 - specProj H₀ (t + B)), hTG.eq, ← mul_assoc, h2,
    zero_mul, zero_mul]

theorem qb_hasBandwidth_mono {H₀ A : E →L[ℂ] E} {B B' : ℝ} (h : HasBandwidth H₀ A B)
    (hBB : B ≤ B') : HasBandwidth H₀ A B' := by
  intro t
  have hmul : (1 - specProj H₀ (t + B')) * (1 - specProj H₀ (t + B)) =
      1 - specProj H₀ (t + B') := by
    rw [sub_mul, one_mul, mul_sub, mul_one, specProj_mul, min_eq_right (by linarith)]
    abel
  rw [← hmul, mul_assoc, mul_assoc, ← mul_assoc _ A, h t, mul_zero]

omit [FiniteDimensional ℂ E] in
theorem qb_hasBandwidth_sum {H₀ : E →L[ℂ] E} {B : ℝ} {ι : Type*} (s : Finset ι)
    (v : ι → E →L[ℂ] E) (h : ∀ j ∈ s, HasBandwidth H₀ (v j) B) :
    HasBandwidth H₀ (∑ j ∈ s, v j) B := by
  intro t
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j hj => h j hj t

end Abstract

section Pauli

open Matrix

theorem qb_zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

theorem qb_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext k
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases qb_zmod2_cases (x k) with h | h <;> rw [h] <;> decide

theorem qb_eq_add_comm {n : ℕ} (i j x : Fin n → ZMod 2) : j = i + x ↔ i = j + x := by
  constructor <;> rintro rfl <;> rw [add_assoc, qb_add_self, add_zero]

theorem qb_pauliSign_zero {n : ℕ} (y : Fin n → ZMod 2) : pauliSign 0 y = 1 := by
  simp [pauliSign]

theorem qb_pauliSign_add {n : ℕ} (z z' y : Fin n → ZMod 2) :
    pauliSign z y * pauliSign z' y = pauliSign (z + z') y := by
  unfold pauliSign
  rw [add_dotProduct]
  rcases qb_zmod2_cases (z ⬝ᵥ y) with h | h <;> rcases qb_zmod2_cases (z' ⬝ᵥ y) with h' | h' <;>
    simp [h, h', show (1 : ZMod 2) + 1 = 0 by decide]

theorem qb_pauliSign_shift {n : ℕ} (z y x : Fin n → ZMod 2) (h : z ⬝ᵥ x = 0) :
    pauliSign z (y + x) = pauliSign z y := by
  simp [pauliSign, dotProduct_add, h]

theorem qb_pauliMatrix_mul_apply {n : ℕ} (x z x' z' i j : Fin n → ZMod 2) :
    (pauliMatrix x z * pauliMatrix x' z') i j =
      if i = j + x' + x then pauliSign z (j + x') * pauliSign z' j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j + x')]
  · simp [pauliMatrix, ite_mul]
  · intro k _ hk
    simp [pauliMatrix, hk]
  · simp

theorem qb_pauliMatrix_zero_zero {n : ℕ} :
    pauliMatrix (0 : Fin n → ZMod 2) 0 = 1 := by
  ext i j
  simp [pauliMatrix, qb_pauliSign_zero, Matrix.one_apply]

theorem qb_pauliMatrix_mul_X {n : ℕ} (x x' : Fin n → ZMod 2) :
    pauliMatrix x 0 * pauliMatrix x' 0 = pauliMatrix (x + x') 0 := by
  ext i j
  rw [qb_pauliMatrix_mul_apply]
  simp only [pauliMatrix, qb_pauliSign_zero, mul_one]
  rw [add_assoc, add_comm x' x]

theorem qb_pauliMatrix_mul_Z {n : ℕ} (z z' : Fin n → ZMod 2) :
    pauliMatrix 0 z * pauliMatrix 0 z' = pauliMatrix 0 (z + z') := by
  ext i j
  rw [qb_pauliMatrix_mul_apply]
  simp only [pauliMatrix, add_zero, qb_pauliSign_add]

theorem qb_pauliMatrix_XZ_comm {n : ℕ} (x z : Fin n → ZMod 2) (h : z ⬝ᵥ x = 0) :
    pauliMatrix x 0 * pauliMatrix 0 z = pauliMatrix 0 z * pauliMatrix x 0 := by
  ext i j
  rw [qb_pauliMatrix_mul_apply, qb_pauliMatrix_mul_apply]
  simp only [add_zero, qb_pauliSign_zero, one_mul, mul_one, qb_pauliSign_shift z j x h]

theorem qb_pauliMatrix_star_X {n : ℕ} (x : Fin n → ZMod 2) :
    star (pauliMatrix x 0) = pauliMatrix x 0 := by
  ext i j
  rw [Matrix.star_apply]
  simp only [pauliMatrix, qb_pauliSign_zero]
  by_cases h : i = j + x
  · have h' : j = i + x := (qb_eq_add_comm j i x).1 h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h), star_one]
  · have h' : ¬ j = i + x := fun h' => h ((qb_eq_add_comm j i x).2 h')
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

theorem qb_pauliMatrix_star_Z {n : ℕ} (z : Fin n → ZMod 2) :
    star (pauliMatrix 0 z) = pauliMatrix 0 z := by
  ext i j
  rw [Matrix.star_apply]
  simp only [pauliMatrix, add_zero]
  by_cases h : i = j
  · subst h
    have hs : star (pauliSign z i) = pauliSign z i := by
      unfold pauliSign
      split_ifs <;> simp
    simpa using hs
  · simp [h, Ne.symm h]

theorem qb_pauli_zero_zero {n : ℕ} : pauli (0 : Fin n → ZMod 2) 0 = 1 := by
  rw [pauli, qb_pauliMatrix_zero_zero, map_one]

theorem qb_pauli_mul_X {n : ℕ} (x x' : Fin n → ZMod 2) :
    pauli x 0 * pauli x' 0 = pauli (x + x') 0 := by
  rw [pauli, pauli, pauli, ← map_mul, qb_pauliMatrix_mul_X]

theorem qb_pauli_mul_Z {n : ℕ} (z z' : Fin n → ZMod 2) :
    pauli 0 z * pauli 0 z' = pauli 0 (z + z') := by
  rw [pauli, pauli, pauli, ← map_mul, qb_pauliMatrix_mul_Z]

theorem qb_pauli_XZ_comm {n : ℕ} (x z : Fin n → ZMod 2) (h : z ⬝ᵥ x = 0) :
    Commute (pauli x 0) (pauli 0 z) := by
  unfold Commute SemiconjBy
  rw [pauli, pauli, ← map_mul, ← map_mul, qb_pauliMatrix_XZ_comm x z h]

theorem qb_pauli_X_selfAdjoint {n : ℕ} (x : Fin n → ZMod 2) : IsSelfAdjoint (pauli x 0) := by
  unfold IsSelfAdjoint
  rw [pauli, ← map_star, qb_pauliMatrix_star_X]

theorem qb_pauli_Z_selfAdjoint {n : ℕ} (z : Fin n → ZMod 2) : IsSelfAdjoint (pauli 0 z) := by
  unfold IsSelfAdjoint
  rw [pauli, ← map_star, qb_pauliMatrix_star_Z]

theorem qb_pauli_X_sq {n : ℕ} (x : Fin n → ZMod 2) : pauli x 0 * pauli x 0 = 1 := by
  rw [qb_pauli_mul_X, qb_add_self, qb_pauli_zero_zero]

theorem qb_pauli_Z_sq {n : ℕ} (z : Fin n → ZMod 2) : pauli 0 z * pauli 0 z = 1 := by
  rw [qb_pauli_mul_Z, qb_add_self, qb_pauli_zero_zero]

theorem qb_pauli_X_comm {n : ℕ} (x x' : Fin n → ZMod 2) : Commute (pauli x 0) (pauli x' 0) := by
  unfold Commute SemiconjBy
  rw [qb_pauli_mul_X, qb_pauli_mul_X, add_comm]

theorem qb_pauli_Z_comm {n : ℕ} (z z' : Fin n → ZMod 2) : Commute (pauli 0 z) (pauli 0 z') := by
  unfold Commute SemiconjBy
  rw [qb_pauli_mul_Z, qb_pauli_mul_Z, add_comm]

/-- An operator supported on `S` commutes with every `X`-string that vanishes on `S`. -/
theorem qb_commute_pauli_X {n : ℕ} {T : Qubits n →L[ℂ] Qubits n} {S : Finset (Fin n)}
    (hT : SupportedOn T S) (x : Fin n → ZMod 2) (hx : ∀ i ∈ S, x i = 0) :
    Commute T (pauli x 0) := by
  have h := Finset.sum_induction (s := Finset.univ) (fun i => Pi.single i (x i))
    (fun v => Commute T (pauli v 0))
    (fun a b ha hb => by rw [← qb_pauli_mul_X]; exact ha.mul_right hb)
    (by rw [qb_pauli_zero_zero]; exact Commute.one_right T)
    (fun i _ => by
      by_cases hi : i ∈ S
      · rw [hx i hi, Pi.single_zero, qb_pauli_zero_zero]; exact Commute.one_right T
      · rcases qb_zmod2_cases (x i) with h | h
        · rw [h, Pi.single_zero, qb_pauli_zero_zero]; exact Commute.one_right T
        · rw [h]; exact (hT i hi).1)
  simpa only [Finset.univ_sum_single] using h

/-- An operator supported on `S` commutes with every `Z`-string that vanishes on `S`. -/
theorem qb_commute_pauli_Z {n : ℕ} {T : Qubits n →L[ℂ] Qubits n} {S : Finset (Fin n)}
    (hT : SupportedOn T S) (z : Fin n → ZMod 2) (hz : ∀ i ∈ S, z i = 0) :
    Commute T (pauli 0 z) := by
  have h := Finset.sum_induction (s := Finset.univ) (fun i => Pi.single i (z i))
    (fun v => Commute T (pauli 0 v))
    (fun a b ha hb => by rw [← qb_pauli_mul_Z]; exact ha.mul_right hb)
    (by rw [qb_pauli_zero_zero]; exact Commute.one_right T)
    (fun i _ => by
      by_cases hi : i ∈ S
      · rw [hz i hi, Pi.single_zero, qb_pauli_zero_zero]; exact Commute.one_right T
      · rcases qb_zmod2_cases (z i) with h | h
        · rw [h, Pi.single_zero, qb_pauli_zero_zero]; exact Commute.one_right T
        · rw [h]; exact (hT i hi).2)
  simpa only [Finset.univ_sum_single] using h

end Pauli

/-! ### Check terms and the near/far split -/

section Terms

open scoped InnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] in
/-- A term `(1 - U) / 2` of a self-adjoint involution `U` lies between `0` and `1`. -/
theorem qb_term_bounds (U : E →L[ℂ] E) (hU : IsSelfAdjoint U) (hUU : U * U = 1) (y : E) :
    0 ≤ RCLike.re ⟪((1 / 2 : ℂ) • (1 - U)) y, y⟫_ℂ ∧
      RCLike.re ⟪((1 / 2 : ℂ) • (1 - U)) y, y⟫_ℂ ≤ ‖y‖ ^ 2 := by
  have hnorm : ‖U‖ ≤ 1 := by
    have h1 : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hU.star_eq, hUU]
      exact ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg U]
  have hb : |RCLike.re ⟪U y, y⟫_ℂ| ≤ ‖y‖ ^ 2 := by
    calc |RCLike.re ⟪U y, y⟫_ℂ| ≤ ‖⟪U y, y⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖U y‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ ‖U‖ * ‖y‖ * ‖y‖ := by gcongr; exact U.le_opNorm y
      _ ≤ 1 * ‖y‖ * ‖y‖ := by gcongr
      _ = ‖y‖ ^ 2 := by ring
  have key : RCLike.re ⟪((1 / 2 : ℂ) • (1 - U)) y, y⟫_ℂ =
      (‖y‖ ^ 2 - RCLike.re ⟪U y, y⟫_ℂ) / 2 := by
    simp [inner_smul_left, inner_sub_left, inner_self_eq_norm_sq_to_K]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  rw [key]
  have := abs_le.1 hb
  constructor <;> linarith

omit [FiniteDimensional ℂ E] in
theorem qb_term_selfAdjoint (U : E →L[ℂ] E) (hU : IsSelfAdjoint U) :
    IsSelfAdjoint ((1 / 2 : ℂ) • (1 - U)) := by
  have h : IsSelfAdjoint (1 / 2 : ℂ) := by
    simp [IsSelfAdjoint]
  exact h.smul ((IsSelfAdjoint.one _).sub hU)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem qb_term_commute {U V : E →L[ℂ] E} (h : Commute U V) :
    Commute ((1 / 2 : ℂ) • (1 - U)) ((1 / 2 : ℂ) • (1 - V)) :=
  (((Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)).smul_left _).smul_right _

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem qb_commute_term {A U : E →L[ℂ] E} (h : Commute A U) :
    Commute A ((1 / 2 : ℂ) • (1 - U)) :=
  ((Commute.one_right _).sub_right h).smul_right _

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- A sum of terms each between `0` and `1` lies between `0` and the number of terms. -/
theorem qb_sum_bounds {ι : Type*} (s : Finset ι) (q : ι → E →L[ℂ] E) (y : E)
    (h : ∀ i, 0 ≤ RCLike.re ⟪q i y, y⟫_ℂ ∧ RCLike.re ⟪q i y, y⟫_ℂ ≤ ‖y‖ ^ 2) :
    0 ≤ RCLike.re ⟪(∑ i ∈ s, q i) y, y⟫_ℂ ∧
      RCLike.re ⟪(∑ i ∈ s, q i) y, y⟫_ℂ ≤ s.card * ‖y‖ ^ 2 := by
  have he : RCLike.re ⟪(∑ i ∈ s, q i) y, y⟫_ℂ = ∑ i ∈ s, RCLike.re ⟪q i y, y⟫_ℂ := by
    rw [sum_apply, sum_inner, map_sum]
  rw [he]
  refine ⟨Finset.sum_nonneg fun i _ => (h i).1, ?_⟩
  calc ∑ i ∈ s, RCLike.re ⟪q i y, y⟫_ℂ ≤ ∑ _i ∈ s, ‖y‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => (h i).2
    _ = s.card * ‖y‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

end Terms

variable {n mX mZ : ℕ}

/-- The checks (rows of `M`) whose support misses `S`. -/
def qb_farSet {m : ℕ} (M : Fin m → Fin n → ZMod 2) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun a => ∀ i ∈ S, M a i = 0

/-- The checks (rows of `M`) whose support meets `S`. -/
def qb_nearSet {m : ℕ} (M : Fin m → Fin n → ZMod 2) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun a => ¬ ∀ i ∈ S, M a i = 0

theorem qb_sum_far_near {m : ℕ} (M : Fin m → Fin n → ZMod 2) (S : Finset (Fin n))
    (f : Fin m → Qubits n →L[ℂ] Qubits n) :
    ∑ a, f a = ∑ a ∈ qb_farSet M S, f a + ∑ a ∈ qb_nearSet M S, f a :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem qb_mem_farSet {m : ℕ} {M : Fin m → Fin n → ZMod 2} {S : Finset (Fin n)} {a : Fin m}
    (ha : a ∈ qb_farSet M S) : ∀ i ∈ S, M a i = 0 :=
  (Finset.mem_filter.1 ha).2

/-- The number of rows meeting `S` is at most the number of incidences with `S`. -/
theorem qb_nearSet_card {m : ℕ} (M : Fin m → Fin n → ZMod 2) (S : Finset (Fin n)) :
    (qb_nearSet M S).card ≤ ∑ i ∈ S, (Finset.univ.filter fun a => M a i ≠ 0).card := by
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro a ha
  simp only [qb_nearSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at ha
  obtain ⟨i, hi, hai⟩ := ha
  exact Finset.mem_biUnion.2 ⟨i, hi, by simpa using hai⟩

/-- The term `(1 - X(H_X a)) / 2` of the check Hamiltonian. -/
noncomputable def qb_termX (C : CSSCode n mX mZ) (a : Fin mX) : Qubits n →L[ℂ] Qubits n :=
  (1 / 2 : ℂ) • (1 - pauli (C.HX a) 0)

/-- The term `(1 - Z(H_Z b)) / 2` of the check Hamiltonian. -/
noncomputable def qb_termZ (C : CSSCode n mX mZ) (b : Fin mZ) : Qubits n →L[ℂ] Qubits n :=
  (1 / 2 : ℂ) • (1 - pauli 0 (C.HZ b))

/-- The terms of the checks whose support misses `S`. -/
noncomputable def qb_far (C : CSSCode n mX mZ) (S : Finset (Fin n)) : Qubits n →L[ℂ] Qubits n :=
  (∑ a ∈ qb_farSet C.HX S, qb_termX C a) + ∑ b ∈ qb_farSet C.HZ S, qb_termZ C b

/-- The terms of the checks whose support meets `S`. -/
noncomputable def qb_near (C : CSSCode n mX mZ) (S : Finset (Fin n)) : Qubits n →L[ℂ] Qubits n :=
  (∑ a ∈ qb_nearSet C.HX S, qb_termX C a) + ∑ b ∈ qb_nearSet C.HZ S, qb_termZ C b

theorem qb_checkHam_eq (C : CSSCode n mX mZ) :
    checkHam C = (∑ a, qb_termX C a) + ∑ b, qb_termZ C b := rfl

theorem qb_checkHam_split (C : CSSCode n mX mZ) (S : Finset (Fin n)) :
    checkHam C = qb_far C S + qb_near C S := by
  rw [qb_checkHam_eq, qb_far, qb_near, qb_sum_far_near C.HX S, qb_sum_far_near C.HZ S]
  abel

theorem qb_termX_selfAdjoint (C : CSSCode n mX mZ) (a : Fin mX) :
    IsSelfAdjoint (qb_termX C a) :=
  qb_term_selfAdjoint _ (qb_pauli_X_selfAdjoint _)

theorem qb_termZ_selfAdjoint (C : CSSCode n mX mZ) (b : Fin mZ) :
    IsSelfAdjoint (qb_termZ C b) :=
  qb_term_selfAdjoint _ (qb_pauli_Z_selfAdjoint _)

theorem qb_checkHam_selfAdjoint (C : CSSCode n mX mZ) : IsSelfAdjoint (checkHam C) := by
  have hX : IsSelfAdjoint (∑ a, qb_termX C a) :=
    isSelfAdjoint_sum (R := Qubits n →L[ℂ] Qubits n) _ fun a _ => qb_termX_selfAdjoint C a
  have hZ : IsSelfAdjoint (∑ b, qb_termZ C b) :=
    isSelfAdjoint_sum (R := Qubits n →L[ℂ] Qubits n) _ fun b _ => qb_termZ_selfAdjoint C b
  rw [qb_checkHam_eq]
  exact IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) hX hZ

theorem qb_far_selfAdjoint (C : CSSCode n mX mZ) (S : Finset (Fin n)) :
    IsSelfAdjoint (qb_far C S) := by
  have hX : IsSelfAdjoint (∑ a ∈ qb_farSet C.HX S, qb_termX C a) :=
    isSelfAdjoint_sum (R := Qubits n →L[ℂ] Qubits n) _ fun a _ => qb_termX_selfAdjoint C a
  have hZ : IsSelfAdjoint (∑ b ∈ qb_farSet C.HZ S, qb_termZ C b) :=
    isSelfAdjoint_sum (R := Qubits n →L[ℂ] Qubits n) _ fun b _ => qb_termZ_selfAdjoint C b
  rw [qb_far]
  exact IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) hX hZ

/-- `X`-checks and `Z`-checks have even overlap. -/
theorem qb_orth_dot (C : CSSCode n mX mZ) (a : Fin mX) (b : Fin mZ) :
    C.HZ b ⬝ᵥ C.HX a = 0 := by
  have h := congrFun (congrFun C.orth a) b
  rw [Matrix.mul_apply', Matrix.zero_apply] at h
  rw [dotProduct_comm]
  exact h

theorem qb_termX_commX (C : CSSCode n mX mZ) (a a' : Fin mX) :
    Commute (qb_termX C a) (qb_termX C a') :=
  qb_term_commute (qb_pauli_X_comm _ _)

theorem qb_termZ_commZ (C : CSSCode n mX mZ) (b b' : Fin mZ) :
    Commute (qb_termZ C b) (qb_termZ C b') :=
  qb_term_commute (qb_pauli_Z_comm _ _)

theorem qb_termX_commZ (C : CSSCode n mX mZ) (a : Fin mX) (b : Fin mZ) :
    Commute (qb_termX C a) (qb_termZ C b) :=
  qb_term_commute (qb_pauli_XZ_comm _ _ (qb_orth_dot C a b))

/-- An operator commuting with every check term commutes with `H₀`. -/
theorem qb_commute_checkHam (C : CSSCode n mX mZ) (A : Qubits n →L[ℂ] Qubits n)
    (hX : ∀ a, Commute A (qb_termX C a)) (hZ : ∀ b, Commute A (qb_termZ C b)) :
    Commute A (checkHam C) := by
  rw [qb_checkHam_eq]
  exact (Commute.sum_right _ _ _ fun a _ => hX a).add_right
    (Commute.sum_right _ _ _ fun b _ => hZ b)

/-- An operator commuting with every far check term commutes with the far part. -/
theorem qb_commute_far (C : CSSCode n mX mZ) (S : Finset (Fin n)) (A : Qubits n →L[ℂ] Qubits n)
    (hX : ∀ a ∈ qb_farSet C.HX S, Commute A (qb_termX C a))
    (hZ : ∀ b ∈ qb_farSet C.HZ S, Commute A (qb_termZ C b)) :
    Commute A (qb_far C S) := by
  rw [qb_far]
  exact (Commute.sum_right _ _ _ hX).add_right (Commute.sum_right _ _ _ hZ)

theorem qb_far_commute_checkHam (C : CSSCode n mX mZ) (S : Finset (Fin n)) :
    Commute (qb_far C S) (checkHam C) :=
  qb_commute_checkHam C _
    (fun a => (qb_commute_far C S _ (fun a' _ => qb_termX_commX C a a')
      (fun b _ => qb_termX_commZ C a b)).symm)
    (fun b => (qb_commute_far C S _ (fun a _ => (qb_termX_commZ C a b).symm)
      (fun b' _ => qb_termZ_commZ C b b')).symm)

theorem qb_supported_commute_far (C : CSSCode n mX mZ) (S : Finset (Fin n))
    (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) : Commute T (qb_far C S) :=
  qb_commute_far C S T
    (fun _ ha => qb_commute_term (qb_commute_pauli_X hT _ (qb_mem_farSet ha)))
    (fun _ hb => qb_commute_term (qb_commute_pauli_Z hT _ (qb_mem_farSet hb)))

/-- At most `|S| Δ` checks meet `S`. -/
theorem qb_near_card (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (S : Finset (Fin n)) :
    (qb_nearSet C.HX S).card + (qb_nearSet C.HZ S).card ≤ S.card * Δ := by
  calc _ ≤ _ := add_le_add (qb_nearSet_card C.HX S) (qb_nearSet_card C.HZ S)
    _ = ∑ i ∈ S, ((Finset.univ.filter fun a => C.HX a i ≠ 0).card +
          (Finset.univ.filter fun b => C.HZ b i ≠ 0).card) := Finset.sum_add_distrib.symm
    _ ≤ ∑ _i ∈ S, Δ := Finset.sum_le_sum fun i _ => hinc i
    _ = S.card * Δ := by rw [Finset.sum_const, smul_eq_mul]

open scoped InnerProductSpace in
/-- The near part lies between `0` and `|S| Δ`. -/
theorem qb_near_bounds (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (S : Finset (Fin n)) (y : Qubits n) :
    0 ≤ RCLike.re ⟪qb_near C S y, y⟫_ℂ ∧
      RCLike.re ⟪qb_near C S y, y⟫_ℂ ≤ (S.card : ℝ) * Δ * ‖y‖ ^ 2 := by
  have hX := qb_sum_bounds (qb_nearSet C.HX S) (qb_termX C) y
    fun a => qb_term_bounds _ (qb_pauli_X_selfAdjoint _) (qb_pauli_X_sq _) y
  have hZ := qb_sum_bounds (qb_nearSet C.HZ S) (qb_termZ C) y
    fun b => qb_term_bounds _ (qb_pauli_Z_selfAdjoint _) (qb_pauli_Z_sq _) y
  have hc : ((qb_nearSet C.HX S).card : ℝ) + (qb_nearSet C.HZ S).card ≤ (S.card : ℝ) * Δ := by
    exact_mod_cast qb_near_card C Δ hinc S
  have he : RCLike.re ⟪qb_near C S y, y⟫_ℂ =
      RCLike.re ⟪(∑ a ∈ qb_nearSet C.HX S, qb_termX C a) y, y⟫_ℂ +
        RCLike.re ⟪(∑ b ∈ qb_nearSet C.HZ S, qb_termZ C b) y, y⟫_ℂ := by
    rw [qb_near, add_apply, inner_add_left, map_add]
  rw [he]
  have hy : 0 ≤ ‖y‖ ^ 2 := by positivity
  constructor
  · linarith [hX.1, hZ.1]
  · nlinarith [hX.2, hZ.2]

/-! ### Lemma 2.3, bandwidth -/

open scoped InnerProductSpace in
/-- **Lemma 2.3**, first assertion (bandwidth). -/
theorem lemma_2_3_bandwidth_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ)
    (hinc : C.IncidenceLe Δ) (S : Finset (Fin n)) (T : Qubits n →L[ℂ] Qubits n)
    (hT : SupportedOn T S) (B : ℝ) (hB : (S.card : ℝ) * Δ ≤ B) :
    HasBandwidth (checkHam C) T B ∧ HasBandwidth (checkHam C) (star T) B := by
  have hH := qb_checkHam_selfAdjoint C
  have hF := qb_far_selfAdjoint C S
  have hc := qb_far_commute_checkHam C S
  have hTF := qb_supported_commute_far C S T hT
  have hinner : ∀ y : Qubits n, RCLike.re ⟪checkHam C y, y⟫_ℂ =
      RCLike.re ⟪qb_far C S y, y⟫_ℂ + RCLike.re ⟪qb_near C S y, y⟫_ℂ := by
    intro y
    rw [qb_checkHam_split C S, add_apply, inner_add_left, map_add]
  have hle : ∀ y : Qubits n, RCLike.re ⟪qb_far C S y, y⟫_ℂ ≤ RCLike.re ⟪checkHam C y, y⟫_ℂ := by
    intro y
    rw [hinner]
    linarith [(qb_near_bounds C Δ hinc S y).1]
  have hge : ∀ y : Qubits n, RCLike.re ⟪checkHam C y, y⟫_ℂ ≤
      RCLike.re ⟪qb_far C S y, y⟫_ℂ + B * ‖y‖ ^ 2 := by
    intro y
    rw [hinner]
    have h1 := (qb_near_bounds C Δ hinc S y).2
    have h2 : (S.card : ℝ) * Δ * ‖y‖ ^ 2 ≤ B * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  have hTF' : Commute (star T) (qb_far C S) := by
    simpa [hF.star_eq] using hTF.star_star
  exact ⟨qb_hasBandwidth_of_split _ _ _ hH hF hc hTF B hle hge,
    qb_hasBandwidth_of_split _ _ _ hH hF hc hTF' B hle hge⟩

/-! ### Lemma 3.2 on qubits, from the abstract Lemma 3.2 -/

/-- **Lemma 3.2** on `n` qubits, derived from the abstract Lemma 3.2 (hypothesis `h32`, its full
statement on `E = Qubits n`) with `B = max 1 (r Δ)`. -/
theorem lemma_3_2_qubits_of {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) {ι : Type*} [Fintype ι] (v : ι → Qubits n →L[ℂ] Qubits n)
    (S : ι → Finset (Fin n)) (hv : ∀ j, SupportedOn (v j) (S j) ∧ (S j).card ≤ r)
    (hV : IsSelfAdjoint (∑ j, v j)) (hn : 1 ≤ n) (lam ε : ℝ) (hlam : 0 < lam)
    (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ lam / 4) (a b : ℝ) (hab : lam ≤ b - a)
    (h32 : ∀ (H₀ V : Qubits n →L[ℂ] Qubits n) (_hH₀ : IsSelfAdjoint H₀) (_hV : IsSelfAdjoint V)
      (m : ℕ) (_hm : 1 ≤ m) (B lam ε : ℝ) (_hB : 0 < B) (_hlam : 0 < lam)
      (_hVn : ‖V‖ ≤ ε * m) (_hε : ε ≤ lam / 4) (_hband : HasBandwidth H₀ V B) (a b : ℝ)
      (_hab : lam ≤ b - a),
      ‖(1 - specProj H₀ (b * m)) * specProj (H₀ + V) (a * m)‖ ≤ Real.exp (-(eta lam B) * m) ∧
        ‖(1 - specProj (H₀ + V) (b * m)) * specProj H₀ (a * m)‖ ≤
          Real.exp (-(eta lam B) * m)) :
    ‖(1 - specProj (checkHam C) (b * n)) * specProj (checkHam C + ∑ j, v j) (a * n)‖ ≤
        Real.exp (-(eta lam (max 1 ((r : ℝ) * Δ))) * n) ∧
      ‖(1 - specProj (checkHam C + ∑ j, v j) (b * n)) * specProj (checkHam C) (a * n)‖ ≤
        Real.exp (-(eta lam (max 1 ((r : ℝ) * Δ))) * n) := by
  have hband : HasBandwidth (checkHam C) (∑ j, v j) (max 1 ((r : ℝ) * Δ)) := by
    refine qb_hasBandwidth_sum _ _ fun j _ => ?_
    refine qb_hasBandwidth_mono
      (lemma_2_3_bandwidth_proof C Δ hinc (S j) (v j) (hv j).1 _ le_rfl).1 ?_
    refine le_trans ?_ (le_max_right _ _)
    have hr : ((S j).card : ℝ) ≤ r := by exact_mod_cast (hv j).2
    exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
  exact h32 (checkHam C) (∑ j, v j) (qb_checkHam_selfAdjoint C) hV n hn _ lam ε
    (lt_of_lt_of_le one_pos (le_max_left _ _)) hlam hVn hε hband a b hab

end PassiveMemory
