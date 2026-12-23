-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Windows
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Evolution of banded local operators -/

public section
namespace PassiveMemory

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

section Dynamics

omit [FiniteDimensional ℂ E]

variable {H D Q : E →L[ℂ] E}

theorem evolution_unitary (hH : IsSelfAdjoint H) (t : ℝ) :
    exp (t • (Complex.I • H)) ∈ unitary (E →L[ℂ] E) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  simp [star_smul, hH.star_eq]

theorem evolution_commute (hQ : Commute H Q) (t : ℝ) :
    Commute (exp (t • (Complex.I • H))) Q :=
  ((hQ.smul_left Complex.I).smul_left t).exp_left

/-- Integrate the commutator along the unitary group on a reducing subspace. -/
theorem duhamel_on_cut (hH : IsSelfAdjoint H) (hQ : Commute H Q) (D : E →L[ℂ] E) (t : ℝ) :
    ‖(D * exp (t • (Complex.I • H)) - exp (t • (Complex.I • H)) * D) * Q‖ ≤
      ‖(D * H - H * D) * Q‖ * |t| := by
  let K := Complex.I • H
  let U := fun s : ℝ => exp (s • K)
  have hu (s : ℝ) : U s ∈ unitary (E →L[ℂ] E) := evolution_unitary hH s
  have hq (s : ℝ) : U s * Q = Q * U s := (evolution_commute hQ s).eq
  let f := fun s : ℝ => U (-s) * D * U s * Q
  let g := fun s : ℝ => U (-s) * (D * K - K * D) * U s * Q
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have hneg : HasDerivAt (fun r : ℝ => U (-r)) (U (-s) * (-K)) s := by
      simpa only [U, neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-K) s
    have hpos : HasDerivAt U (K * U s) s := hasDerivAt_exp_smul_const' K s
    have h := ((hneg.mul_const D).mul hpos).mul_const Q
    convert h using 1
    unfold g
    noncomm_ring
  have hg (s : ℝ) : ‖g s‖ ≤ ‖(D * H - H * D) * Q‖ := by
    unfold g
    rw [mul_assoc _ (U s) Q, hq, ← mul_assoc, CStarRing.norm_mul_mem_unitary _ (hu s),
      mul_assoc, CStarRing.norm_mem_unitary_mul _ (hu (-s))]
    unfold K
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, norm_smul,
      Complex.norm_I, one_mul]
  have h : ‖f t - f 0‖ ≤ ‖(D * H - H * D) * Q‖ * ‖t - 0‖ :=
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hg s) (Set.mem_univ _) (Set.mem_univ _)
  have inv : U (-t) * U t = 1 := by
    let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
    unfold U
    rw [neg_smul, ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
  have h0 : f 0 = D * Q := by simp [f, U]
  rw [h0, sub_zero, Real.norm_eq_abs] at h
  change ‖(D * U t - U t * D) * Q‖ ≤ _
  rw [← CStarRing.norm_mem_unitary_mul _ (hu (-t)), ← mul_assoc, mul_sub, ← mul_assoc,
    ← mul_assoc, inv, one_mul, sub_mul]
  exact h

theorem ev_mul_left {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (X : E →L[ℂ] E) :
    ‖A * X‖ ≤ ‖X‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

theorem ev_mul_right {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (X : E →L[ℂ] E) :
    ‖X * A‖ ≤ ‖X‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hA)

theorem ev_comm_norm (hD : ‖D‖ ≤ 1) (X : E →L[ℂ] E) :
    ‖D * X - X * D‖ ≤ 2 * ‖X‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ev_mul_left hD X) (ev_mul_right hD X))

theorem ev_comm_restrict {X P : E →L[ℂ] E} {d : ℝ} (hD : ‖D‖ ≤ 1)
    (hX : (D * X - X * D) * P = 0) (hp : ‖(1 - P) * Q‖ ≤ d) :
    ‖(D * X - X * D) * Q‖ ≤ 2 * ‖X‖ * d := by
  have fac : (D * X - X * D) * Q = (D * X - X * D) * ((1 - P) * Q) := by
    rw [← mul_assoc, mul_sub, mul_one, hX, sub_zero]
  rw [fac]
  exact (norm_mul_le _ _).trans (mul_le_mul (ev_comm_norm hD X) hp (norm_nonneg _) (by positivity))

/-- Split the intermediate state into its low and high components in a product. -/
theorem ev_comm_product {X Y R : E →L[ℂ] E} {x y z : ℝ}
    (hD : ‖D‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (hx : ‖(D * X - X * D) * R‖ ≤ x) (hy : ‖(D * Y - Y * D) * Q‖ ≤ y)
    (hz : ‖(1 - R) * Y * Q‖ ≤ z) :
    ‖(D * (X * Y) - X * Y * D) * Q‖ ≤ x + 2 * z + y := by
  have h : (D * (X * Y) - X * Y * D) * Q =
      (D * X - X * D) * R * Y * Q + (D * X - X * D) * ((1 - R) * Y * Q) +
      X * ((D * Y - Y * D) * Q) := by noncomm_ring
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ((ev_mul_left hX _).trans hy))
  · exact (ev_mul_right hQ _).trans ((ev_mul_right hY _).trans hx)
  · exact (norm_mul_le _ _).trans (mul_le_mul
      ((ev_comm_norm hD _).trans (mul_le_of_le_one_right (by norm_num) hX)) hz
      (norm_nonneg _) (by norm_num))

theorem ev_norm_unitary (hH : IsSelfAdjoint H) (t : ℝ) :
    ‖exp (t • (Complex.I • H))‖ ≤ 1 := by
  have h : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
    intro y hy
    simpa using hy.le
  simpa only [mul_one] using (CStarRing.norm_mem_unitary_mul 1 (evolution_unitary hH t)).le.trans h

end Dynamics

omit [FiniteDimensional ℂ E] in
theorem heis_eq (H S : E →L[ℂ] E) (t : ℝ) :
    heis H S t = exp (t • (Complex.I • H)) * S * exp ((-t) • (Complex.I • H)) := by
  unfold heis
  rw [← algebraMap_smul ℂ t, ← algebraMap_smul ℂ (-t), smul_smul, smul_smul,
    map_neg, neg_mul]
  rfl

omit [FiniteDimensional ℂ E] in
theorem norm_heis_eq {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (S : E →L[ℂ] E) (t : ℝ) :
    ‖heis H S t‖ = ‖S‖ := by
  rw [heis_eq, CStarRing.norm_mul_mem_unitary _ (evolution_unitary hH (-t)),
    CStarRing.norm_mem_unitary_mul _ (evolution_unitary hH t)]

omit [FiniteDimensional ℂ E] in
theorem ev_move {H P Q : E →L[ℂ] E} (hH : IsSelfAdjoint H) (hP : Commute H P) (hQ : Commute H Q)
    (S : E →L[ℂ] E) (t : ℝ) :
    ‖P * heis H S t * Q‖ = ‖P * S * Q‖ := by
  have h : P * heis H S t * Q = heis H (P * S * Q) t := by
    rw [heis_eq, heis_eq, ← mul_assoc P, mul_assoc _ _ Q, (evolution_commute hQ (-t)).eq,
      ← mul_assoc P, ← (evolution_commute hP t).eq]
    simp only [mul_assoc]
  rw [h, norm_heis_eq hH]

/-- Bound leakage through a banded operator by the two opposite window overlaps. -/
theorem ev_static (H₀ V S : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hS : ‖S‖ ≤ 1) (j : ℝ) :
    ‖(1 - specProj (H₀ + V) ((j + 3) * lam * n)) * S *
        specProj (H₀ + V) (j * lam * n)‖ ≤ 2 * Real.exp (-(eta lam B) * n) := by
  let P := specProj H₀ ((j + 1) * lam * n)
  let R := specProj H₀ ((j + 2) * lam * n)
  let L := 1 - specProj (H₀ + V) ((j + 3) * lam * n)
  let Q := specProj (H₀ + V) (j * lam * n)
  let d := Real.exp (-(eta lam B) * n)
  have h₁ : ‖(1 - P) * Q‖ ≤ d :=
    (lemma_3_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband
      (j * lam) ((j + 1) * lam) (by linarith)).1
  have h₂ : ‖L * R‖ ≤ d :=
    (lemma_3_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband
      ((j + 2) * lam) ((j + 3) * lam) (by linarith)).2
  have hSP : R * (S * P) = S * P := by
    let R' := specProj H₀ ((j + 1) * lam * n + B)
    have he : (1 - R') * S * P = 0 := hSband _
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at he
    have hRR : R * R' = R' := by
      unfold R R'
      rw [specProj_mul, min_eq_right (by linarith only [hBn])]
    exact (congrArg (R * ·) he).trans (by rw [← mul_assoc, hRR, ← he])
  have hdec : L * S * Q = L * R * (S * P) * Q + L * S * ((1 - P) * Q) := by
    rw [mul_assoc L R, hSP]
    noncomm_ring
  change ‖L * S * Q‖ ≤ 2 * d
  rw [hdec, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hsp : ‖S * P‖ ≤ 1 := (ev_mul_left hS P).trans (norm_specProj_le _ _)
    exact (ev_mul_right (norm_specProj_le _ _) _).trans ((ev_mul_right hsp _).trans h₂)
  · have hls : ‖L * S‖ ≤ 1 := (ev_mul_right hS L).trans
      (norm_one_sub_specProj_le (hH₀.add hV) _)
    exact (ev_mul_left hls _).trans h₁

theorem lemma_5_1_a_proof (H₀ V S : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hS : ‖S‖ ≤ 1) (t j : ℝ) (_hj : 0 ≤ j) :
    ‖(1 - specProj (H₀ + V) ((j + 3) * lam * n)) * heis (H₀ + V) S t *
        specProj (H₀ + V) (j * lam * n)‖ ≤ 2 * Real.exp (-(eta lam B) * n) := by
  rw [ev_move (hH₀.add hV) ((Commute.one_right _).sub_right (specProj_commute (hH₀.add hV) _))
    (specProj_commute (hH₀.add hV) _)]
  exact ev_static H₀ V S hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hSband hS j

theorem lemma_5_1_b_proof (H₀ V S D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hS : ‖S‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS : (D * S - S * D) * specProj H₀ (16 * lam * n) = 0) (t j : ℝ) (_hj₀ : 0 ≤ j)
    (hj : j ≤ 12) :
    ‖(D * heis (H₀ + V) S t - heis (H₀ + V) S t * D) * specProj (H₀ + V) (j * lam * n)‖ ≤
      (6 + 4 * ε * n * |t|) * Real.exp (-(eta lam B) * n) := by
  let H := H₀ + V
  let U := fun s : ℝ => exp (s • (Complex.I • H))
  let P := specProj H₀ (16 * lam * n)
  let Q := fun k : ℝ => specProj H (k * lam * n)
  let d := Real.exp (-(eta lam B) * n)
  have hH : IsSelfAdjoint H := hH₀.add hV
  have hU (s : ℝ) : ‖U s‖ ≤ 1 := ev_norm_unitary hH s
  have hQ (k : ℝ) : ‖Q k‖ ≤ 1 := norm_specProj_le _ _
  have hgap (k : ℝ) (hk : k ≤ 15) : ‖(1 - P) * Q k‖ ≤ d := by
    have sep : lam ≤ 16 * lam - k * lam := by
      linarith only [mul_le_mul_of_nonneg_right hk hlam.le]
    exact (lemma_3_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband _ _ sep).1
  have ht (s k : ℝ) (hk : k ≤ 15) :
      ‖(D * U s - U s * D) * Q k‖ ≤ 2 * (ε * n) * d * |s| := by
    refine (duhamel_on_cut hH (specProj_commute hH (k * lam * n)) D s).trans ?_
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hcomm : D * H - H * D = D * V - V * D := by
      unfold H
      rw [mul_add, add_mul, hDH₀, add_sub_add_left_eq_sub]
    rw [hcomm]
    exact (ev_comm_restrict hD hDV (hgap k hk)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hVn zero_le_two) (Real.exp_pos _).le)
  have hsq : ‖(D * S - S * D) * Q j‖ ≤ 2 * d :=
    (ev_comm_restrict hD hDS (hgap j (by linarith))).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two hS) (Real.exp_pos _).le)
  have hmove : U (-t) * Q j = Q j * U (-t) :=
    (evolution_commute (specProj_commute hH (j * lam * n)) (-t)).eq
  have hzero : ‖(1 - Q j) * U (-t) * Q j‖ ≤ 0 := by
    rw [mul_assoc, hmove, ← mul_assoc, sub_mul, one_mul,
      show Q j * Q j = Q j from specProj_idem _ _, sub_self, zero_mul, norm_zero]
  have htail : ‖(1 - Q (j + 3)) * (S * U (-t)) * Q j‖ ≤ 2 * d := by
    rw [← mul_assoc, mul_assoc _ _ (Q j), hmove, ← mul_assoc]
    exact (ev_mul_right (hU _) _).trans
      (ev_static H₀ V S hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hSband hS j)
  have hinner := ev_comm_product hD hS (hU (-t)) (hQ j) hsq (ht (-t) j (by linarith)) hzero
  have houter := ev_comm_product hD (hU t) ((ev_mul_right (hU (-t)) S).trans hS)
    (hQ j) (ht t (j + 3) (by linarith)) hinner htail
  rw [heis_eq, mul_assoc (exp _) S]
  refine houter.trans ?_
  rw [abs_neg]
  unfold d
  exact le_of_eq (by ring)

theorem lemma_5_1_c_proof (H₀ V S₁ S₂ D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hS₁band : HasBandwidth H₀ S₁ B) (hS₁ : ‖S₁‖ ≤ 1) (hS₂band : HasBandwidth H₀ S₂ B)
    (hS₂ : ‖S₂‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS₁ : (D * S₁ - S₁ * D) * specProj H₀ (16 * lam * n) = 0)
    (hDS₂ : (D * S₂ - S₂ * D) * specProj H₀ (16 * lam * n) = 0) (t₁ t₂ j : ℝ) (hj₀ : 0 ≤ j)
    (hj : j ≤ 9) :
    ‖(D * (heis (H₀ + V) S₁ t₁ * heis (H₀ + V) S₂ t₂) -
          (heis (H₀ + V) S₁ t₁ * heis (H₀ + V) S₂ t₂) * D) * specProj (H₀ + V) (j * lam * n)‖ ≤
      (16 + 4 * ε * n * (|t₁| + |t₂|)) * Real.exp (-(eta lam B) * n) := by
  have hx := lemma_5_1_b_proof H₀ V S₁ D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband
    hS₁band hS₁ hD hDH₀ hDV hDS₁ t₁ (j + 3) (by linarith) (by linarith)
  have hy := lemma_5_1_b_proof H₀ V S₂ D hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband
    hS₂band hS₂ hD hDH₀ hDV hDS₂ t₂ j hj₀ (by linarith)
  have hz := lemma_5_1_a_proof H₀ V S₂ hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband
    hS₂band hS₂ t₂ j hj₀
  have hX := (norm_heis_eq (hH₀.add hV) S₁ t₁).le.trans hS₁
  have hY := (norm_heis_eq (hH₀.add hV) S₂ t₂).le.trans hS₂
  exact (ev_comm_product hD hX hY (norm_specProj_le _ _) hx hy hz).trans (le_of_eq (by ring))

end PassiveMemory
