-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.Spectral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators

/-!
# The storage estimates on qubits

The qubit forms of the open-system and closed-system storage estimates follow from their abstract
operator forms, applied with `H₀` the check Hamiltonian of the code, `V = Σ_j v_j`, `D` the decoded
observable of `A`, `λ = s d₀ / 80` and `B = max(1, r Δ)`. The inputs are:

* `H₀` is self-adjoint, and `V` has `H₀`-bandwidth `B`: each `v_j` has bandwidth `|S_j| Δ ≤ B`, and
  bandwidth is monotone in `B` and closed under finite sums;
* `‖D‖ ≤ 1` and `[H₀, D] = 0` (the decoded-observable statement, a hypothesis here);
* `[D, T] P_h = 0` with `h = 16 λ = s d₀ / 5` for every operator `T` on at most `r` qubits (the
  exact local commutator, a hypothesis here), hence for `V` by linearity and for every `T_μ(u)`;
* `dim (ℂ²)^{⊗ n} = 2ⁿ` and `n ≥ 1`, the latter from the size condition on `n`.
-/

@[expose] public section

namespace PassiveMemory

universe u v

/-- The size condition `n > 10 (r Δ / s + r) / d₀` forces `n ≥ 1`. -/
theorem tq_one_le {n Δ r : ℕ} {s d₀ : ℝ} (hs : 0 < s) (hd₀ : 0 < d₀)
    (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n) : 1 ≤ n := by
  have h0 : (0 : ℝ) ≤ 10 * ((r : ℝ) * Δ / s + r) / d₀ := by positivity
  exact Nat.cast_pos.mp (h0.trans_lt hn)

/-- The space of `n` qubits has dimension `2ⁿ`. -/
theorem tq_finrank_le (n : ℕ) : Module.finrank ℂ (Qubits n) ≤ 2 ^ n := by
  rw [finrank_euclideanSpace, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The energy cut `16 λ n` with `λ = s d₀ / 80` is the cut `(s d₀ / 5) n`. -/
theorem tq_cut (s d₀ : ℝ) (n : ℕ) : 16 * (s * d₀ / 80) * (n : ℝ) = s * d₀ / 5 * n := by
  ring

/-- A sum of local terms, each on at most `r` qubits, has `H₀`-bandwidth `max(1, r Δ)`. -/
theorem tq_band {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ r : ℕ) (hinc : C.IncidenceLe Δ)
    {κ : Type v} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) :
    HasBandwidth (checkHam C) (∑ j, v j) (max 1 ((r : ℝ) * Δ)) := by
  refine qb_hasBandwidth_sum _ _ fun j _ => ?_
  refine qb_hasBandwidth_mono
    (lemma_2_3_bandwidth_proof C Δ hinc (Sv j) (v j) (hv j).1 _ le_rfl).1 ?_
  refine le_trans ?_ (le_max_right _ _)
  have hr : ((Sv j).card : ℝ) ≤ r := by exact_mod_cast (hv j).2
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

/-- If `[D, v_j] P = 0` for every `j`, then `[D, Σ_j v_j] P = 0`. -/
theorem tq_comm_sum {n : ℕ} {κ : Type v} [Fintype κ] (D P : Qubits n →L[ℂ] Qubits n)
    (v : κ → Qubits n →L[ℂ] Qubits n) (h : ∀ j, (D * v j - v j * D) * P = 0) :
    (D * (∑ j, v j) - (∑ j, v j) * D) * P = 0 := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => h j

/-- **Theorem 1.1** on `n` qubits, from the decoded-observable statement (`hdec`), the exact local
commutator (`hcomm`) and the abstract storage estimate on `n` qubits (`habs`). -/
theorem thm_1_1_qubits_of {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (hBn : max 1 ((r : ℝ) * Δ) ≤ s * d₀ / 80 * n)
    {κ : Type v} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε β K₀ α₀ : ℝ) (hK₀ : 0 < K₀) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1)
    {ι : Type u} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → Qubits n →L[ℂ] Qubits n)
    (ST : ℝ → ι → Finset (Fin n)) (hT : ∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ r)
    (htrace : ∀ u, ∑ μ, star (S u μ) * T u μ = 0)
    (hrate : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      |γ u| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖S u μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (Qubits n →L[ℂ] Qubits n) →ₗ[ℂ] (Qubits n →L[ℂ] Qubits n))
    (hΦpos : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, X.IsPositive → (Φ t X).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ X : Qubits n →L[ℂ] Qubits n, tr (Φ t X) = tr X)
    (hΦgibbs : ∀ t, 0 ≤ t →
      Φ t (gibbsState β (checkHam C + ∑ j, v j)) = gibbsState β (checkHam C + ∑ j, v j))
    (ρ₀ : Qubits n →L[ℂ] Qubits n) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρ₀ *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρ₀)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun u => tr (C.decObs E A *
      lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u) (Φ u ρ₀))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (C.decObs E A * Φ t ρ₀) - tr (C.decObs E A * ρ₀) =
      ∫ u in (0 : ℝ)..t, tr (C.decObs E A *
        lindbladLocal (γ u) (checkHam C + ∑ j, v j) (T u) (S u) (Φ u ρ₀)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + s * d₀ / 80 / 4 * n)) ≤
      Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 4))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8 * n))
    (hdec : ∀ (C' : CSSCode n mX mZ) (E' : C'.MinWeightReps) (A' : Qubits n →L[ℂ] Qubits n)
      (_hA : C'.codeProj * A' * C'.codeProj = A') (_hA₁ : ‖A'‖ ≤ 1),
      ‖C'.decObs E' A'‖ ≤ 1 ∧ C'.decObs E' A' * checkHam C' = checkHam C' * C'.decObs E' A')
    (hcomm : ∀ (C' : CSSCode n mX mZ) (E' : C'.MinWeightReps) (Δ' r' : ℕ)
      (_hinc : C'.IncidenceLe Δ') (s' d₀' : ℝ) (_hs : 0 < s') (_hd₀ : 0 < d₀')
      (_hsound : C'.Sound s') (_hdist : C'.DistAtLeast (d₀' * n))
      (_hn : 10 * ((r' : ℝ) * Δ' / s' + r') / d₀' < n)
      (A' : Qubits n →L[ℂ] Qubits n) (_hA : C'.codeProj * A' * C'.codeProj = A')
      (S' : Finset (Fin n)) (_hS : S'.card ≤ r') (T' : Qubits n →L[ℂ] Qubits n)
      (_hT : SupportedOn T' S'),
      (C'.decObs E' A' * T' - T' * C'.decObs E' A') *
        specProj (checkHam C') (s' * d₀' / 5 * n) = 0)
    (habs : ∀ (H₀ V D : Qubits n →L[ℂ] Qubits n) (_hH₀ : IsSelfAdjoint H₀)
      (_hV : IsSelfAdjoint V) (m : ℕ) (_hm : 1 ≤ m) (B lam ε β K₀ α₀ : ℝ) (_hB : 0 < B)
      (_hlam : 0 < lam) (_hK₀ : 0 < K₀) (_hVn : ‖V‖ ≤ ε * m) (_hε : ε ≤ lam / 4)
      (_hband : HasBandwidth H₀ V B) (_hdim : Module.finrank ℂ (Qubits n) ≤ 2 ^ m)
      (_hβ : 2 * Real.log 2 / lam ≤ β) (_hD : ‖D‖ ≤ 1) (_hDH₀ : D * H₀ = H₀ * D)
      (_hDV : (D * V - V * D) * specProj H₀ (16 * lam * m) = 0)
      {ι' : Type u} [Fintype ι'] (γ : ℝ → ℝ) (T S : ℝ → ι' → Qubits n →L[ℂ] Qubits n)
      (_hDT : ∀ s μ, (D * T s μ - T s μ * D) * specProj H₀ (16 * lam * m) = 0)
      (_htrace : ∀ s, ∑ μ, star (S s μ) * T s μ = 0)
      (_hrate : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
        |γ s| ≤ K₀ * m ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * m ^ α₀)
      (Φ : ℝ → (Qubits n →L[ℂ] Qubits n) →ₗ[ℂ] (Qubits n →L[ℂ] Qubits n))
      (_hΦpos : ∀ t, 0 ≤ t → ∀ A : Qubits n →L[ℂ] Qubits n, A.IsPositive → (Φ t A).IsPositive)
      (_hΦtr : ∀ t, 0 ≤ t → ∀ A : Qubits n →L[ℂ] Qubits n, tr (Φ t A) = tr A)
      (_hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
      (ρ₀ : Qubits n →L[ℂ] Qubits n) (_hρ₀ : IsDensity ρ₀)
      (_hsupp : specProj H₀ (lam / 2 * m) * ρ₀ * specProj H₀ (lam / 2 * m) = ρ₀)
      (_hint : ∀ t, 0 ≤ t → IntervalIntegrable
        (fun s => tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀)))
        MeasureTheory.volume 0 t)
      (_hmaster : ∀ t, 0 ≤ t → tr (D * Φ t ρ₀) - tr (D * ρ₀) =
        ∫ s in (0 : ℝ)..t, tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀)))
      (_hsize : (1 + Real.sqrt 3) * (2 * K₀ * m ^ α₀ * (1 + lam / 4 * m)) ≤
        Real.exp (kappa0 lam B * m / 4))
      (t : ℝ) (_ht₀ : 0 ≤ t) (_ht : t ≤ Real.exp (kappa0 lam B / 8 * m)),
      ‖tr (D * (Φ t ρ₀ - ρ₀))‖ ≤ Real.exp (-(kappa0 lam B / 8) * m)) :
    ‖tr (C.decObs E A * (Φ t ρ₀ - ρ₀))‖ ≤
      Real.exp (-(kappa0 (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) / 8) * n) := by
  have hlam : 0 < s * d₀ / 80 := by positivity
  have hB : 0 < max 1 ((r : ℝ) * Δ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨hD, hDH₀⟩ := hdec C E A hA hA₁
  have hloc : ∀ (S' : Finset (Fin n)) (T' : Qubits n →L[ℂ] Qubits n), S'.card ≤ r →
      SupportedOn T' S' → (C.decObs E A * T' - T' * C.decObs E A) *
        specProj (checkHam C) (16 * (s * d₀ / 80) * n) = 0 := fun S' T' hS hT' => by
    rw [tq_cut]
    exact hcomm C E Δ r hinc s d₀ hs hd₀ hsound hdist hn A hA S' hS T' hT'
  exact habs (checkHam C) (∑ j, v j) (C.decObs E A) (qb_checkHam_selfAdjoint C) hV n
    (tq_one_le hs hd₀ hn) _ (s * d₀ / 80) ε β K₀ α₀ hB hlam hK₀ hVn hε
    (tq_band C Δ r hinc v Sv hv) (tq_finrank_le n) hβ hD hDH₀
    (tq_comm_sum _ _ v fun j => hloc (Sv j) (v j) (hv j).2 (hv j).1) γ T S
    (fun u μ => hloc (ST u μ) (T u μ) (hT u μ).2 (hT u μ).1) htrace hrate Φ hΦpos hΦtr hΦgibbs
    ρ₀ hρ₀ hsupp hint hmaster hsize t ht₀ ht

/-- **Theorem 1.2(c)** on `n` qubits, from the decoded-observable statement (`hdec`), the exact
local commutator (`hcomm`) and the abstract closed-system storage estimate on `n` qubits
(`habs`). -/
theorem thm_1_2_c_qubits_of {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (Δ r : ℕ)
    (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hsound : C.Sound s)
    (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    {κ : Type v} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ s * d₀ / 80 / 4)
    (A : Qubits n →L[ℂ] Qubits n) (hA : C.codeProj * A * C.codeProj = A) (hA₁ : ‖A‖ ≤ 1)
    (ρ₀ : Qubits n →L[ℂ] Qubits n) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj (checkHam C) (s * d₀ / 80 / 2 * n) * ρ₀ *
      specProj (checkHam C) (s * d₀ / 80 / 2 * n) = ρ₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2))
    (hdec : ∀ (C' : CSSCode n mX mZ) (E' : C'.MinWeightReps) (A' : Qubits n →L[ℂ] Qubits n)
      (_hA : C'.codeProj * A' * C'.codeProj = A') (_hA₁ : ‖A'‖ ≤ 1),
      ‖C'.decObs E' A'‖ ≤ 1 ∧ C'.decObs E' A' * checkHam C' = checkHam C' * C'.decObs E' A')
    (hcomm : ∀ (C' : CSSCode n mX mZ) (E' : C'.MinWeightReps) (Δ' r' : ℕ)
      (_hinc : C'.IncidenceLe Δ') (s' d₀' : ℝ) (_hs : 0 < s') (_hd₀ : 0 < d₀')
      (_hsound : C'.Sound s') (_hdist : C'.DistAtLeast (d₀' * n))
      (_hn : 10 * ((r' : ℝ) * Δ' / s' + r') / d₀' < n)
      (A' : Qubits n →L[ℂ] Qubits n) (_hA : C'.codeProj * A' * C'.codeProj = A')
      (S' : Finset (Fin n)) (_hS : S'.card ≤ r') (T' : Qubits n →L[ℂ] Qubits n)
      (_hT : SupportedOn T' S'),
      (C'.decObs E' A' * T' - T' * C'.decObs E' A') *
        specProj (checkHam C') (s' * d₀' / 5 * n) = 0)
    (habs : ∀ (H₀ V D : Qubits n →L[ℂ] Qubits n) (_hH₀ : IsSelfAdjoint H₀)
      (_hV : IsSelfAdjoint V) (m : ℕ) (_hm : 1 ≤ m) (B lam ε : ℝ) (_hB : 0 < B)
      (_hlam : 0 < lam) (_hVn : ‖V‖ ≤ ε * m) (_hε : ε ≤ lam / 4) (_hband : HasBandwidth H₀ V B)
      (_hD : ‖D‖ ≤ 1) (_hDH₀ : D * H₀ = H₀ * D)
      (_hDV : (D * V - V * D) * specProj H₀ (16 * lam * m) = 0)
      (ρ₀ : Qubits n →L[ℂ] Qubits n) (_hρ₀ : IsDensity ρ₀)
      (_hsupp : specProj H₀ (lam / 2 * m) * ρ₀ * specProj H₀ (lam / 2 * m) = ρ₀) (t : ℝ)
      (_ht : |t| ≤ Real.exp (eta lam B * m / 2)),
      ‖tr (D * (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V)) * ρ₀ *
          NormedSpace.exp ((t * Complex.I) • (H₀ + V)) - ρ₀))‖ ≤
        (4 + 2 * ε * m) * Real.exp (-(eta lam B * m / 2))) :
    ‖tr (C.decObs E A * (NormedSpace.exp ((-(t * Complex.I)) • (checkHam C + ∑ j, v j)) * ρ₀ *
        NormedSpace.exp ((t * Complex.I) • (checkHam C + ∑ j, v j)) - ρ₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta (s * d₀ / 80) (max 1 ((r : ℝ) * Δ)) * n / 2)) := by
  have hlam : 0 < s * d₀ / 80 := by positivity
  have hB : 0 < max 1 ((r : ℝ) * Δ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨hD, hDH₀⟩ := hdec C E A hA hA₁
  have hDV : (C.decObs E A * (∑ j, v j) - (∑ j, v j) * C.decObs E A) *
      specProj (checkHam C) (16 * (s * d₀ / 80) * n) = 0 := by
    refine tq_comm_sum _ _ v fun j => ?_
    rw [tq_cut]
    exact hcomm C E Δ r hinc s d₀ hs hd₀ hsound hdist hn A hA (Sv j) (hv j).2 (v j) (hv j).1
  exact habs (checkHam C) (∑ j, v j) (C.decObs E A) (qb_checkHam_selfAdjoint C) hV n
    (tq_one_le hs hd₀ hn) _ (s * d₀ / 80) ε hB hlam hVn hε (tq_band C Δ r hinc v Sv hv) hD hDH₀
    hDV ρ₀ hρ₀ hsupp t ht

end PassiveMemory
