-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.MemoryGeneral
public import PassiveMemory.Proofs.ReachSampler
public import PassiveMemory.Proofs.SamplerChannel
public import PassiveMemory.Proofs.DetailedBalance
public import PassiveMemory.Proofs.MainLocal
public import PassiveMemory.Proofs.MainFiltered
public import PassiveMemory.Proofs.MainUnitary
public import PassiveMemory.Proofs.CkgMain
public import PassiveMemory.Proofs.PauliNoise
public import PassiveMemory.Proofs.PauliNoiseReach
public import PassiveMemory.Proofs.BarrierStorage
public import PassiveMemory.Proofs.BarrierFiltered
public import PassiveMemory.Proofs.BarrierUnitary
public import PassiveMemory.Proofs.BarrierLevel

/-!
# Storage for both decoders and all classes of dynamics

The storage theorems for the CSS codes with the minimum-weight decoder and for the stabilizer codes
with the reachability decoder, in the form `Memory.Robust`: for the local dynamics, the
Heisenberg-filtered dynamics, the quantum Gibbs samplers, and the unitary evolution. The two memories
have the properties `Memory.Regular` and `Memory.EnergyLe`, so slow mixing and the small gap follow.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace InnerProduct

namespace PassiveMemory

variable {n : ℕ}

/-- The terms of a perturbation with their supports. -/
theorem IsPerturbation.exists_terms {r : ℕ} {ε : ℝ} {V : Qubits n →L[ℂ] Qubits n}
    (h : IsPerturbation r ε V) : ∃ (κ : Type) (_ : Fintype κ) (v : κ → Qubits n →L[ℂ] Qubits n)
      (Sv : κ → Finset (Fin n)), (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) ∧ V = ∑ j, v j := by
  obtain ⟨-, -, κ, hκ, v, hv, rfl⟩ := h
  choose Sv hSv using hv
  exact ⟨κ, hκ, v, Sv, hSv, rfl⟩

/-- The Gibbs state is stationary under both samplers, by detailed balance. -/
theorem ckg_stationary {β : ℝ} (hβ : 0 < β) {H : Qubits n →L[ℂ] Qubits n}
    (hH : IsSelfAdjoint H) {ι : Type} [Fintype ι] {γ : ℝ → ℝ} {A : ι → Qubits n →L[ℂ] Qubits n} {r : ℕ}
    (hA : IsSamplerData r β γ A) : ckgGen β γ H A (gibbsState β H) = 0 := by
  have := h15_qubits_nontrivial n
  have hlo : ∀ x : Qubits n, -‖H‖ * ‖x‖ ^ 2 ≤ RCLike.re ⟪H x, x⟫_ℂ := fun x => by
    have h1 := neg_abs_le (RCLike.re ⟪H x, x⟫_ℂ)
    have h2 := h15_abs_re_inner_le H x
    linarith
  have hhi : ∀ x : Qubits n, RCLike.re ⟪H x, x⟫_ℂ ≤ ‖H‖ * ‖x‖ ^ 2 := fun x =>
    (le_abs_self _).trans (h15_abs_re_inner_le H x)
  have hσ := h15_gibbs_isDensity H hH hβ.le hlo hhi
  have hσlow := app_b_gibbs_lower_proof H hH n (tq_finrank_le n) β _ _ hβ.le hlo hhi
  have hsol := sampler_evolution_is_channel β hβ γ hA.1 H hH A 1 zero_le_one
  simp only [Complex.ofReal_one, one_smul] at hsol
  exact e4_stationary _ hσ _ hσlow _ _ (sampler_detailed_balance hβ hH hA) _
    (fun X t ht => (hsol.2 X t ht).1) (fun X t ht => (hsol.2 X t ht).2) fun t ht => (hsol.1 t ht).2

/-- `β ≥ 2 log 2 / λ > 0`. -/
theorem beta_pos {lam β : ℝ} (hlam : 0 < lam) (hβ : 2 * Real.log 2 / lam ≤ β) : 0 < β :=
  lt_of_lt_of_le (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) hlam) hβ

/-! ### CSS codes with the minimum-weight decoder -/

section CSS

variable {mX mZ : ℕ}

theorem css_regular (C : CSSCode n mX mZ) (R : C.MinWeightReps) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hdist : C.DistAtLeast (d₀ * n)) :
    (C.memory R Δ s d₀).Regular where
  dec_channel := (def_2_2_decoder_channel_proof C R).1
  dec_fix := (def_2_2_decoder_channel_proof C R).2.2.2
  proj := h15_codeProj_isStarProjection C
  window := css_window_codeProj C (a := s * d₀ / 80 / 2 * n) (by positivity)
  recovers := by
    rintro N ⟨ι, _, K, hK, rfl, hw⟩ τ hτ
    rw [sum_sandwich_apply]
    exact thm_1_1_pauli_noise_proof C R Δ hinc s d₀ hs hd₀ hdist K hw hK τ hτ

theorem css_energy (C : CSSCode n mX mZ) (R : C.MinWeightReps) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (s d₀ : ℝ) : (C.memory R Δ s d₀).EnergyLe Δ where
  selfAdjoint := qb_checkHam_selfAdjoint C
  nonneg x := ((app_b_check_bounds_proof Δ).1 mX mZ C hinc x).1
  le x := ((app_b_check_bounds_proof Δ).1 mX mZ C hinc x).2

end CSS

/-- Storage of a CSS memory under the local dynamics. -/
theorem css_local (Δ r rdyn : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      ∀ β, 2 * Real.log 2 / (s * d₀ / 80) ≤ β →
        (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rdyn) Δ)
          (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) := by
  obtain ⟨n₀, h0⟩ := thm_1_1_proof Δ r rdyn s d₀ K₀ α₀ hs hd₀ hK₀
  refine ⟨n₀, fun n hn mX mZ C R hC β hβ V hV Φ hD t ht0 ht => ?_⟩
  obtain ⟨hinc, hsound, hdist⟩ := hC
  obtain ⟨κ, _, v, Sv, hv, rfl⟩ := hV.exists_terms
  obtain ⟨ι, _, γ, T, Sj, hT, htr, hae, hsol⟩ := hD
  choose ST hST using hT
  exact Memory.stores_of_prep (css_regular C R Δ hinc s d₀ hs hd₀ hdist)
    (h0 n hn mX mZ C R hinc hsound hdist κ v Sv hv hV.1 _ β hV.2.1 le_rfl hβ ι γ T Sj ST hST htr
      (hae.mono fun u hu h => ⟨(hu h).1, (hu h).2.1⟩) (hae.mono fun u hu h => (hu h).2.2) Φ hsol.1
      (fun X t ht => (hsol.2 X t ht).1) (fun X t ht => (hsol.2 X t ht).2) t ht0 ht).2

/-- Storage of a CSS memory under the filtered dynamics. -/
theorem css_filtered (Δ r rA : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      ∀ β, 2 * Real.log 2 / (s * d₀ / 80) ≤ β →
        (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rA) Δ)
          (FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β) := by
  obtain ⟨n₀, h0⟩ := thm_1_2_a_proof Δ r rA s d₀ K₀ α₀ hs hd₀ hK₀
  refine ⟨n₀, fun n hn mX mZ C R hC β hβ V hV Φ hD t ht0 ht => ?_⟩
  obtain ⟨hinc, hsound, hdist⟩ := hC
  obtain ⟨κ, _, v, Sv, hv, rfl⟩ := hV.exists_terms
  obtain ⟨L, Ld, hfix, hdual, hae, hsol⟩ := hD
  exact Memory.stores_of_prep (css_regular C R Δ hinc s d₀ hs hd₀ hdist)
    (h0 n hn mX mZ C R hinc hsound hdist κ v Sv hv hV.1 _ β hV.2.1 le_rfl hβ Φ L Ld hsol.1 hfix hdual
      (fun X t ht => (hsol.2 X t ht).1) (fun X t ht => (hsol.2 X t ht).2) hae t ht0 ht).2

/-- Storage of a CSS memory under the Gibbs samplers. -/
theorem css_sampler (Δ r rA : ℕ) (s d₀ c₀ β : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β) :
    ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rA) Δ)
        (SamplerDynamics rA ((n : ℝ) ^ c₀) β) := by
  have hβ0 : 0 < β := beta_pos (by positivity) hβ
  obtain ⟨n₀, h0⟩ := thm_1_2_b_ckg_proof Δ r rA s d₀ β c₀ hs hd₀ hβ
  refine ⟨n₀, fun n hn mX mZ C R hC V hV Φ hD t ht0 ht => ?_⟩
  obtain ⟨hinc, hsound, hdist⟩ := hC
  obtain ⟨κ, _, v, Sv, hv, rfl⟩ := hV.exists_terms
  obtain ⟨ι, _, γ, A, κc, hA, hκ, hκn, rfl⟩ := hD
  have hH : IsSelfAdjoint (checkHam C + ∑ j, v j) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) (qb_checkHam_selfAdjoint C) hV.1
  have hsol := sampler_evolution_is_channel β hβ0 γ hA.1 _ hH A κc hκ.le
  exact Memory.stores_of_prep (css_regular C R Δ hinc s d₀ hs hd₀ hdist)
    (h0 n hn mX mZ C R hinc hsound hdist κ v Sv hv hV.1 _ hV.2.1 le_rfl ι A hA.2.1 hA.2.2 γ hA.1 κc hκ
      hκn (ckg_stationary hβ0 hH hA) _ hsol.1 (fun X t ht => (hsol.2 X t ht).1)
      (fun X t ht => (hsol.2 X t ht).2) t ht0 ht).2

/-- Storage of a CSS memory under the unitary evolution. -/
theorem css_unitary (Δ r : ℕ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (n mX mZ : ℕ)
    (C : CSSCode n mX mZ) (R : C.MinWeightReps) (hC : C.IsGood Δ s d₀)
    (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n) : (C.memory R Δ s d₀).RobustUnitary r Δ := by
  intro ε hε V hV t ht
  obtain ⟨hinc, hsound, hdist⟩ := hC
  obtain ⟨κ, _, v, Sv, hv, rfl⟩ := hV.exists_terms
  exact Memory.stores_of_prep (css_regular C R Δ hinc s d₀ hs hd₀ hdist)
    (thm_1_2_c_proof C R Δ r hinc s d₀ hs hd₀ hsound hdist hn v Sv hv hV.1 ε hV.2.1 hε t ht).1

/-! ### Stabilizer codes with the reachability decoder -/

section Stabilizer

variable {m : ℕ}

theorem stab_regular (S : StabCode n m) (Δ rs : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ) (hb : 0 < b)
    (hbar : S.BarrierAtLeast (b * n))
    (hn : 1 + ⌈max (4 * ((rs : ℝ) * Δ + 1) / b) (max 1 ((rs : ℝ) * Δ) / (b / 32))⌉₊ ≤ n)
    (R : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n) (hτ₀ : IsDensity τ₀) :
    (S.memory Δ b R τ₀).Regular := by
  obtain ⟨hlow, hgt, -⟩ := sec_7_level_proof S Δ rs b hb hbar hn
  obtain ⟨hchan, -, hfix, -⟩ := def_7_1_reach_decoder_proof S _ R τ₀ hτ₀
  have hlow' : b / 32 / 2 * n ≤ ⌊3 * b * n / 4⌋₊ := by
    have h1 : 0 ≤ (rs : ℝ) * Δ := by positivity
    have h2 : 0 ≤ b * n := by positivity
    linarith
  refine ⟨hchan, hfix, e4_sector_isStarProjection S,
    h16_window_code S (b / 32 / 2 * n) (by positivity), ?_⟩
  rintro N ⟨ι, _, K, hK, rfl, hw⟩ τ hτ
  rw [sum_sandwich_apply]
  exact thm_1_4_pauli_noise_proof S Δ hinc b hb _ hlow' hgt R τ₀ K hw hK τ hτ

theorem stab_energy (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (hnt : ∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) (b : ℝ) (R : S.ReachReps ⌊3 * b * n / 4⌋₊)
    (τ₀ : Qubits n →L[ℂ] Qubits n) : (S.memory Δ b R τ₀).EnergyLe Δ where
  selfAdjoint := ss_ham_selfAdjoint S
  nonneg x := ((app_b_check_bounds_proof Δ).2 m S hinc hnt x).1
  le x := ((app_b_check_bounds_proof Δ).2 m S hinc hnt x).2

end Stabilizer

/-- The size `n_loc^bar`. -/
theorem exists_level (Δ rs : ℕ) (b : ℝ) : ∃ N : ℕ, ∀ n ≥ N,
    1 + ⌈max (4 * ((rs : ℝ) * Δ + 1) / b) (max 1 ((rs : ℝ) * Δ) / (b / 32))⌉₊ ≤ n :=
  ⟨_, fun _ hn => hn⟩

/-- Storage of a stabilizer memory under the local dynamics. -/
theorem stab_local (Δ r rdyn : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊)
      (τ₀ : Qubits n →L[ℂ] Qubits n), S.IncidenceLe Δ → S.BarrierAtLeast (b * n) → IsDensity τ₀ →
      S.sector 0 * τ₀ * S.sector 0 = τ₀ → ∀ β, 2 * Real.log 2 / (b / 32) ≤ β →
        (S.memory Δ b R τ₀).Robust r ((S.memory Δ b R τ₀).rate (max r rdyn) Δ)
          (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) := by
  obtain ⟨n₀, h0⟩ := thm_1_4_proof Δ r rdyn b K₀ α₀ hb hK₀
  obtain ⟨n₁, h1⟩ := exists_level Δ 0 b
  refine ⟨max n₀ n₁, fun n hn m S R τ₀ hinc hbar hτ₀ hτ₀c β hβ V hV Φ hD t ht0 ht => ?_⟩
  obtain ⟨κ, _, v, Sv, hv, rfl⟩ := hV.exists_terms
  obtain ⟨ι, _, γ, T, Sj, hT, htr, hae, hsol⟩ := hD
  choose ST hST using hT
  exact Memory.stores_of_prep (stab_regular S Δ 0 hinc b hb hbar (h1 n (le_of_max_le_right hn)) R τ₀ hτ₀)
    (h0 n (le_of_max_le_left hn) m S hinc hbar R τ₀ hτ₀ hτ₀c κ v Sv hv hV.1 _ β hV.2.1 le_rfl hβ ι γ T
      Sj ST hST htr (hae.mono fun u hu h => ⟨(hu h).1, (hu h).2.1⟩)
      (hae.mono fun u hu h => (hu h).2.2) Φ hsol.1
      (fun X t ht => (hsol.2 X t ht).1) (fun X t ht => (hsol.2 X t ht).2) t ht0 ht).2

/-- Storage of a stabilizer memory under the filtered dynamics. -/
theorem stab_filtered (Δ r rA : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊)
      (τ₀ : Qubits n →L[ℂ] Qubits n), S.IncidenceLe Δ → S.BarrierAtLeast (b * n) → IsDensity τ₀ →
      S.sector 0 * τ₀ * S.sector 0 = τ₀ → ∀ β, 2 * Real.log 2 / (b / 32) ≤ β →
        (S.memory Δ b R τ₀).Robust r ((S.memory Δ b R τ₀).rate (max r rA) Δ)
          (FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β) := by
  obtain ⟨n₀, h0⟩ := thm_1_4_a_proof Δ r rA b K₀ α₀ hb hK₀
  obtain ⟨n₁, h1⟩ := exists_level Δ 0 b
  refine ⟨max n₀ n₁, fun n hn m S R τ₀ hinc hbar hτ₀ hτ₀c β hβ V hV Φ hD t ht0 ht => ?_⟩
  obtain ⟨κ, _, v, Sv, hv, rfl⟩ := hV.exists_terms
  obtain ⟨L, Ld, hfix, hdual, hae, hsol⟩ := hD
  exact Memory.stores_of_prep (stab_regular S Δ 0 hinc b hb hbar (h1 n (le_of_max_le_right hn)) R τ₀ hτ₀)
    (h0 n (le_of_max_le_left hn) m S hinc hbar R τ₀ hτ₀ hτ₀c κ v Sv hv hV.1 _ β hV.2.1 le_rfl hβ Φ L Ld
      hsol.1 hfix hdual (fun X t ht => (hsol.2 X t ht).1) (fun X t ht => (hsol.2 X t ht).2) hae t
      ht0 ht).2

/-- Storage of a stabilizer memory with nontrivial checks under the Gibbs samplers. -/
theorem stab_sampler (Δ r rA : ℕ) (b c₀ β : ℝ) (hb : 0 < b)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊)
      (τ₀ : Qubits n →L[ℂ] Qubits n), S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → IsDensity τ₀ → S.sector 0 * τ₀ * S.sector 0 = τ₀ →
        (S.memory Δ b R τ₀).Robust r ((S.memory Δ b R τ₀).rate (max r rA) Δ)
          (SamplerDynamics rA ((n : ℝ) ^ c₀) β) := by
  have hβ0 : 0 < β := beta_pos (by positivity) hβ
  obtain ⟨n₀, h0⟩ := sampler_storage_reach Δ r rA b β c₀ hb hβ
  obtain ⟨n₁, h1⟩ := exists_level Δ 0 b
  refine ⟨max n₀ n₁, fun n hn m S R τ₀ hinc hbar hnt hτ₀ hτ₀c V hV Φ hD t ht0 ht => ?_⟩
  obtain ⟨κ, _, v, Sv, hv, rfl⟩ := hV.exists_terms
  obtain ⟨ι, _, γ, A, κc, hA, hκ, hκn, rfl⟩ := hD
  have hH : IsSelfAdjoint (S.ham + ∑ j, v j) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) (ss_ham_selfAdjoint S) hV.1
  have hsol := sampler_evolution_is_channel β hβ0 γ hA.1 _ hH A κc hκ.le
  exact Memory.stores_of_prep (stab_regular S Δ 0 hinc b hb hbar (h1 n (le_of_max_le_right hn)) R τ₀ hτ₀)
    (h0 n (le_of_max_le_left hn) m S hinc hbar hnt R τ₀ hτ₀ hτ₀c κ v Sv hv hV.1 _ hV.2.1 le_rfl ι A
      hA.2.1 hA.2.2 γ hA.1 κc hκ hκn (ckg_stationary hβ0 hH hA) _ hsol.1
      (fun X t ht => (hsol.2 X t ht).1) (fun X t ht => (hsol.2 X t ht).2) t ht0 ht).2

/-- Storage of a stabilizer memory under the unitary evolution, for every `n ≥ n_loc^bar`. -/
theorem stab_unitary (Δ r : ℕ) (b : ℝ) (hb : 0 < b) (n m : ℕ) (S : StabCode n m)
    (R : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n) (hinc : S.IncidenceLe Δ)
    (hbar : S.BarrierAtLeast (b * n)) (hτ₀ : IsDensity τ₀) (hτ₀c : S.sector 0 * τ₀ * S.sector 0 = τ₀)
    (hn : 1 + ⌈max (4 * ((r : ℝ) * Δ + 1) / b) (max 1 ((r : ℝ) * Δ) / (b / 32))⌉₊ ≤ n) :
    (S.memory Δ b R τ₀).RobustUnitary r Δ := by
  intro ε hε V hV t ht
  obtain ⟨κ, _, v, Sv, hv, rfl⟩ := hV.exists_terms
  obtain ⟨hlow, hgt, -⟩ := sec_7_level_proof S Δ r b hb hbar hn
  exact Memory.stores_of_prep (stab_regular S Δ r hinc b hb hbar hn R τ₀ hτ₀)
    (thm_1_4_c_proof S Δ r hinc b hb ((Nat.le_add_right 1 _).trans hn) _ hlow hgt R τ₀ hτ₀ hτ₀c v Sv hv
      hV.1 ε hV.2.1 hε t ht).1

end PassiveMemory
