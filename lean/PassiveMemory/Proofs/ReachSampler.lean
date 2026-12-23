-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.BarrierLevel
public import PassiveMemory.Proofs.BarrierSampler
public import PassiveMemory.Proofs.BarrierMixing
public import PassiveMemory.Proofs.CkgAssembly
public import PassiveMemory.Proofs.CkgCoherent
public import PassiveMemory.Proofs.CkgDissipative

/-!
# Propositions 5.5 and 5.6 for the reachability decoder, and storage under the constructed sampler

The abstract forms `d55a_main` and `p6_comm_B` hold for every operator `D` with `‖D‖ ≤ 1`,
`[H₀, D] = 0` and `[D, T] P_{16 λ n} = 0` for the perturbation and the jump operators. The
reachability decoder has these properties (`h16_decoder_props`) with `λ = b / 32`. The checks are
nontrivial Pauli strings, which gives `‖H‖ ≤ (Δ + ε₀) n`.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace

/-- The coherent term satisfies `‖B_γ‖ ≤ 2 log(2 + β ‖H‖)` for every self-adjoint `H`. -/
theorem rs_coherent_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 < β)
    (γ : ℝ → ℝ) (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E) (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) :
    ‖ckgCoherent β γ H A‖ ≤ 2 * Real.log (2 + β * ‖H‖) := by
  have hK1 := d56_K_norm β hβ γ hγm hγ _ hH A hA
  have hB' : ckgCoherent β γ H A = _ :=
    d56_coherent_time _ β hβ (d56_heis_expand _ hH).1 (d56_heis_expand _ hH).2 (ckgK β γ H A)
  obtain ⟨hint, hle⟩ := d56_log_bound β ‖H‖ hβ (norm_nonneg _)
  rw [hB']
  exact (MeasureTheory.norm_integral_le_of_norm_le hint
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht => p6_norm_F hH hK1 hβ t ht)).trans hle

variable {n m : ℕ}

/-- The check Hamiltonian of a stabilizer code with nontrivial checks and incidence at most `Δ` has
norm at most `Δ n`. -/
theorem rs_norm_ham_le (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (hnt : ∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) : ‖S.ham‖ ≤ (Δ : ℝ) * n := by
  have hsa := ss_ham_selfAdjoint S
  have hb := (app_b_check_bounds_proof (n := n) Δ).2 m S hinc hnt
  have h0 : 0 ≤ S.ham := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    exact ⟨hsa, fun x => (hb x).1⟩
  refine (CStarAlgebra.norm_le_iff_le_algebraMap S.ham (by positivity) h0).2 ?_
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all _)).sub hsa, fun x => ?_⟩
  have hx : RCLike.re ⟪(algebraMap ℝ (Qubits n →L[ℂ] Qubits n) ((Δ : ℝ) * n)) x, x⟫_ℂ =
      (Δ : ℝ) * n * ‖x‖ ^ 2 := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (Qubits n →L[ℂ] Qubits n),
      Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self,
      inner_smul_left, Complex.coe_algebraMap, Complex.conj_ofReal, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, _root_.sub_apply, inner_sub_left,
    map_sub, hx]
  linarith [(hb x).2]

/-- The norm bound `‖H₀ + V‖ ≤ (Δ + λ') n` for a perturbation with `‖V‖ ≤ ε n`, `ε ≤ λ'`. -/
theorem rs_norm_ham_add_le (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (hnt : ∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) (V : Qubits n →L[ℂ] Qubits n) (ε lam : ℝ)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam) : ‖S.ham + V‖ ≤ ((Δ : ℝ) + lam) * n := by
  have h1 := rs_norm_ham_le S Δ hinc hnt
  have h2 : ε * n ≤ lam * n := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)
  calc ‖S.ham + V‖ ≤ ‖S.ham‖ + ‖V‖ := norm_add_le _ _
    _ ≤ (Δ : ℝ) * n + lam * n := by linarith
    _ = ((Δ : ℝ) + lam) * n := by ring

/-- **Propositions 5.5 and 5.6 for the reachability decoder** at a level `E_*` with
`b n / 2 + r_* Δ ≤ E_* < E_bar`: for the decoded observable `D = (𝒟_reach† ⊗ id_R)(A)` of a
contraction `A`, `‖Φ_γ†(D)‖ ≤ 2`, `‖Φ_γ†(D) Q_{5λ/2}‖ ≤ 200 (1 + λ/4)² (1 + β)² n² e^{-η n / 2}`, and
`‖[D, B_γ] Q_{5λ/2}‖ ≤ C_β n³ e^{-η n}` with the explicit constant `p6_const`. -/
theorem sampler_bounds_reach (S : StabCode n m) (Δ rs : ℕ) (hinc : S.IncidenceLe Δ)
    (hnt : ∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) (b β : ℝ) (hb : 0 < b) (hβ : 0 < β) (hn : 1 ≤ n)
    (Estar : ℕ) (hlow : b / 2 * n + (rs : ℝ) * Δ ≤ Estar) (hbar : S.BarrierGt Estar)
    (hBn : max 1 ((rs : ℝ) * Δ) ≤ b / 32 * n)
    (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n) (hτ₀ : IsDensity τ₀)
    {κ : Type} [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n))
    (hv : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ rs) (hV : IsSelfAdjoint (∑ j, v j))
    (ε : ℝ) (hVn : ‖∑ j, v j‖ ≤ ε * n) (hε : ε ≤ b / 32 / 4)
    {ι : Type} [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n) (hA : IsJumpFamily A)
    (hAsupp : ∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rs)
    (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (Ao : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (hAo : ‖Ao‖ ≤ 1) :
    ‖ampl (ckgDissipatorDual β γ (S.ham + ∑ j, v j) A) R
        (ampl (S.reachDecDual Estar Rp τ₀) R Ao)‖ ≤ 2 ∧
      ‖ampl (ckgDissipatorDual β γ (S.ham + ∑ j, v j) A) R
            (ampl (S.reachDecDual Estar Rp τ₀) R Ao) *
          (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
        200 * (1 + b / 32 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 *
          Real.exp (-(eta (b / 32) (max 1 ((rs : ℝ) * Δ))) * n / 2) ∧
      ‖(ampl (S.reachDecDual Estar Rp τ₀) R Ao *
              (ckgCoherent β γ (S.ham + ∑ j, v j) A).rTensor R -
            (ckgCoherent β γ (S.ham + ∑ j, v j) A).rTensor R *
              ampl (S.reachDecDual Estar Rp τ₀) R Ao) *
          (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
        p6_const ((Δ : ℝ) + b / 32 / 4) (b / 32) (eta (b / 32) (max 1 ((rs : ℝ) * Δ))) β *
          (n : ℝ) ^ 3 * Real.exp (-(eta (b / 32) (max 1 ((rs : ℝ) * Δ))) * n) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hlam : 0 < b / 32 := by positivity
  have hB : 0 < max 1 ((rs : ℝ) * Δ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hH₀ := ss_ham_selfAdjoint S
  obtain ⟨⟨σ, hσ⟩, hAsum⟩ := hA
  choose SA hSA using hAsupp
  obtain ⟨hD, hDH, hDV, hDT⟩ := h16_decoder_props S Δ rs hinc b Estar hlow hbar Rp τ₀ hτ₀ v Sv hv
    (fun _ : ℝ => A) (fun _ => SA) (fun _ a => hSA a) R Ao hAo
  have hDA := fun a => hDT 0 a
  have hAb : ∀ a, HasBandwidth S.ham (A a) (max 1 ((rs : ℝ) * Δ)) := fun a => by
    have h := h16_band S Δ rs hinc (fun _ : Unit => A a) (fun _ => SA a) (fun _ => hSA a)
    simpa using h
  have hAdb : ∀ a, HasBandwidth S.ham (star (A a)) (max 1 ((rs : ℝ) * Δ)) := fun a => by
    rw [← hσ a]
    exact hAb (σ a)
  have hDAd : ∀ a, (ampl (S.reachDecDual Estar Rp τ₀) R Ao * (star (A a)).rTensor R -
      (star (A a)).rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R Ao) *
        (specProj S.ham (16 * (b / 32) * n)).rTensor R = 0 := fun a => by
    rw [← hσ a]
    exact hDA (σ a)
  have hband := h16_band S Δ rs hinc v Sv hv
  have hEmin : ∀ x : Qubits n, -(ε * n) * ‖x‖ ^ 2 ≤ (⟪x, (S.ham + ∑ j, v j) x⟫_ℂ).re := fun x => by
    have h := e4_form_lo S Δ hinc hnt (∑ j, v j) ε hVn x
    rwa [← inner_re_symm] at h
  have heta : 0 ≤ eta (b / 32) (max 1 ((rs : ℝ) * Δ)) := by
    unfold eta
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  obtain ⟨h1, h2⟩ := d55a_main S.ham (∑ j, v j) hH₀ hV n hn (max 1 ((rs : ℝ) * Δ)) (b / 32) ε β hB
    hlam hBn hVn hε hband hβ hEmin A hAsum hAb hAdb γ hγ R _ hD hDH hDV hDA hDAd
  refine ⟨h1, h2.trans ?_, ?_⟩
  · have hee : Real.exp (-(eta (b / 32) (max 1 ((rs : ℝ) * Δ))) * n) ≤
        Real.exp (-(eta (b / 32) (max 1 ((rs : ℝ) * Δ))) * n / 2) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ eta (b / 32) (max 1 ((rs : ℝ) * Δ)) * n := mul_nonneg heta (Nat.cast_nonneg _)
      linarith
    exact d55a_final (b / 32) ε β _ _ n hn hlam (h3_eps_nonneg _ hn hVn) hε hβ
      (Real.exp_pos _).le hee
  · obtain ⟨hγm, hγb⟩ := ca_gamma_props hβ hγ
    exact p6_comm_B S.ham (∑ j, v j) hH₀ hV n hn _ (b / 32) ε hB hlam hBn hVn hε hband A hAsum hAb
      hAdb R _ hD hDH hDV hDA hDAd β hβ γ hγm hγb _ (by positivity)
      (rs_norm_ham_add_le S Δ hinc hnt _ ε _ hVn hε)

/-- **Theorem 1.4 for the Gibbs samplers themselves**: storage of a stabilizer code with a linear
Pauli energy barrier, decoded by the reachability decoder, under `κ ℒ_β` with `ℒ_β` constructed from
`H = H₀ + V`. The only input is the stationarity `ℒ_β(σ_β) = 0`. -/
theorem sampler_storage_reach (Δ r rA : ℕ) (b β c₀ : ℝ) (hb : 0 < b) (hβ : 2 * Real.log 2 / (b / 32) ≤ β) :
    ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) →
      ∀ (Rp : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n), IsDensity τ₀ →
        S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
        (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
      ∀ γ : ℝ → ℝ, (γ = gammaG β ∨ γ = gammaM β) →
      ∀ κc : ℝ, 0 < κc → κc ≤ (n : ℝ) ^ c₀ →
        ckgGen β γ (S.ham + ∑ j, v j) A (gibbsState β (S.ham + ∑ j, v j)) = 0 →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => ((κc : ℂ) • ckgGen β γ (S.ham + ∑ j, v j) A) (Φ u X))
            MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, ((κc : ℂ) • ckgGen β γ (S.ham + ∑ j, v j) A) (Φ u X)) →
      ∀ t : ℝ, 0 ≤ t →
        t ≤ Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n) →
        (∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
          [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
          ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
          DiamondLe
            (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
              S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ Φ t ∘ₗ sandwich W W - LinearMap.id)
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n))) ∧
        ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
          [CompleteSpace K] (𝓕 : SuperOp K (Qubits n)), IsChannel 𝓕 →
          (∀ τ : K →L[ℂ] K, specProj S.ham (b / 32 / 2 * n) * 𝓕 τ *
            specProj S.ham (b / 32 / 2 * n) = 𝓕 τ) →
          DiamondLe (S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ Φ t ∘ₗ 𝓕 -
              S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀ ∘ₗ 𝓕)
            (Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) := by
  have hlam : 0 < b / 32 := by positivity
  have hβpos : 0 < β :=
    lt_of_lt_of_le (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) hlam) hβ
  have heta : 0 ≤ eta (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) := by
    unfold eta
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hCβ : 0 ≤ p6_const ((Δ : ℝ) + b / 32 / 4) (b / 32)
      (eta (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) β :=
    p6_const_nonneg (by positivity) hlam.le heta hβpos
  obtain ⟨n₁, hn₁⟩ := thm_1_4_b_proof Δ r rA b β c₀ 2 200 _ hb hβ (by norm_num) (by norm_num) hCβ
  refine ⟨max n₁ (1 + ⌈max (4 * (((max r rA : ℕ) : ℝ) * Δ + 1) / b)
    (max 1 (((max r rA : ℕ) : ℝ) * Δ) / (b / 32))⌉₊), ?_⟩
  intro n hn m S hinc hbar hnt Rp τ₀ hτ₀ hτ₀c κ _ v Sv hv hV ε hVn hε ι _ A hA hAsupp γ hγ κc hκc
    hκcn hstat Φ hΦ hint hgen t ht₀ ht
  have hn' := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := (Nat.le_add_right 1 _).trans hn'
  obtain ⟨hlow, hbarr, hBn⟩ := sec_7_level_proof S Δ (max r rA) b hb hbar hn'
  have hv' : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ max r rA :=
    fun j => ⟨(hv j).1, (hv j).2.trans (le_max_left _ _)⟩
  have hAsupp' : ∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ max r rA := fun a => by
    obtain ⟨Sa, h1, h2⟩ := hAsupp a
    exact ⟨Sa, h1, h2.trans (le_max_right _ _)⟩
  obtain ⟨hγm, hγb⟩ := ca_gamma_props hβpos hγ
  have hH := rs_norm_ham_add_le S Δ hinc hnt (∑ j, v j) ε (b / 32 / 4) hVn hε
  have hBγ : ‖ckgCoherent β γ (S.ham + ∑ j, v j) A‖ ≤
      2 * Real.log (2 + β * ((Δ : ℝ) + b / 32 / 4) * n) := by
    refine (rs_coherent_norm β hβpos γ hγm hγb _ ((ss_ham_selfAdjoint S).add hV) A hA.2).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log
        (add_pos_of_pos_of_nonneg two_pos (mul_nonneg hβpos.le (norm_nonneg _))) ?_) zero_le_two)
    have := mul_le_mul_of_nonneg_left hH hβpos.le
    linarith
  exact hn₁ n ((le_max_left _ _).trans hn) m S hinc hbar Rp τ₀ hτ₀ hτ₀c κ v Sv hv hV ε hVn hε
    ((κc : ℂ) • ckgGen β γ (S.ham + ∑ j, v j) A) ((κc : ℂ) • ckgGenDual β γ (S.ham + ∑ j, v j) A)
    (ckgDissipatorDual β γ (S.ham + ∑ j, v j) A) (ckgCoherent β γ (S.ham + ∑ j, v j) A) κc hκc hκcn
    ((ca_isTraceDual_ckgGen β γ _ A).smul _) (fun X => rfl)
    (by rw [LinearMap.smul_apply, hstat, smul_zero]) hBγ
    (fun R _ _ _ Ao hAo => sampler_bounds_reach S Δ (max r rA) hinc hnt b β hb hβpos hn1 _ hlow hbarr hBn Rp τ₀
      hτ₀ v Sv hv' hV ε hVn hε A hA hAsupp' γ hγ R Ao hAo)
    Φ hΦ hint hgen t ht₀ ht

end PassiveMemory
