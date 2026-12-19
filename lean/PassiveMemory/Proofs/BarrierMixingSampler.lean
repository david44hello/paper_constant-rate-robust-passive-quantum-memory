-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Mixing
public import PassiveMemory.Defs.Stabilizer
public import PassiveMemory.Proofs.BarrierSampler
public import PassiveMemory.Proofs.BarrierMixing
public import PassiveMemory.Proofs.Mixing
public import PassiveMemory.Proofs.KmsGap
public import PassiveMemory.Proofs.GibbsLower
public import PassiveMemory.Proofs.Sizes

/-!
# Mixing times and the KMS gap for Gibbs samplers on codes with a linear Pauli energy barrier

The last sentence of Theorem 1.4 for the exact Gibbs samplers (the analogue of Theorem 1.2(b)): for
a Pauli stabilizer code with a linear Pauli energy barrier, decoded by the reachability decoder,
the exponential mixing-time lower bound and the collapse of the KMS spectral gap of
Theorem 1.3(ii)–(iii) hold for every time-independent generator `L = κ ℒ` whose adjoint has the
form `κ (i [B_γ, ·] + Φ_γ†)` and satisfies the bounds of Propositions 5.5 and 5.6. In both
statements the storage bound of Theorem 1.4 for this class is not a hypothesis but is derived.

* Mixing times. The storage bound gives `‖𝒟_W ∘ Φ_t ∘ ℰ_W - id‖_◇ ≤ e^{-c n}` for
  `0 ≤ t ≤ e^{c n}`, with `ℰ_W(τ) = W τ W†` and `𝒟_W(τ) = W† 𝒟_reach(τ) W`. The decoder `𝒟_W` is a
  trace-norm contraction and `ℰ_W` maps states to states, so the abstract mixing bound applies with
  `δ = e^{-c n}` and `T = e^{c n}`.
* KMS gap. KMS detailed balance contains the trace duality of `L` and `L†`; together with the
  trace preservation of the channels `Φ_t` it gives `L(σ_β) = 0`, so stationarity of the Gibbs
  state is not assumed. At `T = e^{c n}` one of two orthonormal codewords is at trace distance
  `≥ 1/2` from the Gibbs state, the Gibbs state satisfies `σ ≥ e^{-C}` with
  `C = n log 2 + β (Δ + 2 ε) n`, and the abstract gap bound `gap ≤ (C/2 + log 2) / T` is at most
  `e^{-c'' n}` for every `c'' < c` once `n` is large.

The bounds of Propositions 5.5 and 5.6 are stated for the decoded observables of the reachability
decoder, which depends on a choice of reaching representatives and of a reference state; these two
choices therefore remain in both statements.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace TensorProduct

/-! ### Theorem 1.4 for Gibbs samplers: the exponential mixing-time lower bound -/

/-- **Theorem 1.4**, last sentence, for exact Gibbs samplers (the analogue of Theorem 1.2(b)): the
exponential mixing-time lower bound of Theorem 1.3(ii). For constants `Δ, r, r_A, b`, a fixed
`β ≥ 2 log 2 / λ` (`λ = b/32`), `c₀` and the constants `C_b`, `C₁`, `C_β` of Propositions 5.5
and 5.6, there is a size `n₂` such that for every `n ≥ n₂`: for every Pauli stabilizer code with
qubit incidence at most `Δ` and `E_bar ≥ b n`, reachability decoder at the level `E_* = ⌊3 b n / 4⌋`
with a reference logical state `τ₀`, perturbation `V`, and evolution by channels `Φ_t` solving the
master equation of a time-independent generator `L = κ ℒ` with `L(σ_β) = 0` and the bounds of
Propositions 5.5 and 5.6, all exactly as in `thm_1_4_b`; for every encoding isometry `W` onto the
code space (`W† W = 1`, `W W† = Π₀`) and any two orthonormal logical vectors `x`, `y`; with
`c = κ₀ / 8` the exponent of `thm_1_4_b` and `ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`.
The decoder stays in the statement because the bounds of Propositions 5.5 and 5.6 are stated for
its decoded observables. -/
theorem thm_1_4_mixing_sampler_proof (Δ r rA : ℕ) (b β c₀ Cb C₁ Cβ : ℝ) (hb : 0 < b)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁) (hCβ : 0 ≤ Cβ) :
    ∃ n₂ : ℕ, ∀ n : ℕ, n₂ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      ∀ (Rp : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n), IsDensity τ₀ →
        S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (L Ld Φd : SuperOp (Qubits n) (Qubits n)) (Bγ : Qubits n →L[ℂ] Qubits n) (κc : ℝ),
        0 < κc → κc ≤ (n : ℝ) ^ c₀ → IsTraceDual L Ld →
        (∀ X : Qubits n →L[ℂ] Qubits n,
          Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X)) →
        L (gibbsState β (S.ham + ∑ j, v j)) = 0 →
        ‖Bγ‖ ≤ Cb * Real.log (2 + β * ((Δ : ℝ) + b / 32 / 4) * n) →
        (∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
          (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖A‖ ≤ 1 →
            ‖ampl Φd R (ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A)‖ ≤ 2 ∧
            ‖ampl Φd R (ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A) *
                (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
              C₁ * (1 + b / 32 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 *
                Real.exp (-(eta (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n / 2) ∧
            ‖(ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A * Bγ.rTensor R -
                  Bγ.rTensor R * ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A) *
                (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
              Cβ * (n : ℝ) ^ 3 *
                Real.exp (-(eta (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n)) →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
      ∀ x y : Lg, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 →
        (∀ t : ℝ, 0 ≤ t →
          t ≤ Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n) →
          2 * (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) ≤
            traceNorm (Φ t (sandwich W W ((innerSL ℂ x).smulRight x)) -
              Φ t (sandwich W W ((innerSL ℂ y).smulRight y)))) ∧
        ∀ (σ : Qubits n →L[ℂ] Qubits n) (εm : ℝ),
          εm < (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) * n)) /
            2 →
          ENNReal.ofReal
              (Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n)) ≤
            tmixTr Φ σ εm ∧ tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm := by
  obtain ⟨n₂, h0⟩ := thm_1_4_b_proof Δ r rA b β c₀ Cb C₁ Cβ hb hβ hCb hC₁ hCβ
  refine ⟨n₂, fun n hn m S hinc hbar Rp τ₀ hτ₀ hτ₀c κ _ v Sv hv hV ε hVn hε L Ld Φd Bγ κc hκc
    hκcn hdual hLd hstat hBγ hP Φ hΦ hint hgen Lg _ _ _ _ W hW hWW x y hx hy hxy => ?_⟩
  have hstore := h0 n hn m S hinc hbar Rp τ₀ hτ₀ hτ₀c κ v Sv hv hV ε hVn hε L Ld Φd Bγ κc hκc
    hκcn hdual hLd hstat hBγ hP Φ hΦ hint hgen
  exact thm_1_3_ii_proof Φ
    (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
      S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀)
    (sandwich W W)
    (e4_dec_contr W hW (h15_traceNorm_map_le (def_7_1_reach_decoder_proof S _ Rp τ₀ hτ₀).1))
    (fun τ hτ => (isChannel_sandwich_of_isometry W hW).map_isDensity hτ) _ _ (Real.exp_pos _).le
    (fun t ht0 htT => by rw [LinearMap.comp_assoc]; exact (hstore t ht0 htT).1 Lg W hW hWW)
    x y hx hy hxy

/-! ### Theorem 1.4 for Gibbs samplers: the collapse of the KMS spectral gap -/

/-- **Theorem 1.4**, last sentence, for exact Gibbs samplers (the analogue of Theorem 1.2(b)): the
exponentially small KMS spectral gap of Theorem 1.3(iii). Fix constants `Δ, r, r_A, b`, an inverse
temperature `β ≥ β₀ = 2 log 2 / λ` (`λ = b/32`), `c₀`, the constants `C_b`, `C₁`, `C_β` of
Propositions 5.5 and 5.6, and any `c'' < c` (`c = κ₀ / 8` the exponent of `thm_1_4_b`). There is a
size `n₃` such that for every `n ≥ n₃`: for every Pauli stabilizer code on `n` qubits with qubit
incidence at most `Δ`, nontrivial checks (`C_a ≠ ± I`), Pauli energy barrier `E_bar ≥ b n` and a
code space of dimension at least two (`k ≥ 1`), with reachability decoder at the level
`E_* = ⌊3 b n / 4⌋` and a reference logical state `τ₀`; every perturbation `V = Σ_j v_j = V†` of
terms on at most `r` qubits with `‖V‖ ≤ ε n`, `ε ≤ λ/4`; every time-independent generator
`L = κ ℒ` (`0 < κ ≤ n^{c₀}`) which satisfies KMS detailed balance with respect to `σ_β(H)`
(`H = H₀ + V`, with trace dual `L†`), whose adjoint is `κ (i [B_γ, X] + Φ_γ†(X))` and which
satisfies the bounds of Propositions 5.5 and 5.6 on the decoded observables exactly as in
`thm_1_4_b`; and every evolution by channels `Φ_t` solving the master equation of `L`:
`gap_KMS(L) ≤ e^{-c'' n}`. The condition `L(σ_β) = 0` of `thm_1_4_b` is not assumed: it follows from
KMS detailed balance and the trace preservation of `Φ_t`. -/
theorem thm_1_4_gap_sampler_proof (Δ r rA : ℕ) (b β c₀ Cb C₁ Cβ cpp : ℝ) (hb : 0 < b)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β) (hCb : 0 ≤ Cb) (hC₁ : 0 ≤ C₁) (hCβ : 0 ≤ Cβ)
    (hcpp : cpp < kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → S.BarrierAtLeast (b * n) →
      2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n)) →
      ∀ (Rp : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n), IsDensity τ₀ →
        S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (L Ld Φd : SuperOp (Qubits n) (Qubits n)) (Bγ : Qubits n →L[ℂ] Qubits n) (κc : ℝ),
        0 < κc → κc ≤ (n : ℝ) ^ c₀ →
        IsKMSDetailedBalance (gibbsState β (S.ham + ∑ j, v j)) L Ld →
        (∀ X : Qubits n →L[ℂ] Qubits n,
          Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X)) →
        ‖Bγ‖ ≤ Cb * Real.log (2 + β * ((Δ : ℝ) + b / 32 / 4) * n) →
        (∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
          (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖A‖ ≤ 1 →
            ‖ampl Φd R (ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A)‖ ≤ 2 ∧
            ‖ampl Φd R (ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A) *
                (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
              C₁ * (1 + b / 32 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 *
                Real.exp (-(eta (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n / 2) ∧
            ‖(ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A * Bγ.rTensor R -
                  Bγ.rTensor R * ampl (S.reachDecDual ⌊3 * b * n / 4⌋₊ Rp τ₀) R A) *
                (specProj (S.ham + ∑ j, v j) (5 * (b / 32) / 2 * n)).rTensor R‖ ≤
              Cβ * (n : ℝ) ^ 3 *
                Real.exp (-(eta (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n)) →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
        kmsGap (gibbsState β (S.ham + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) := by
  have hβpos : 0 < β := lt_of_lt_of_le
    (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) (by positivity)) hβ
  obtain ⟨n₀, h0⟩ := thm_1_4_b_proof Δ r rA b β c₀ Cb C₁ Cβ hb hβ hCb hC₁ hCβ
  obtain ⟨n₃, h3⟩ := e4_sizes Δ r rA b β cpp hb hβpos hcpp
  refine ⟨max n₀ n₃, fun n hn m S hinc hnt hbar hdim Rp τ₀ hτ₀ hτ₀c κ _ v Sv hv hV ε hVn hε
    L Ld Φd Bγ κc hκc hκcn hKMS hLd hBγ hP Φ hΦ hint hgen => ?_⟩
  obtain ⟨hhalf, hfinal⟩ := h3 n (le_of_max_le_right hn)
  have := h15_qubits_nontrivial n
  have hlo := e4_form_lo S Δ hinc hnt (∑ j, v j) ε hVn
  have hhi := e4_form_hi S Δ hinc hnt (∑ j, v j) ε hVn
  have hHsa : IsSelfAdjoint (S.ham + ∑ j, v j) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) (ss_ham_selfAdjoint S) hV
  have hσ := h15_gibbs_isDensity _ hHsa hβpos.le hlo hhi
  have hσlow := app_b_gibbs_lower_proof _ hHsa n (tq_finrank_le n) β _ _ hβpos.le hlo hhi
  have hΦtr : ∀ t, 0 ≤ t → IsTP (Φ t) := fun t ht => (hΦ t ht).2
  have hstat := e4_stationary _ hσ _ hσlow L Ld hKMS Φ hint hgen hΦtr
  have hstore := h0 n (le_of_max_le_left hn) m S hinc hbar Rp τ₀ hτ₀ hτ₀c κ v Sv hv hV ε hVn hε
    L Ld Φd Bγ κc hκc hκcn hKMS.1 hLd hstat hBγ hP Φ hΦ hint hgen
  set Tm := Real.exp (kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8 * n) with hTm
  have hTpos : 0 < Tm := Real.exp_pos _
  obtain ⟨ρ₀, hρ₀, hfar⟩ := h15_far_state (S.sector 0) (e4_sector_isStarProjection S) hdim
    (def_7_1_reach_decoder_proof S _ Rp τ₀ hτ₀).1 (Φ Tm) (gibbsState β (S.ham + ∑ j, v j)) _
    (hstore Tm hTpos.le le_rfl).1
  have hsep : 1 / 2 ≤ traceNorm (Φ Tm ρ₀ - gibbsState β (S.ham + ∑ j, v j)) := by
    linarith
  have hgap := thm_1_3_iii_gap_proof _ hσ _ hσlow L Ld hKMS Φ hint hgen hΦtr ρ₀ hρ₀ Tm hTpos hsep
  refine hgap.trans (le_trans (div_le_div_of_nonneg_right ?_ hTpos.le) hfinal)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := mul_le_mul_of_nonneg_left hε (mul_nonneg hβpos.le hn0)
  nlinarith

end PassiveMemory
