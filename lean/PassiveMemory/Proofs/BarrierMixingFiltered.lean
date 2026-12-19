-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Filtered
public import PassiveMemory.Defs.Mixing
public import PassiveMemory.Defs.Stabilizer
public import PassiveMemory.Proofs.BarrierFiltered
public import PassiveMemory.Proofs.BarrierMixing
public import PassiveMemory.Proofs.GibbsInvariance

/-!
# Mixing times and the KMS gap for barrier codes under Heisenberg-filtered dynamics

The last sentence of Theorem 1.4 for the Heisenberg-filtered class of Theorem 1.2(a): for a Pauli
stabilizer code with a linear Pauli energy barrier, decoded by the reachability decoder, the
exponential mixing-time lower bound and the collapse of the KMS spectral gap of
Theorem 1.3(ii)–(iii) hold for Gibbs-preserving evolutions whose adjoint generators lie in the
bounded-first-moment Heisenberg-filtered class. In both statements the filtered storage bound of
Theorem 1.4 is not a hypothesis but is derived.

* Mixing times. The filtered storage bound gives `‖𝒟_W ∘ Φ_t ∘ ℰ_W - id‖_◇ ≤ e^{-c n}` for
  `0 ≤ t ≤ e^{c n}`, with `ℰ_W(τ) = W τ W†` and `𝒟_W(τ) = W† 𝒟_reach(τ) W`; `𝒟_W` is a trace-norm
  contraction and `ℰ_W` maps states to states, so the abstract mixing bound applies with
  `δ = e^{-c n}` and `T = e^{c n}`.
* KMS gap. For a time-independent generator `L` with adjoint `L†` the side conditions of the
  filtered storage bound that are not assumed here follow from the other hypotheses.
  - Trace preservation of the channels `Φ_t` and the master equation give `Tr(L X) = 0` for all `X`,
    hence `L†(1) = 0` by trace duality.
  - KMS detailed balance gives `L(σ) = σ^{1/2} L†(1) σ^{1/2} = 0`; since `L` is bounded, the master
    equation then forces `Φ_t(σ) = σ` for all `t ≥ 0`.
  The rest is as for the local class: two orthonormal codewords, a far state at `T = e^{c n}`, the
  lower bound `σ ≥ e^{-C}` with `C = n log 2 + β (Δ + 2 ε) n`, and the abstract gap bound
  `gap ≤ (C/2 + log 2) / T ≤ e^{-c'' n}` for every `c'' < c` once `n` is large.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace

/-! ### Gibbs invariance for a time-independent generator -/

section Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- If `L(σ) = 0` for a time-independent generator `L` (a bounded map in finite dimension), then
every solution of the master equation fixes `σ`: `Φ_t(σ) = σ` for all `t ≥ 0`. -/
theorem e7_gibbs_fixed (σ : E →L[ℂ] E) (L : SuperOp E E) (Φ : ℝ → SuperOp E E) (hLσ : L σ = 0)
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X))
    (t : ℝ) (ht : 0 ≤ t) : Φ t σ = σ :=
  sec_4_2_gibbs_invariance_proof σ (fun _ => L) Φ ‖LinearMap.toContinuousLinearMap L‖
    (Filter.Eventually.of_forall fun _ _ X => by
      simpa only [LinearMap.coe_toContinuousLinearMap'] using
        (LinearMap.toContinuousLinearMap L).le_opNorm X)
    (Filter.Eventually.of_forall fun _ _ => hLσ) hint hgen t ht

end Generator

/-! ### The exponential mixing-time lower bound -/

/-- **Theorem 1.4**, last sentence, the exponential mixing-time lower bound of Theorem 1.3(ii), for
the Heisenberg-filtered dynamics of Theorem 1.2(a). For constants `Δ, r, r_A, b, K₀, α₀` there is a
size `n₀` such that for every `n ≥ n₀`: for every Pauli stabilizer code on `n` qubits with qubit
incidence at most `Δ` and Pauli energy barrier `E_bar ≥ b n`, every perturbation `V`, inverse
temperature `β ≥ 2 log 2 / λ` (`λ = b/32`) and every evolution by channels `Φ_t` fixing the Gibbs
state and solving the master equation of generators whose adjoints annihilate the identity and lie,
for almost every `u ≥ 0`, in the Heisenberg-filtered class of Proposition 5.2 over the contractions
on at most `r_* = max(r, r_A)` qubits with first-moment mass at most `K₀ n^{α₀}`, all exactly as in
the filtered storage theorem `thm_1_4_a`; for every encoding isometry `W` onto the code space
(`W† W = 1`, `W W† = Π₀`) and any two orthonormal logical vectors `x`, `y`; with `c = κ₀ / 8` the
exponent of Theorem 1.4 (`B = max(1, r_* Δ)`) and `ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`.
The reachability decoder only enters the proof (with the encoded state `W |x⟩⟨x| W†` as its
reference state), so it does not appear in the statement. -/
theorem thm_1_4_mixing_filtered_proof (Δ r rA : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε β : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 → 2 * Real.log 2 / (b / 32) ≤ β →
      ∀ Φ L Ld : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ t, 0 ≤ t → Φ t (gibbsState β (S.ham + ∑ j, v j)) = gibbsState β (S.ham + ∑ j, v j)) →
        (∀ u, IsTraceDual (L u) (Ld u)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L u (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L u (Φ u X)) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u → Ld u 1 = 0 ∧
          InFilteredClass (S.ham + ∑ j, v j) (localContractions n (max r rA)) (Ld u)
            (K₀ * (n : ℝ) ^ α₀)) →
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
  obtain ⟨n₀, h0⟩ := thm_1_4_a_proof Δ r rA b K₀ α₀ hb hK₀
  refine ⟨n₀, fun n hn m S hinc hbar κ _ v Sv hv hV ε β hVn hε hβ Φ L Ld hΦ hΦgibbs hdual hint
    hgen hclass Lg _ _ _ _ W hW hWW x y hx hy hxy => ?_⟩
  obtain ⟨Rp⟩ := e4_reachReps_nonempty S ⌊3 * b * n / 4⌋₊
  obtain ⟨τ₀, hτ₀, hτ₀c⟩ : ∃ τ₀ : Qubits n →L[ℂ] Qubits n,
      IsDensity τ₀ ∧ S.sector 0 * τ₀ * S.sector 0 = τ₀ :=
    ⟨_, e4_encoded_state (S.sector 0) W hW hWW x hx⟩
  have hstore := h0 n hn m S hinc hbar Rp τ₀ hτ₀ hτ₀c κ v Sv hv hV ε β hVn hε hβ Φ L Ld hΦ
    hΦgibbs hdual hint hgen hclass
  exact thm_1_3_ii_proof Φ
    (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
      S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀)
    (sandwich W W)
    (e4_dec_contr W hW (h15_traceNorm_map_le (def_7_1_reach_decoder_proof S _ Rp τ₀ hτ₀).1))
    (fun τ hτ => (isChannel_sandwich_of_isometry W hW).map_isDensity hτ) _ _ (Real.exp_pos _).le
    (fun t ht0 htT => by rw [LinearMap.comp_assoc]; exact (hstore t ht0 htT).1 Lg W hW hWW)
    x y hx hy hxy

/-! ### The collapse of the KMS spectral gap -/

/-- **Theorem 1.4**, last sentence, the exponentially small KMS spectral gap of Theorem 1.3(iii),
for the Heisenberg-filtered dynamics of Theorem 1.2(a). Fix constants `Δ, r, r_A, b, K₀, α₀`, an
inverse temperature `β ≥ β₀ = 2 log 2 / λ` (`λ = b/32`) and any `c'' < c` (`c = κ₀ / 8` the
exponent of Theorem 1.4, `B = max(1, r_* Δ)`, `r_* = max(r, r_A)`). There is a size `n₃` such
that for every `n ≥ n₃`: for every Pauli stabilizer code on `n` qubits with qubit incidence at
most `Δ`, nontrivial checks (`C_a ≠ ± I`), Pauli energy barrier `E_bar ≥ b n` and a code space of
dimension at least two (`k ≥ 1`); every perturbation `V = Σ_j v_j = V†` of terms on at most `r`
qubits with `‖V‖ ≤ ε n`, `ε ≤ λ/4`; every time-independent generator `L` whose adjoint `L†` lies
in the Heisenberg-filtered class of Proposition 5.2 over the contractions on at most `r_*` qubits
with first-moment mass at most `K₀ n^{α₀}`, and which satisfies KMS detailed balance with respect
to `σ_β(H)` (`H = H₀ + V`, with trace dual `L†`); and every evolution by channels `Φ_t` solving
the master equation of `L`: `gap_KMS(L) ≤ e^{-c'' n}`. The conditions `L†(1) = 0` and
`Φ_t(σ_β) = σ_β` of the filtered storage theorem are not assumed: they follow from the trace
preservation of `Φ_t`, from KMS detailed balance and from the master equation. The reachability
decoder (at the level `E_* = ⌊3 b n / 4⌋`, with a reference state on the code space) only enters
the proof, so it does not appear in the statement. -/
theorem thm_1_4_gap_filtered_proof (Δ r rA : ℕ) (b K₀ α₀ β cpp : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β)
    (hcpp : cpp < kappa0 (b / 32) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → S.BarrierAtLeast (b * n) →
      2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n)) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (L Ld : SuperOp (Qubits n) (Qubits n)),
        InFilteredClass (S.ham + ∑ j, v j) (localContractions n (max r rA)) Ld
          (K₀ * (n : ℝ) ^ α₀) →
        IsKMSDetailedBalance (gibbsState β (S.ham + ∑ j, v j)) L Ld →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
        kmsGap (gibbsState β (S.ham + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) := by
  have hβpos : 0 < β := lt_of_lt_of_le
    (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) (by positivity)) hβ
  obtain ⟨n₀, h0⟩ := thm_1_4_a_proof Δ r rA b K₀ α₀ hb hK₀
  obtain ⟨n₃, h3⟩ := e4_sizes Δ r rA b β cpp hb hβpos hcpp
  refine ⟨max n₀ n₃, fun n hn m S hinc hnt hbar hdim κ _ v Sv hv hV ε hVn hε L Ld hclass hKMS
    Φ hΦ hint hgen => ?_⟩
  obtain ⟨Rp⟩ := e4_reachReps_nonempty S ⌊3 * b * n / 4⌋₊
  obtain ⟨τ₀, hτ₀, hτ₀c⟩ := e4_code_state S hdim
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
  have hLd1 := h2_Ld_one L Ld hKMS.1 (h2_tr_L Φ L hint hgen hΦtr)
  have hfix : ∀ t, 0 ≤ t → Φ t (gibbsState β (S.ham + ∑ j, v j)) =
      gibbsState β (S.ham + ∑ j, v j) := fun t ht => e7_gibbs_fixed _ L Φ hstat hint hgen t ht
  have hstore := h0 n (le_of_max_le_left hn) m S hinc hbar Rp τ₀ hτ₀ hτ₀c κ v Sv hv hV ε β hVn hε
    hβ Φ (fun _ => L) (fun _ => Ld) hΦ hfix (fun _ => hKMS.1) hint hgen
    (Filter.Eventually.of_forall fun _ _ => ⟨hLd1, hclass⟩)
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
