-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Mixing
public import PassiveMemory.Defs.Stabilizer
public import PassiveMemory.Proofs.BarrierStorage
public import PassiveMemory.Proofs.ReachDecoder
public import PassiveMemory.Proofs.StabSectors
public import PassiveMemory.Proofs.CheckBounds
public import PassiveMemory.Proofs.Mixing
public import PassiveMemory.Proofs.KmsGap
public import PassiveMemory.Proofs.KmsGapQubits
public import PassiveMemory.Proofs.DecoderKraus
public import PassiveMemory.Proofs.GibbsLower
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.AmpliationChannels
public import PassiveMemory.Proofs.AmpliationMaps
public import PassiveMemory.Proofs.Sizes

/-!
# Mixing times and the KMS gap for stabilizer codes with a linear Pauli energy barrier

The last sentence of Theorem 1.4: for a Pauli stabilizer code with a linear Pauli energy barrier,
decoded by the reachability decoder, the exponential mixing-time lower bound and the collapse of
the KMS spectral gap of Theorem 1.3(ii)–(iii) hold for the local Markovian dynamics. In both
statements the storage bound of Theorem 1.4 is not a hypothesis but is derived.

* Mixing times. Theorem 1.4 gives `‖𝒟_W ∘ Φ_t ∘ ℰ_W - id‖_◇ ≤ e^{-c n}` for `0 ≤ t ≤ e^{c n}`, with
  `ℰ_W(τ) = W τ W†` and `𝒟_W(τ) = W† 𝒟_reach(τ) W`. Since `W† W = 1`, both `W` and `W†` are
  contractions, so `𝒟_W` is a trace-norm contraction (the reachability decoder is a channel); and
  `ℰ_W` is a channel, hence maps states to states. The abstract mixing bound applies with
  `δ = e^{-c n}` and `T = e^{c n}`.
* KMS gap. For a time-independent local generator `L` the two side conditions of Theorem 1.4 that
  are not assumed here follow from the other hypotheses.
  - Trace preservation of the channels `Φ_t` and the master equation give `Tr(L X) = 0` for all `X`.
    With the trace dual `L†(X) = i γ [H, X] + Σ_μ S_μ† X T_μ` this is `L†(1) = Σ_μ S_μ† T_μ = 0`.
  - KMS detailed balance gives `L(σ) = L(σ^{1/2} 1 σ^{1/2}) = σ^{1/2} L†(1) σ^{1/2} = 0`, so the
    Gibbs state is stationary.
  The code space `ran Π₀` (of dimension at least two) carries two orthonormal codewords; at
  `T = e^{c n}` one of the two encoded states is at trace distance `≥ 1 - e^{-c n} ≥ 1/2` from the
  Gibbs state. From `0 ≤ H₀ ≤ Δ n` (nontrivial checks) and `‖V‖ ≤ ε n` the Gibbs state satisfies
  `σ ≥ e^{-C}` with `C = n log 2 + β (Δ + 2 ε) n`, and the abstract gap bound
  `gap ≤ (C/2 + log 2) / T` is at most `e^{-c'' n}` for every `c'' < c` once `n` is large.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace

/-! ### Decoding with an isometry -/

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- An isometry `W` (`W† W = 1`) is a contraction. -/
theorem e4_norm_isometry_le (W : F →L[ℂ] E) (hW : ContinuousLinearMap.adjoint W ∘L W = 1) :
    ‖W‖ ≤ 1 :=
  W.opNorm_le_bound zero_le_one fun x => by
    rw [(W.norm_map_iff_adjoint_comp_self.mpr hW) x, one_mul]

/-- For an isometry `W` and a trace-norm contraction `D`, the decoder `τ ↦ W† D(τ) W` is a
trace-norm contraction. -/
theorem e4_dec_contr (W : F →L[ℂ] E) (hW : ContinuousLinearMap.adjoint W ∘L W = 1)
    {D : SuperOp E E} (hD : ∀ Y : E →L[ℂ] E, traceNorm (D Y) ≤ traceNorm Y) (Y : E →L[ℂ] E) :
    traceNorm ((sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ D) Y) ≤
      traceNorm Y := by
  have hWa : ‖ContinuousLinearMap.adjoint W‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact e4_norm_isometry_le W hW
  have hWaa : ‖ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint W)‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact e4_norm_isometry_le W hW
  rw [LinearMap.comp_apply]
  exact (h7_traceNorm_conj_le _ _ hWa hWaa _).trans (hD Y)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- An encoded operator `W τ W†` lies in the range of `p = W W†`: `p (W τ W†) p = W τ W†`. -/
theorem e4_encoded_on (p : E →L[ℂ] E) (W : F →L[ℂ] E)
    (hW : ContinuousLinearMap.adjoint W ∘L W = 1) (hWW : W ∘L ContinuousLinearMap.adjoint W = p)
    (τ : F →L[ℂ] F) : p * sandwich W W τ * p = sandwich W W τ := by
  have hpW : p ∘L W = W := by
    rw [← hWW, ContinuousLinearMap.comp_assoc, hW]
    exact ContinuousLinearMap.comp_id W
  have hWp : ContinuousLinearMap.adjoint W ∘L p = ContinuousLinearMap.adjoint W := by
    rw [← hWW, ← ContinuousLinearMap.comp_assoc, hW]
    exact ContinuousLinearMap.id_comp _
  rw [am_sandwich_apply]
  change (p ∘L (W ∘L (τ ∘L ContinuousLinearMap.adjoint W))) ∘L p =
    W ∘L (τ ∘L ContinuousLinearMap.adjoint W)
  rw [← ContinuousLinearMap.comp_assoc, hpW, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, hWp]

/-- For an isometry `W` and a unit vector `x`, the encoded state `W |x⟩⟨x| W†` is a density operator
in the range of `p = W W†`. -/
theorem e4_encoded_state (p : E →L[ℂ] E) (W : F →L[ℂ] E)
    (hW : ContinuousLinearMap.adjoint W ∘L W = 1) (hWW : W ∘L ContinuousLinearMap.adjoint W = p)
    (x : F) (hx : ‖x‖ = 1) :
    IsDensity (sandwich W W ((innerSL ℂ x).smulRight x)) ∧
      p * sandwich W W ((innerSL ℂ x).smulRight x) * p =
        sandwich W W ((innerSL ℂ x).smulRight x) :=
  ⟨(isChannel_sandwich_of_isometry W hW).map_isDensity (h7_density_rankOne x hx),
    e4_encoded_on p W hW hWW _⟩

end Isometry

/-! ### Side conditions of a time-independent generator -/

section Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The trace pairing is nondegenerate: if `Tr(A X) = 0` for every `X`, then `A = 0`. -/
theorem e4_eq_zero_of_tr (A : E →L[ℂ] E) (h : ∀ X : E →L[ℂ] E, tr (A * X) = 0) : A = 0 := by
  have h1 := h2_Ld_one (sandwich A 1)
    (sandwich (ContinuousLinearMap.adjoint 1) (ContinuousLinearMap.adjoint A))
    (isTraceDual_sandwich A 1) fun X => by
      simp only [am_sandwich_apply, ContinuousLinearMap.adjoint_one, ← ContinuousLinearMap.mul_def,
        mul_one]
      exact h X
  simpa only [am_sandwich_apply, ContinuousLinearMap.adjoint_one,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.mul_def, one_mul] using h1

/-- The trace of the local generator: `Tr(L(X)) = Tr((Σ_μ S_μ† T_μ) X)`. -/
theorem e4_tr_lindblad {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E) (T S : ι → E →L[ℂ] E)
    (X : E →L[ℂ] E) :
    tr (lindbladLocal γ H T S X) = tr ((∑ μ, star (S μ) * T μ) * X) := by
  unfold lindbladLocal
  rw [cf_tr_add, cf_tr_smul, cf_tr_sub, cf_tr_mul_comm H X, sub_self, mul_zero, zero_add,
    am_tr_sum, Finset.sum_mul, am_tr_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [cf_tr_mul_comm]
  simp only [mul_assoc]

/-- If the local generator has zero trace on every operator, then `Σ_μ S_μ† T_μ = 0`. -/
theorem e4_trace_cond {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E) (T S : ι → E →L[ℂ] E)
    (L : SuperOp E E) (hL : ∀ X, L X = lindbladLocal γ H T S X) (htr : ∀ X, tr (L X) = 0) :
    ∑ μ, star (S μ) * T μ = 0 :=
  e4_eq_zero_of_tr _ fun X => by rw [← e4_tr_lindblad, ← hL]; exact htr X

/-- A generator in KMS detailed balance with respect to a faithful state `σ`, whose evolution
consists of trace-preserving maps, has `σ` as a stationary state. -/
theorem e4_stationary (σ : E →L[ℂ] E) (hσ : IsDensity σ) (Cσ : ℝ)
    (hσlow : ∀ x : E, Real.exp (-Cσ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪σ x, x⟫_ℂ)
    (L Ld : SuperOp E E) (hKMS : IsKMSDetailedBalance σ L Ld) (Φ : ℝ → SuperOp E E)
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X))
    (hΦtr : ∀ t, 0 ≤ t → IsTP (Φ t)) :
    L σ = 0 := by
  have hσsa := h2_sigma_sa hσ
  have hge : ∀ x ∈ spectrum ℝ σ, Real.exp (-Cσ) ≤ x :=
    (algebraMap_le_iff_le_spectrum hσsa).1 (h2_lower hσ _ hσlow)
  have hpos : ∀ x ∈ spectrum ℝ σ, 0 < x := fun x hx => (Real.exp_pos _).trans_le (hge x hx)
  exact h2_L_sigma L Ld (h2_sqrt_mul_sqrt hσsa hpos) hKMS.2.2
    (h2_Ld_one L Ld hKMS.1 (h2_tr_L Φ L hint hgen hΦtr))

end Generator

/-! ### The code space and the Gibbs state of a stabilizer code -/

section Stabilizer

variable {n m : ℕ}

/-- The code space projection `Π₀` is a star projection. -/
theorem e4_sector_isStarProjection (S : StabCode n m) : IsStarProjection (S.sector 0) :=
  ⟨ss_sector_idem S 0, ss_sector_selfAdjoint S 0⟩

open Classical in
/-- Reachable representatives exist at every level: choose a reaching Pauli string for every
reachable nonzero syndrome, and the identity for the zero syndrome. -/
theorem e4_reachReps_nonempty (S : StabCode n m) (Estar : ℕ) : Nonempty (S.ReachReps Estar) := by
  let f : (Fin m → ZMod 2) → (Fin n → ZMod 2) × (Fin n → ZMod 2) := fun j =>
    if h : S.Reachable Estar j ∧ j ≠ 0 then
      (Classical.choose h.1, Classical.choose (Classical.choose_spec h.1))
    else 0
  have hf0 : ∀ j, j = 0 → f j = 0 := fun j hj => dite_eq_right fun h => h.2 hj
  have hf1 : ∀ j (hj : S.Reachable Estar j), j ≠ 0 →
      S.Reach Estar (f j).1 (f j).2 ∧ S.syn (f j).1 (f j).2 = j := by
    intro j hj hj0
    have hfj : f j = (Classical.choose hj, Classical.choose (Classical.choose_spec hj)) :=
      dite_eq_left ⟨hj, hj0⟩
    rw [hfj]
    exact Classical.choose_spec (Classical.choose_spec hj)
  refine ⟨⟨f, fun j hj => ?_, fun j hj => ?_, hf0 0 rfl⟩⟩
  · by_cases hj0 : j = 0
    · rw [hf0 j hj0]
      exact StabCode.Reach.id
    · exact (hf1 j hj hj0).1
  · by_cases hj0 : j = 0
    · rw [hf0 j hj0, hj0]
      exact ss_syn_zero S
    · exact (hf1 j hj hj0).2

/-- A code space of dimension at least two carries a density operator `τ₀` on the code space. -/
theorem e4_code_state (S : StabCode n m)
    (hdim : 2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n))) :
    ∃ τ₀ : Qubits n →L[ℂ] Qubits n, IsDensity τ₀ ∧ S.sector 0 * τ₀ * S.sector 0 = τ₀ := by
  obtain ⟨x, -, hx, -, -⟩ := h15_two_orthonormal _ hdim
  exact ⟨_, e4_encoded_state (S.sector 0) (h15_range (S.sector 0)).subtypeL
    (h15_range_isometry _) (h15_range_proj _ (e4_sector_isStarProjection S)) x hx⟩

/-- Lower quadratic-form bound for `H₀ + V`, for nontrivial checks. -/
theorem e4_form_lo (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (hnt : ∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) (V : Qubits n →L[ℂ] Qubits n) (ε : ℝ)
    (hV : ‖V‖ ≤ ε * n) (x : Qubits n) :
    -(ε * n) * ‖x‖ ^ 2 ≤ RCLike.re ⟪(S.ham + V) x, x⟫_ℂ := by
  have h0 := ((app_b_check_bounds_proof Δ).2 m S hinc hnt x).1
  have h1 := neg_abs_le (RCLike.re ⟪V x, x⟫_ℂ)
  have h2 := h15_abs_re_inner_le V x
  have h3 := mul_le_mul_of_nonneg_right hV (sq_nonneg ‖x‖)
  rw [_root_.add_apply, inner_add_left, map_add]
  linarith

/-- Upper quadratic-form bound for `H₀ + V`, for nontrivial checks. -/
theorem e4_form_hi (S : StabCode n m) (Δ : ℕ) (hinc : S.IncidenceLe Δ)
    (hnt : ∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) (V : Qubits n →L[ℂ] Qubits n) (ε : ℝ)
    (hV : ‖V‖ ≤ ε * n) (x : Qubits n) :
    RCLike.re ⟪(S.ham + V) x, x⟫_ℂ ≤ ((Δ : ℝ) * n + ε * n) * ‖x‖ ^ 2 := by
  have h0 := ((app_b_check_bounds_proof Δ).2 m S hinc hnt x).2
  have h1 := le_abs_self (RCLike.re ⟪V x, x⟫_ℂ)
  have h2 := h15_abs_re_inner_le V x
  have h3 := mul_le_mul_of_nonneg_right hV (sq_nonneg ‖x‖)
  rw [_root_.add_apply, inner_add_left, map_add]
  linarith

end Stabilizer

/-! ### Theorem 1.4: the exponential mixing-time lower bound -/

/-- **Theorem 1.4**, last sentence, the exponential mixing-time lower bound of Theorem 1.3(ii). For
constants `Δ, r, r_dyn, b, K₀, α₀` there is a size `n₀` such that for every `n ≥ n₀`: for every Pauli
stabilizer code on `n` qubits with qubit incidence at most `Δ` and Pauli energy barrier `E_bar ≥ b n`,
every perturbation `V`, inverse temperature `β ≥ 2 log 2 / λ` (`λ = b/32`) and evolution by channels
`Φ_t` solving the master equation of a local Lindblad generator, all exactly as in Theorem 1.4; for
every encoding isometry `W` onto the code space (`W† W = 1`, `W W† = Π₀`) and any two orthonormal
logical vectors `x`, `y`; with `c = κ₀ / 8` the exponent of Theorem 1.4 and
`ρ_t^{(x)} = Φ_t(W |x⟩⟨x| W†)`:
* the evolved codewords stay separated, `½ ‖ρ_t^{(x)} - ρ_t^{(y)}‖₁ ≥ 1 - e^{-c n}`, for all
  `0 ≤ t ≤ e^{c n}`;
* for every operator `σ` and every `ε < (1 - e^{-c n})/2`: `t_mix^◇(ε) ≥ t_mix^Tr(ε) ≥ e^{c n}`.
The reachability decoder only enters the proof (with the encoded state `W |x⟩⟨x| W†` as its
reference state), so it does not appear in the statement. -/
theorem thm_1_4_mixing_proof (Δ r rdyn : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε β : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 → 2 * Real.log 2 / (b / 32) ≤ β →
      ∀ (ι : Type) [Fintype ι] (γ : ℝ → ℝ) (T Sj : ℝ → ι → Qubits n →L[ℂ] Qubits n)
        (ST : ℝ → ι → Finset (Fin n)),
        (∀ u μ, SupportedOn (T u μ) (ST u μ) ∧ (ST u μ).card ≤ rdyn) →
        (∀ u, ∑ μ, star (Sj u μ) * T u μ = 0) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
          |γ u| ≤ K₀ * (n : ℝ) ^ α₀ ∧ ∑ μ, ‖T u μ‖ * ‖Sj u μ‖ ≤ K₀ * (n : ℝ) ^ α₀) →
        (∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
          lindbladLocal (γ u) (S.ham + ∑ j, v j) (T u) (Sj u)
            (gibbsState β (S.ham + ∑ j, v j)) = 0) →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → IntervalIntegrable
          (fun u => lindbladLocal (γ u) (S.ham + ∑ j, v j) (T u) (Sj u) (Φ u X))
          MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → Φ t X - X =
          ∫ u in (0 : ℝ)..t, lindbladLocal (γ u) (S.ham + ∑ j, v j) (T u) (Sj u) (Φ u X)) →
      ∀ (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
        [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n),
        ContinuousLinearMap.adjoint W ∘L W = 1 → W ∘L ContinuousLinearMap.adjoint W = S.sector 0 →
      ∀ x y : Lg, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫_ℂ = 0 →
        (∀ t : ℝ, 0 ≤ t →
          t ≤ Real.exp (kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8 * n) →
          2 * (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n)) ≤
            traceNorm (Φ t (sandwich W W ((innerSL ℂ x).smulRight x)) -
              Φ t (sandwich W W ((innerSL ℂ y).smulRight y)))) ∧
        ∀ (σ : Qubits n →L[ℂ] Qubits n) (εm : ℝ),
          εm < (1 - Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n)) /
            2 →
          ENNReal.ofReal
              (Real.exp (kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8 * n)) ≤
            tmixTr Φ σ εm ∧ tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm := by
  obtain ⟨n₀, h0⟩ := thm_1_4_proof Δ r rdyn b K₀ α₀ hb hK₀
  refine ⟨n₀, fun n hn m S hinc hbar κ _ v Sv hv hV ε β hVn hε hβ ι _ γ T Sj ST hT
    htr hrate hstat Φ hΦ hint hgen Lg _ _ _ _ W hW hWW x y hx hy hxy => ?_⟩
  obtain ⟨Rp⟩ := e4_reachReps_nonempty S ⌊3 * b * n / 4⌋₊
  obtain ⟨τ₀, hτ₀, hτ₀c⟩ : ∃ τ₀ : Qubits n →L[ℂ] Qubits n,
      IsDensity τ₀ ∧ S.sector 0 * τ₀ * S.sector 0 = τ₀ :=
    ⟨_, e4_encoded_state (S.sector 0) W hW hWW x hx⟩
  have hstore := h0 n hn m S hinc hbar Rp τ₀ hτ₀ hτ₀c κ v Sv hv hV ε β hVn hε hβ ι γ T Sj ST hT
    htr hrate hstat Φ hΦ hint hgen
  exact thm_1_3_ii_proof Φ
    (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
      S.reachDec ⌊3 * b * n / 4⌋₊ Rp τ₀)
    (sandwich W W)
    (e4_dec_contr W hW (h15_traceNorm_map_le (def_7_1_reach_decoder_proof S _ Rp τ₀ hτ₀).1))
    (fun τ hτ => (isChannel_sandwich_of_isometry W hW).map_isDensity hτ) _ _ (Real.exp_pos _).le
    (fun t ht0 htT => by rw [LinearMap.comp_assoc]; exact (hstore t ht0 htT).1 Lg W hW hWW)
    x y hx hy hxy

/-! ### Theorem 1.4: the collapse of the KMS spectral gap -/

/-- Eventual sizes for the gap bound: `e^{-c n} ≤ 1/2` and the final arithmetic. -/
theorem e4_sizes (Δ r rdyn : ℕ) (b β cpp : ℝ) (hb : 0 < b) (hβ : 0 < β)
    (hcpp : cpp < kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n →
      Real.exp (-(kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) * n) ≤ 1 / 2 ∧
      (n * (Real.log 2 + β * (Δ + 2 * (b / 32 / 4))) / 2 + Real.log 2) /
          Real.exp (kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8 * n) ≤
        Real.exp (-cpp * n) := by
  have hc : 0 < kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8 :=
    div_pos (h6_kappa0_pos _ _ (by positivity) (lt_max_of_lt_left one_pos)) (by norm_num)
  have hM : 0 ≤ Real.log 2 + β * (Δ + 2 * (b / 32 / 4)) :=
    add_nonneg (Real.log_pos one_lt_two).le (by positivity)
  exact h15_eventually _ cpp _ hc hcpp hM

/-- **Theorem 1.4**, last sentence, the exponentially small KMS spectral gap of Theorem 1.3(iii).
Fix constants `Δ, r, r_dyn, b, K₀, α₀`, an inverse temperature
`β ≥ β₀ = 2 log 2 / λ` (`λ = b/32`) and any `c'' < c` (`c = κ₀ / 8` the exponent of Theorem 1.4).
There is a size `n₃` such that for every `n ≥ n₃`: for every Pauli stabilizer code on `n` qubits with
qubit incidence at most `Δ`, nontrivial checks (`C_a ≠ ± I`), Pauli energy barrier `E_bar ≥ b n` and
a code space of dimension at least two (`k ≥ 1`); every perturbation `V = Σ_j v_j = V†` of
terms on at most `r` qubits with `‖V‖ ≤ ε n`, `ε ≤ λ/4`; every time-independent local Lindblad
generator `L(ρ) = -i γ [H, ρ] + Σ_μ T_μ ρ S_μ†` (`H = H₀ + V`) with every `T_μ` on at most `r_dyn`
qubits and rates `|γ|, Σ_μ ‖T_μ‖ ‖S_μ‖ ≤ K₀ n^{α₀}`, which satisfies KMS detailed balance with
respect to `σ_β(H)` (with trace dual `L†`); and every evolution by channels `Φ_t` solving the master
equation of `L`: `gap_KMS(L) ≤ e^{-c'' n}`. The conditions `Σ_μ S_μ† T_μ = 0` and `L(σ_β) = 0` of
Theorem 1.4 are not assumed: they follow from the trace preservation of `Φ_t` and from KMS detailed
balance. The reachability decoder (at the level `E_* = ⌊3 b n / 4⌋`, with a reference state on the
code space) only enters the proof, so it does not appear in the statement. -/
theorem thm_1_4_gap_proof (Δ r rdyn : ℕ) (b K₀ α₀ β cpp : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β)
    (hcpp : cpp < kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ (m : ℕ) (S : StabCode n m),
      S.IncidenceLe Δ → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → S.BarrierAtLeast (b * n) →
      2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n)) →
      ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
        (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
      ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ b / 32 / 4 →
      ∀ (ι : Type) [Fintype ι] (γ : ℝ) (T Sj : ι → Qubits n →L[ℂ] Qubits n)
        (ST : ι → Finset (Fin n)),
        (∀ μ, SupportedOn (T μ) (ST μ) ∧ (ST μ).card ≤ rdyn) →
        |γ| ≤ K₀ * (n : ℝ) ^ α₀ → ∑ μ, ‖T μ‖ * ‖Sj μ‖ ≤ K₀ * (n : ℝ) ^ α₀ →
      ∀ (L Ld : SuperOp (Qubits n) (Qubits n)),
        (∀ X, L X = lindbladLocal γ (S.ham + ∑ j, v j) T Sj X) →
        IsKMSDetailedBalance (gibbsState β (S.ham + ∑ j, v j)) L Ld →
      ∀ Φ : ℝ → SuperOp (Qubits n) (Qubits n), (∀ t, 0 ≤ t → IsChannel (Φ t)) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          IntervalIntegrable (fun u => L (Φ u X)) MeasureTheory.volume 0 t) →
        (∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t →
          Φ t X - X = ∫ u in (0 : ℝ)..t, L (Φ u X)) →
        kmsGap (gibbsState β (S.ham + ∑ j, v j)) Ld ≤ Real.exp (-cpp * n) := by
  have hβpos : 0 < β := lt_of_lt_of_le
    (div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) (by positivity)) hβ
  obtain ⟨n₀, h0⟩ := thm_1_4_proof Δ r rdyn b K₀ α₀ hb hK₀
  obtain ⟨n₃, h3⟩ := e4_sizes Δ r rdyn b β cpp hb hβpos hcpp
  refine ⟨max n₀ n₃, fun n hn m S hinc hnt hbar hdim κ _ v Sv hv hV ε hVn hε ι _
    γ T Sj ST hT hγ hTS L Ld hL hKMS Φ hΦ hint hgen => ?_⟩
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
  have htr := e4_trace_cond γ _ T Sj L hL (h2_tr_L Φ L hint hgen hΦtr)
  have hint' : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun u => lindbladLocal γ (S.ham + ∑ j, v j) T Sj (Φ u X)) MeasureTheory.volume 0 t := by
    intro X t ht
    simpa only [hL] using hint X t ht
  have hgen' : ∀ (X : Qubits n →L[ℂ] Qubits n) (t : ℝ), 0 ≤ t → Φ t X - X =
      ∫ u in (0 : ℝ)..t, lindbladLocal γ (S.ham + ∑ j, v j) T Sj (Φ u X) := by
    intro X t ht
    simpa only [hL] using hgen X t ht
  have hstore := h0 n (le_of_max_le_left hn) m S hinc hbar Rp τ₀ hτ₀ hτ₀c κ v Sv hv hV ε β hVn hε
    hβ ι (fun _ => γ) (fun _ => T) (fun _ => Sj) (fun _ => ST) (fun _ μ => hT μ) (fun _ => htr)
    (Filter.Eventually.of_forall fun _ _ => ⟨hγ, hTS⟩)
    (Filter.Eventually.of_forall fun _ _ => by rw [← hL]; exact hstat) Φ hΦ hint' hgen'
  set Tm := Real.exp (kappa0 (b / 32) (max 1 (((max r rdyn : ℕ) : ℝ) * Δ)) / 8 * n) with hTm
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
