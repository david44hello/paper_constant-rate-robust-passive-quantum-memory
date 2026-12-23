-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.BarrierMixing
public import PassiveMemory.Proofs.KmsGapQubits
public import PassiveMemory.Proofs.Encoding
public import PassiveMemory.Proofs.Mixing
public import PassiveMemory.Proofs.KmsGap

/-!
# From storage to slow mixing and a small gap, for every memory

A `Memory` is a Hamiltonian with a code space and a decoder. `Memory.Regular` collects the facts about
the decoder that the paper uses: it is a channel, it fixes the operators on the code space, and it
removes the Pauli noise of the permitted weight. `Memory.EnergyLe` is `0 ≤ H₀ ≤ Δ n`.

* `Memory.stores_of_prep`: the bound for all preparations gives the bound for encodings, with and
  without noise before storage.
* `Memory.Robust.mixesSlowly`: robust storage gives slow mixing (Theorem 1.3(ii)).
* `Memory.Robust.gapLe`: robust storage gives a small KMS gap (Theorem 1.3(iii)).
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace InnerProduct

namespace PassiveMemory

variable {n : ℕ}

/-- The facts about the decoder and the code space of a memory. -/
structure Memory.Regular (M : Memory n) : Prop where
  dec_channel : IsChannel M.dec
  dec_fix : ∀ τ, M.P * τ * M.P = τ → M.dec τ = τ
  proj : IsStarProjection M.P
  window : specProj M.H₀ (M.lam / 2 * n) * M.P = M.P
  recovers : M.Recovers

/-- `H₀ = H₀†` and `0 ≤ H₀ ≤ Δ n`. -/
structure Memory.EnergyLe (M : Memory n) (Δ : ℕ) : Prop where
  selfAdjoint : IsSelfAdjoint M.H₀
  nonneg : ∀ x : Qubits n, 0 ≤ RCLike.re ⟪M.H₀ x, x⟫_ℂ
  le : ∀ x : Qubits n, RCLike.re ⟪M.H₀ x, x⟫_ℂ ≤ (Δ : ℝ) * n * ‖x‖ ^ 2

/-- Pauli noise is a channel. -/
theorem IsPauliNoise.isChannel {w : ℝ} {N : SuperOp (Qubits n) (Qubits n)} (h : IsPauliNoise w N) :
    IsChannel N := by
  obtain ⟨ι, _, K, hK, rfl, -⟩ := h
  exact isChannel_sum_sandwich (Finset.univ : Finset ι) K hK

/-- `𝒩(τ) = Σ_a K_a τ K_a†`. -/
theorem sum_sandwich_apply {ι : Type*} [Fintype ι] (K : ι → Qubits n →L[ℂ] Qubits n)
    (τ : Qubits n →L[ℂ] Qubits n) :
    (∑ a, sandwich (K a) (K a)) τ = ∑ a, K a * τ * star (K a) := by
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc]; rfl

theorem DiamondLe.mono {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] {Ψ : SuperOp E F} {δ δ' : ℝ} (h : DiamondLe Ψ δ)
    (hδ : δ ≤ δ') : DiamondLe Ψ δ' := fun R _ _ _ X =>
  (h R X).trans (mul_le_mul_of_nonneg_right hδ (traceNorm_nonneg X))

namespace Memory

theorem Stores.mono {M : Memory n} {Φ : SuperOp (Qubits n) (Qubits n)} {δ δ' : ℝ}
    (h : M.Stores Φ δ) (hδ : δ ≤ δ') : M.Stores Φ δ' :=
  ⟨fun L _ _ _ _ W h1 h2 => ⟨((h.1 L W h1 h2).1).mono hδ, fun N hN => ((h.1 L W h1 h2).2 N hN).mono hδ⟩,
    fun K _ _ _ _ F h1 h2 => (h.2 K F h1 h2).mono hδ⟩

/-- A smaller exponent is a weaker statement. -/
theorem Robust.mono {M : Memory n} {r : ℕ} {c c' : ℝ}
    {D : (Qubits n →L[ℂ] Qubits n) → (ℝ → SuperOp (Qubits n) (Qubits n)) → Prop}
    (h : M.Robust r c D) (hc : c' ≤ c) : M.Robust r c' D := fun V hV Φ hΦ t ht0 ht => by
  have hn : c' * n ≤ c * n := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
  exact (h V hV Φ hΦ t ht0 (ht.trans (Real.exp_le_exp.2 hn))).mono
    (Real.exp_le_exp.2 (by linarith))

/-- The storage bound for all preparation channels with outputs in `ran P_{λ/2}` gives the bounds for
encodings, with and without Pauli noise before the storage. -/
theorem stores_of_prep {M : Memory n} (hM : M.Regular) {Φ : SuperOp (Qubits n) (Qubits n)} {δ : ℝ}
    (hprep : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
      [CompleteSpace K] (F : SuperOp K (Qubits n)), IsChannel F →
      (∀ τ, specProj M.H₀ (M.lam / 2 * n) * F τ * specProj M.H₀ (M.lam / 2 * n) = F τ) →
      DiamondLe (M.dec ∘ₗ Φ ∘ₗ F - M.dec ∘ₗ F) δ) : M.Stores Φ δ := by
  refine ⟨fun L _ _ _ _ W hW hWW => ⟨?_, fun N hN => ?_⟩, hprep⟩
  · exact diamondLe_encoding_of_preparation _ _ M.P _ (specProj_selfAdjoint _ _) hM.window hM.dec_fix
      _ hprep L W hW hWW
  · have h := diamondLe_encoding_of_preparation M.dec (Φ ∘ₗ N) M.P M.P hM.proj.isSelfAdjoint
      hM.proj.isIdempotentElem hM.dec_fix δ (fun K _ _ _ _ F hF hsupp => by
        have h1 := hprep K (N ∘ₗ F) (hN.isChannel.comp hF) fun τ => (hM.recovers N hN _ (hsupp τ)).1
        have h2 : M.dec ∘ₗ N ∘ₗ F = M.dec ∘ₗ F := LinearMap.ext fun τ => by
          change M.dec (N (F τ)) = M.dec (F τ)
          rw [(hM.recovers N hN _ (hsupp τ)).2, hM.dec_fix _ (hsupp τ)]
        rw [h2] at h1
        exact h1) L W hW hWW
    exact h

/-! ### Slow mixing -/

/-- `W |x⟩⟨x| W† = |W x⟩⟨W x|`. -/
theorem sandwich_rankOne {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [FiniteDimensional ℂ L] [CompleteSpace L] (W : L →L[ℂ] Qubits n) (x : L) :
    sandwich W W ((innerSL ℂ x).smulRight x) = (innerSL ℂ (W x)).smulRight (W x) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change W (⟪x, (W†) v⟫_ℂ • x) = ⟪W x, v⟫_ℂ • W x
  rw [map_smul, ContinuousLinearMap.adjoint_inner_right]

/-- **Robust storage gives slow mixing**: for a code space of dimension at least two and every
`ε < (1 - e^{-cn}) / 2`. -/
theorem Robust.mixesSlowly {M : Memory n} (hM : M.Regular)
    (hdim : 2 ≤ Module.finrank ℂ (LinearMap.range (M.P : Qubits n →ₗ[ℂ] Qubits n))) {r : ℕ} {c : ℝ}
    {D : (Qubits n →L[ℂ] Qubits n) → (ℝ → SuperOp (Qubits n) (Qubits n)) → Prop}
    (h : M.Robust r c D) (β ε : ℝ) (hε : ε < (1 - Real.exp (-c * n)) / 2) :
    M.MixesSlowly r c β ε D := by
  intro V hV Φ hΦ
  have hst := h V hV Φ hΦ
  set W := (h15_range M.P).subtypeL with hWdef
  have hW := h15_range_isometry M.P
  have hWW := h15_range_proj M.P hM.proj
  have key := fun (x y : h15_range M.P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) =>
    thm_1_3_ii_proof Φ (sandwich (W†) (W†) ∘ₗ M.dec) (sandwich W W) (h15_dec_contr _ hM.dec_channel)
      (fun τ hτ => (h15_isChannel_sandwich W hW).map_isDensity hτ) (Real.exp (-c * n))
      (Real.exp (c * n)) (Real.exp_pos _).le
      (fun t ht0 htT => by rw [LinearMap.comp_assoc]; exact ((hst t ht0 htT).1 _ W hW hWW).1)
      x y hx hy hxy
  refine ⟨fun x y hx hy hx1 hy1 hxy t ht0 ht => ?_, ?_⟩
  · have h1 := (key ⟨x, ⟨x, hx⟩⟩ ⟨y, ⟨y, hy⟩⟩ hx1 hy1 hxy).1 t ht0 ht
    rw [sandwich_rankOne, sandwich_rankOne] at h1
    have h2 : 2 * (1 - Real.exp (-c * n)) ≤
      traceNorm (Φ t ((innerSL ℂ x).smulRight x) - Φ t ((innerSL ℂ y).smulRight y)) := h1
    linarith
  · obtain ⟨x, y, hx, hy, hxy⟩ := h15_two_orthonormal _ hdim
    exact (key x y hx hy hxy).2 _ ε hε

/-! ### The gap -/

/-- The quadratic-form bounds of `H₀ + V` for `‖V‖ ≤ ε n`. -/
theorem EnergyLe.form {M : Memory n} {Δ : ℕ} (hE : M.EnergyLe Δ) (V : Qubits n →L[ℂ] Qubits n) (ε : ℝ)
    (hV : ‖V‖ ≤ ε * n) (x : Qubits n) :
    -(ε * n) * ‖x‖ ^ 2 ≤ RCLike.re ⟪(M.H₀ + V) x, x⟫_ℂ ∧
      RCLike.re ⟪(M.H₀ + V) x, x⟫_ℂ ≤ ((Δ : ℝ) * n + ε * n) * ‖x‖ ^ 2 := by
  have h0 := hE.nonneg x
  have h0' := hE.le x
  have h1 := neg_abs_le (RCLike.re ⟪V x, x⟫_ℂ)
  have h1' := le_abs_self (RCLike.re ⟪V x, x⟫_ℂ)
  have h2 := h15_abs_re_inner_le V x
  have h3 := mul_le_mul_of_nonneg_right hV (sq_nonneg ‖x‖)
  rw [_root_.add_apply, inner_add_left, map_add]
  constructor <;> linarith

/-- **Robust storage gives a small gap**, for one perturbation and one generator: if a time-independent
generator with KMS detailed balance has an evolution that is stored up to the time `e^{cn}`, then
`gap_KMS ≤ (C / 2 + log 2) e^{-cn}` with `C = n (log 2 + β (Δ + λ / 2))`. -/
theorem kmsGap_le_of_stores {M : Memory n} (hM : M.Regular) {Δ : ℕ} (hE : M.EnergyLe Δ)
    (hdim : 2 ≤ Module.finrank ℂ (LinearMap.range (M.P : Qubits n →ₗ[ℂ] Qubits n)))
    {r : ℕ} {c β g : ℝ} (hβ : 0 ≤ β) (hhalf : Real.exp (-c * n) ≤ 1 / 2)
    (hfinal : (n * (Real.log 2 + β * (Δ + 2 * (M.lam / 4))) / 2 + Real.log 2) / Real.exp (c * n) ≤ g)
    {V : Qubits n →L[ℂ] Qubits n} (hV : IsPerturbation r (M.lam / 4) V)
    {L Ld : SuperOp (Qubits n) (Qubits n)} {Φ : ℝ → SuperOp (Qubits n) (Qubits n)}
    (hKMS : IsKMSDetailedBalance (gibbsState β (M.H₀ + V)) L Ld) (hΦ : Solves Φ fun _ => L)
    (hstore : M.Stores (Φ (Real.exp (c * n))) (Real.exp (-c * n))) :
    kmsGap (gibbsState β (M.H₀ + V)) Ld ≤ g := by
  have := h15_qubits_nontrivial n
  have hlo := fun x => (hE.form V _ hV.2.1 x).1
  have hhi := fun x => (hE.form V _ hV.2.1 x).2
  have hHsa : IsSelfAdjoint (M.H₀ + V) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) hE.selfAdjoint hV.1
  have hσ := h15_gibbs_isDensity _ hHsa hβ hlo hhi
  have hσlow := app_b_gibbs_lower_proof _ hHsa n (tq_finrank_le n) β _ _ hβ hlo hhi
  have hTpos : 0 < Real.exp (c * n) := Real.exp_pos _
  obtain ⟨ρ₀, hρ₀, hfar⟩ := h15_far_state M.P hM.proj hdim hM.dec_channel (Φ (Real.exp (c * n)))
    (gibbsState β (M.H₀ + V)) _ fun Lg _ _ _ _ W hW hWW => (hstore.1 Lg W hW hWW).1
  have hsep : 1 / 2 ≤ traceNorm (Φ (Real.exp (c * n)) ρ₀ - gibbsState β (M.H₀ + V)) := by linarith
  have hgap := thm_1_3_iii_gap_proof _ hσ _ hσlow L Ld hKMS Φ (fun X t ht => (hΦ.2 X t ht).1)
    (fun X t ht => (hΦ.2 X t ht).2) (fun t ht => (hΦ.1 t ht).2) ρ₀ hρ₀ _ hTpos hsep
  refine hgap.trans (le_trans (div_le_div_of_nonneg_right (le_of_eq ?_) hTpos.le) hfinal)
  ring

/-- **Robust storage gives a small gap** for every time-independent generator of the class. -/
theorem Robust.gapLe {M : Memory n} (hM : M.Regular) {Δ : ℕ} (hE : M.EnergyLe Δ)
    (hdim : 2 ≤ Module.finrank ℂ (LinearMap.range (M.P : Qubits n →ₗ[ℂ] Qubits n)))
    {r : ℕ} {c β g : ℝ} (hβ : 0 ≤ β) (hhalf : Real.exp (-c * n) ≤ 1 / 2)
    (hfinal : (n * (Real.log 2 + β * (Δ + 2 * (M.lam / 4))) / 2 + Real.log 2) / Real.exp (c * n) ≤ g)
    {D : (Qubits n →L[ℂ] Qubits n) → (ℝ → SuperOp (Qubits n) (Qubits n)) → Prop}
    (h : M.Robust r c D) : M.GapLe r β g D := fun V hV _ _ Φ hKMS hΦ hD =>
  kmsGap_le_of_stores hM hE hdim hβ hhalf hfinal hV hKMS hΦ
    (h V hV Φ hD _ (Real.exp_pos _).le le_rfl)

/-- For every `c' < c` the size conditions of the gap bound hold for all large `n`, with
`g = e^{-c' n}`. -/
theorem gap_sizes (Δ : ℕ) (lam β c c' : ℝ) (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hc : 0 < c) (hc' : c' < c) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → Real.exp (-c * n) ≤ 1 / 2 ∧
      (n * (Real.log 2 + β * (Δ + 2 * (lam / 4))) / 2 + Real.log 2) / Real.exp (c * n) ≤
        Real.exp (-c' * n) :=
  h15_eventually c c' _ hc hc' (add_nonneg (Real.log_pos one_lt_two).le (by positivity))

/-- For every `c > 0` and `ε < 1/2`, `ε < (1 - e^{-cn}) / 2` for all large `n`. -/
theorem mixing_sizes (c ε : ℝ) (hc : 0 < c) (hε : ε < 1 / 2) :
    ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ε < (1 - Real.exp (-c * n)) / 2 := by
  have h1 : Tendsto (fun n : ℕ => Real.exp (-c * n)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
  obtain ⟨n₃, h3⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (by linarith : 0 < 1 - 2 * ε)))
  exact ⟨n₃, fun n hn => by have := h3 n hn; linarith⟩

end Memory

end PassiveMemory
