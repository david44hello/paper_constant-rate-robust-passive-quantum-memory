-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.MemoryAssembly

public section

open MeasureTheory Filter
open scoped InnerProductSpace InnerProduct

namespace PassiveMemory

/-! ## The main theorems -/

/-- **Theorem 1.1**, with the exact recovery from Pauli noise before storage. `n₀` depends only on the constants, not on `V`, `β` or the
evolution. -/
theorem main_1_1 (Δ r rdyn : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      (C.memory R Δ s d₀).Recovers ∧ ∀ β, 2 * Real.log 2 / (s * d₀ / 80) ≤ β →
        (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rdyn) Δ) (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) := by
  obtain ⟨n₀, h0⟩ := css_local Δ r rdyn s d₀ K₀ α₀ hs hd₀ hK₀
  exact ⟨n₀, fun n hn mX mZ C R hC =>
    ⟨(css_regular C R Δ hC.1 s d₀ hs hd₀ hC.2.2).recovers, h0 n hn mX mZ C R hC⟩⟩

/-- **Theorem 1.1 for locally testable codes**, with the usual normalized soundness `ρ` in place of (Q3): `s = ρ R₀ / w`
(Proposition 2.1). -/
theorem main_1_1_locally_testable (w Δ r rdyn : ℕ) (R₀ d₀ ρ K₀ α₀ : ℝ) (hw : 0 < w) (hR₀ : 0 < R₀) (hd₀ : 0 < d₀) (hρ : 0 < ρ)
    (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.RowWtLe w → C.IncidenceLe Δ → C.NoZeroRows →
      R₀ * n ≤ C.k → C.DistAtLeast (d₀ * n) → NormSound C.HX ρ → NormSound C.HZ ρ →
      (C.memory R Δ (ρ * R₀ / w) d₀).Recovers ∧ ∀ β, 2 * Real.log 2 / (ρ * R₀ / w * d₀ / 80) ≤ β →
        (C.memory R Δ (ρ * R₀ / w) d₀).Robust r ((C.memory R Δ (ρ * R₀ / w) d₀).rate (max r rdyn) Δ)
          (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨n₀, h0⟩ := css_local Δ r rdyn (ρ * R₀ / w) d₀ K₀ α₀ (by positivity) hd₀ hK₀
  obtain ⟨n₁, h1⟩ := exists_nat_gt (2 / d₀)
  refine ⟨max n₀ n₁, fun n hn mX mZ C R hrow hinc hz hk hdist hX hZ => ?_⟩
  have h2 : 2 / d₀ < n := h1.trans_le (by exact_mod_cast le_of_max_le_right hn)
  have h3 : 2 ≤ d₀ * n := by
    rw [div_lt_iff₀ hd₀] at h2
    linarith
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := (div_pos two_pos hd₀).trans h2
    exact_mod_cast this
  have hsound := prop_2_1_sound_rate_proof C w Δ R₀ ρ hw hR₀ hρ hn0 hrow hinc hk
    (fun x z hx hz' hxz => h3.trans (hdist x z hx hz' hxz)) hz hX hZ
  exact ⟨(css_regular C R Δ hinc _ d₀ (by positivity) hd₀ hdist).recovers,
    h0 n (le_of_max_le_left hn) mX mZ C R ⟨hinc, hsound, hdist⟩⟩

/-- **Theorem 1.2(a).** -/
theorem main_1_2_a (Δ r rA : ℕ) (s d₀ K₀ α₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (hK₀ : 0 < K₀) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      ∀ β, 2 * Real.log 2 / (s * d₀ / 80) ≤ β → (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rA) Δ)
        (FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β) := by
  exact css_filtered Δ r rA s d₀ K₀ α₀ hs hd₀ hK₀

/-- **Theorem 1.2(b)**. `n₂` depends on the fixed `β`. -/
theorem main_1_2_b (Δ r rA : ℕ) (s d₀ c₀ β : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hβ : 2 * Real.log 2 / (s * d₀ / 80) ≤ β) :
    ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ (mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps), C.IsGood Δ s d₀ →
      (C.memory R Δ s d₀).Robust r ((C.memory R Δ s d₀).rate (max r rA) Δ) (SamplerDynamics rA ((n : ℝ) ^ c₀) β) := by
  exact css_sampler Δ r rA s d₀ c₀ β hs hd₀ hβ

/-- **Theorem 1.2(c)**, for `Δ ≥ 1` and `n > 10 (r Δ / s + r) / d₀`, in particular for every `n ≥ n_loc`. -/
theorem main_1_2_c (Δ r : ℕ) (hΔ : 0 < Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (n mX mZ : ℕ) (C : CSSCode n mX mZ) (R : C.MinWeightReps)
    (hC : C.IsGood Δ s d₀) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n) : (C.memory R Δ s d₀).RobustUnitary r Δ := by
  exact css_unitary Δ r s d₀ hs hd₀ n mX mZ C R hC hn

section Instantiation

variable (N mX mZ : ℕ → ℕ) (C : ∀ i, CSSCode (N i) (mX i) (mZ i)) (w : ℕ) (δ s : ℝ) (r rdyn rA : ℕ) (K₀ α₀ c₀ : ℝ)
variable (α ρ cm : ℝ) (hC : IsLTCFamily N mX mZ C w α δ ρ cm) (hK₀ : 0 < K₀)
include hC hK₀

/-- **Theorem 1.3(i)** for every family with the properties of [CHLT26, Theorem 1.2], with `s = ρ c_m`, `Θ(n)` logical qubits and a
code space of dimension `2^k`. -/
theorem main_1_3_i :
    (∀ i, α * N i ≤ (C i).k ∧ (C i).k ≤ N i ∧
      Module.finrank ℂ (LinearMap.range ((C i).codeProj : Qubits (N i) →ₗ[ℂ] Qubits (N i))) = 2 ^ (C i).k) ∧
    StorageOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ := by
  have hs : 0 < ρ * cm := mul_pos hC.pos.2.2.2.1 hC.pos.2.2.2.2
  have hδ : 0 < δ := hC.pos.2.2.1
  have hlam : 0 ≤ ρ * cm * δ / 80 := by positivity
  refine ⟨fun i => ⟨hC.k_ge i, (Nat.sub_le _ _).trans (Nat.sub_le _ _), sec_2_2_code_dim_proof (C i)⟩, ?_, fun β hβ => ?_⟩
  · obtain ⟨n₀, h0⟩ := css_local (2 * w) r rdyn (ρ * cm) δ K₀ α₀ hs hδ hK₀
    obtain ⟨n₁, h1⟩ := css_filtered (2 * w) r rA (ρ * cm) δ K₀ α₀ hs hδ hK₀
    obtain ⟨n₂, h2⟩ := exists_nat_gt (10 * ((r : ℝ) * (2 * w : ℕ) / (ρ * cm) + r) / δ)
    filter_upwards [hC.eventually n₀, hC.eventually n₁, hC.eventually n₂] with i hi0 hi1 hi2 R
    have hg := hC.isGood i hi0.2
    refine ⟨(css_regular (C i) R (2 * w) hg.1 _ δ hs hδ hg.2.2).recovers,
      css_unitary _ r _ δ hs hδ _ _ _ (C i) R hg (h2.trans_le (by exact_mod_cast hi2.1)),
      fun β hβ => ⟨?_, ?_⟩⟩
    · exact (h0 _ hi0.1 _ _ (C i) R hg β hβ).mono
        (Memory.rate_anti _ hlam _ (max_le_max le_rfl (le_max_left _ _)))
    · exact (h1 _ hi1.1 _ _ (C i) R hg β hβ).mono
        (Memory.rate_anti _ hlam _ (max_le_max le_rfl (le_max_right _ _)))
  · obtain ⟨n₀, h0⟩ := css_sampler (2 * w) r rA (ρ * cm) δ c₀ β hs hδ hβ
    filter_upwards [hC.eventually n₀] with i hi R
    exact (h0 _ hi.1 _ _ (C i) R (hC.isGood i hi.2)).mono
      (Memory.rate_anti _ hlam _ (max_le_max le_rfl (le_max_right _ _)))

/-- **Theorem 1.3(ii)** for every such family. -/
theorem main_1_3_ii : SlowMixingOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ := by
  intro β ε hβ _ hε
  have hs : 0 < ρ * cm := mul_pos hC.pos.2.2.2.1 hC.pos.2.2.2.2
  have hδ : 0 < δ := hC.pos.2.2.1
  have hstore := (main_1_3_i N mX mZ C w δ r rdyn rA K₀ α₀ c₀ α ρ cm hC hK₀).2
  obtain ⟨n₃, h3⟩ := Memory.mixing_sizes
    (kappa0 (ρ * cm * δ / 80) (max 1 (((max r (max rdyn rA) : ℕ) : ℝ) * (2 * w : ℕ))) / 8) ε
    (div_pos (h6_kappa0_pos _ _ (by positivity) (lt_max_of_lt_left one_pos)) (by norm_num)) hε
  filter_upwards [hstore.1, hstore.2 β hβ, hC.eventually n₃] with i h1 h2 hi R M D hD
  have hg := hC.isGood i hi.2
  have hreg : M.Regular := css_regular (C i) R (2 * w) hg.1 _ δ hs hδ hg.2.2
  have hdim := h15_code_dim (C i) (hC.one_le_k i hi.2)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Memory.Robust.mixesSlowly hreg hdim ((h1 R).2.2 β hβ).1 β ε (h3 _ hi.1)
  · exact Memory.Robust.mixesSlowly hreg hdim ((h1 R).2.2 β hβ).2 β ε (h3 _ hi.1)
  · exact Memory.Robust.mixesSlowly hreg hdim (h2 R) β ε (h3 _ hi.1)

/-- **Theorem 1.3(iii)** for every such family. -/
theorem main_1_3_iii : SmallGapOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ := by
  intro β c' hβ hc'
  have hs : 0 < ρ * cm := mul_pos hC.pos.2.2.2.1 hC.pos.2.2.2.2
  have hδ : 0 < δ := hC.pos.2.2.1
  have hβ0 : 0 < β := beta_pos (by positivity) hβ
  have hstore := (main_1_3_i N mX mZ C w δ r rdyn rA K₀ α₀ c₀ α ρ cm hC hK₀).2
  obtain ⟨n₃, h3⟩ := Memory.gap_sizes (2 * w) (ρ * cm * δ / 80) β _ c' (by positivity) hβ0.le
    (div_pos (h6_kappa0_pos _ _ (by positivity) (lt_max_of_lt_left one_pos)) (by norm_num)) hc'
  filter_upwards [hstore.1, hstore.2 β hβ, hC.eventually n₃] with i h1 h2 hi R M
  have hg := hC.isGood i hi.2
  have hreg : M.Regular := css_regular (C i) R (2 * w) hg.1 _ δ hs hδ hg.2.2
  have hen : M.EnergyLe (2 * w) := css_energy (C i) R (2 * w) hg.1 _ δ
  have hdim := h15_code_dim (C i) (hC.one_le_k i hi.2)
  obtain ⟨hhalf, hfinal⟩ := h3 _ hi.1
  exact ⟨Memory.Robust.gapLe hreg hen hdim hβ0.le hhalf hfinal ((h1 R).2.2 β hβ).1,
    Memory.Robust.gapLe hreg hen hdim hβ0.le hhalf hfinal ((h1 R).2.2 β hβ).2,
    Memory.Robust.samplerGapLe hreg hen hdim hβ0 hhalf hfinal (h2 R)⟩

end Instantiation

/-- **Theorem 1.3**: such families exist, given [CHLT26, Theorem 1.2]. -/
theorem main_1_3 (hCHLT : CHLT26) (r rdyn rA : ℕ) (K₀ α₀ c₀ : ℝ) (hK₀ : 0 < K₀) :
    ∃ N mX mZ C w α δ ρ cm, IsLTCFamily N mX mZ C w α δ ρ cm ∧
      (∀ i, α * N i ≤ (C i).k ∧ (C i).k ≤ N i ∧
        Module.finrank ℂ (LinearMap.range ((C i).codeProj : Qubits (N i) →ₗ[ℂ] Qubits (N i))) = 2 ^ (C i).k) ∧
      StorageOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ ∧ SlowMixingOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ ∧
      SmallGapOfFamily N mX mZ C w δ (ρ * cm) r rdyn rA K₀ α₀ c₀ := by
  obtain ⟨N, mX, mZ, C, w, α, δ, ρ, cm, hC⟩ := hCHLT
  have h1 := main_1_3_i N mX mZ C w δ r rdyn rA K₀ α₀ c₀ α ρ cm hC hK₀
  exact ⟨N, mX, mZ, C, w, α, δ, ρ, cm, hC, h1.1, h1.2,
    main_1_3_ii N mX mZ C w δ r rdyn rA K₀ α₀ c₀ α ρ cm hC hK₀,
    main_1_3_iii N mX mZ C w δ r rdyn rA K₀ α₀ c₀ α ρ cm hC hK₀⟩

/-- **Theorem 1.4**: every stabilizer code with qubit incidence at most `Δ` and a linear Pauli energy barrier, with the
reachability decoder: the exact recovery from Pauli noise, and storage for the local and the filtered dynamics. -/
theorem main_1_4 (Δ r rdyn rA : ℕ) (b K₀ α₀ : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) → IsDensity τ₀ →
      S.sector 0 * τ₀ * S.sector 0 = τ₀ →
      let M := S.memory Δ b R τ₀
      M.Recovers ∧ ∀ β, 2 * Real.log 2 / (b / 32) ≤ β →
        M.Robust r (M.rate (max r rdyn) Δ) (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) ∧
        M.Robust r (M.rate (max r rA) Δ) (FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β) := by
  obtain ⟨n₀, h0⟩ := stab_local Δ r rdyn b K₀ α₀ hb hK₀
  obtain ⟨n₁, h1⟩ := stab_filtered Δ r rA b K₀ α₀ hb hK₀
  obtain ⟨n₂, h2⟩ := exists_level Δ 0 b
  refine ⟨max n₀ (max n₁ n₂), fun n hn m S R τ₀ hinc hbar hτ₀ hτ₀c => ?_⟩
  have hn0 := le_of_max_le_left hn
  have hn1 := le_of_max_le_left (le_of_max_le_right hn)
  have hn2 := le_of_max_le_right (le_of_max_le_right hn)
  exact ⟨(stab_regular S Δ 0 hinc b hb hbar (h2 n hn2) R τ₀ hτ₀).recovers, fun β hβ =>
    ⟨h0 n hn0 m S R τ₀ hinc hbar hτ₀ hτ₀c β hβ, h1 n hn1 m S R τ₀ hinc hbar hτ₀ hτ₀c β hβ⟩⟩

/-- **Theorem 1.4**, unitary storage, for every `n ≥ n_loc^bar = 1 + ⌈max(4(rΔ + 1)/b, B/λ)⌉`. -/
theorem main_1_4_unitary (Δ r : ℕ) (b : ℝ) (hb : 0 < b) (n m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊)
    (τ₀ : Qubits n →L[ℂ] Qubits n) (hΔ : S.IncidenceLe Δ) (hE : S.BarrierAtLeast (b * n))
    (hτ₀ : IsDensity τ₀) (hτ₀' : S.sector 0 * τ₀ * S.sector 0 = τ₀)
    (hn : 1 + ⌈max (4 * ((r : ℝ) * Δ + 1) / b) (max 1 ((r : ℝ) * Δ) / (b / 32))⌉₊ ≤ n) : (S.memory Δ b R τ₀).RobustUnitary r Δ := by
  exact stab_unitary Δ r b hb n m S R τ₀ hΔ hE hτ₀ hτ₀' hn

/-- **Theorem 1.4**, the statements for a fixed inverse temperature: the samplers, and "Moreover", mixing and gap for all three classes. -/
theorem main_1_4_fixed_temperature (Δ r rdyn rA : ℕ) (b K₀ α₀ c₀ β ε c' : ℝ) (hb : 0 < b) (hK₀ : 0 < K₀)
    (hβ : 2 * Real.log 2 / (b / 32) ≤ β) (hε : 0 < ε ∧ ε < 1 / 2)
    (hc' : c' < kappa0 (b / 32) (max 1 (((max r (max rdyn rA) : ℕ) : ℝ) * Δ)) / 8) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (m : ℕ) (S : StabCode n m) (R : S.ReachReps ⌊3 * b * n / 4⌋₊) (τ₀ : Qubits n →L[ℂ] Qubits n),
      S.IncidenceLe Δ → S.BarrierAtLeast (b * n) → (∀ a, S.cx a ≠ 0 ∨ S.cz a ≠ 0) → IsDensity τ₀ →
      S.sector 0 * τ₀ * S.sector 0 = τ₀ → 2 ≤ Module.finrank ℂ (LinearMap.range (S.sector 0 : Qubits n →ₗ[ℂ] Qubits n)) →
      let M := S.memory Δ b R τ₀
      M.Robust r (M.rate (max r rA) Δ) (SamplerDynamics rA ((n : ℝ) ^ c₀) β) ∧
      (∀ D ∈ [LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β, FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β,
        SamplerDynamics rA ((n : ℝ) ^ c₀) β], M.MixesSlowly r (M.rate (max r (max rdyn rA)) Δ) β ε D) ∧
      M.GapLe r β (Real.exp (-c' * n)) (LocalDynamics rdyn (K₀ * (n : ℝ) ^ α₀) β) ∧
      M.GapLe r β (Real.exp (-c' * n)) (FilteredDynamics (max r rA) (K₀ * (n : ℝ) ^ α₀) β) ∧
      M.SamplerGapLe r rA ((n : ℝ) ^ c₀) β (Real.exp (-c' * n)) := by
  have hlam : 0 < b / 32 := by positivity
  have hβ0 : 0 < β := beta_pos hlam hβ
  have hc : 0 < kappa0 (b / 32) (max 1 (((max r (max rdyn rA) : ℕ) : ℝ) * Δ)) / 8 :=
    div_pos (h6_kappa0_pos _ _ hlam (lt_max_of_lt_left one_pos)) (by norm_num)
  obtain ⟨n₀, h0⟩ := stab_local Δ r rdyn b K₀ α₀ hb hK₀
  obtain ⟨n₁, h1⟩ := stab_filtered Δ r rA b K₀ α₀ hb hK₀
  obtain ⟨n₂, h2⟩ := stab_sampler Δ r rA b c₀ β hb hβ
  obtain ⟨n₃, h3⟩ := exists_level Δ 0 b
  obtain ⟨n₄, h4⟩ := Memory.mixing_sizes _ ε hc hε.2
  obtain ⟨n₅, h5⟩ := Memory.gap_sizes Δ (b / 32) β _ c' hlam.le hβ0.le hc hc'
  refine ⟨max (max n₀ n₁) (max (max n₂ n₃) (max n₄ n₅)),
    fun n hn m S R τ₀ hinc hbar hnt hτ₀ hτ₀c hdim => ?_⟩
  obtain ⟨⟨hn0, hn1⟩, ⟨hn2, hn3⟩, hn4, hn5⟩ :
      (n₀ ≤ n ∧ n₁ ≤ n) ∧ (n₂ ≤ n ∧ n₃ ≤ n) ∧ n₄ ≤ n ∧ n₅ ≤ n := by
    simpa only [ge_iff_le, max_le_iff] using hn
  intro M
  have hreg : M.Regular := stab_regular S Δ 0 hinc b hb hbar (h3 n hn3) R τ₀ hτ₀
  have hen : M.EnergyLe Δ := stab_energy S Δ hinc hnt b R τ₀
  have hsamp := h2 n hn2 m S R τ₀ hinc hbar hnt hτ₀ hτ₀c
  have r1 := (h0 n hn0 m S R τ₀ hinc hbar hτ₀ hτ₀c β hβ).mono
    (Memory.rate_anti M hlam.le Δ (max_le_max (le_refl r) (le_max_left rdyn rA)))
  have r2 := (h1 n hn1 m S R τ₀ hinc hbar hτ₀ hτ₀c β hβ).mono
    (Memory.rate_anti M hlam.le Δ (max_le_max (le_refl r) (le_max_right rdyn rA)))
  have r3 := hsamp.mono
    (Memory.rate_anti M hlam.le Δ (max_le_max (le_refl r) (le_max_right rdyn rA)))
  obtain ⟨hhalf, hfinal⟩ := h5 n hn5
  refine ⟨hsamp, fun D hD => ?_, Memory.Robust.gapLe hreg hen hdim hβ0.le hhalf hfinal r1,
    Memory.Robust.gapLe hreg hen hdim hβ0.le hhalf hfinal r2,
    Memory.Robust.samplerGapLe hreg hen hdim hβ0 hhalf hfinal r3⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl
  · exact Memory.Robust.mixesSlowly hreg hdim r1 β ε (h4 n hn4)
  · exact Memory.Robust.mixesSlowly hreg hdim r2 β ε (h4 n hn4)
  · exact Memory.Robust.mixesSlowly hreg hdim r3 β ε (h4 n hn4)

end PassiveMemory
