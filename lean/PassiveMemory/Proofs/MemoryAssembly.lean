-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.MemoryStorage
public import PassiveMemory.Proofs.Css

/-!
# Common exponents, the gap of the samplers, and families of codes

The last steps between the storage theorems and the main theorems: the exponent falls when the support
bound grows, the sampler gap follows from storage and detailed balance, and a family of locally
testable codes satisfies (Q1)-(Q3) with uniform constants.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace InnerProduct

namespace PassiveMemory

variable {n : ℕ}

/-- The exponent falls when the support bound grows. -/
theorem kappa0_anti {lam : ℝ} (hlam : 0 ≤ lam) {B B' : ℝ} (hB : 0 < B) (h : B ≤ B') :
    kappa0 lam B' ≤ kappa0 lam B := by
  unfold kappa0 eta
  refine min_le_min_right _ (div_le_div_of_nonneg_left ?_ (by positivity) (by linarith))
  exact mul_nonneg hlam (Real.log_pos one_lt_two).le

theorem Memory.rate_anti (M : Memory n) (hlam : 0 ≤ M.lam) (Δ : ℕ) {rs rs' : ℕ} (h : rs ≤ rs') :
    M.rate rs' Δ ≤ M.rate rs Δ := by
  unfold Memory.rate
  have h1 : (rs : ℝ) * Δ ≤ (rs' : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
  have := kappa0_anti hlam (lt_max_of_lt_left one_pos) (max_le_max (le_refl (1 : ℝ)) h1)
  linarith

/-- Detailed balance is kept under multiplication by a real number. -/
theorem IsKMSDetailedBalance.smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {σ : E →L[ℂ] E} {L Ld : SuperOp E E}
    (h : IsKMSDetailedBalance σ L Ld) (κ : ℝ) :
    IsKMSDetailedBalance σ ((κ : ℂ) • L) ((κ : ℂ) • Ld) := by
  refine ⟨h.1.smul _, fun A B => ?_, fun A => ?_⟩
  · have h1 := h.2.1 A B
    unfold kmsInner at h1 ⊢
    rw [LinearMap.smul_apply, LinearMap.smul_apply, star_smul, Complex.star_def, Complex.conj_ofReal,
      mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, cf_tr_smul, cf_tr_smul, h1]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, h.2.2 A, mul_smul_comm, smul_mul_assoc]

/-- **Robust storage gives a small gap of the samplers.** -/
theorem Memory.Robust.samplerGapLe {M : Memory n} (hM : M.Regular) {Δ : ℕ}
    (hE : M.EnergyLe Δ)
    (hdim : 2 ≤ Module.finrank ℂ (LinearMap.range (M.P : Qubits n →ₗ[ℂ] Qubits n)))
    {r rA : ℕ} {c K β g : ℝ} (hβ : 0 < β) (hhalf : Real.exp (-c * n) ≤ 1 / 2)
    (hfinal : (n * (Real.log 2 + β * (Δ + 2 * (M.lam / 4))) / 2 + Real.log 2) / Real.exp (c * n) ≤ g)
    (h : M.Robust r c (SamplerDynamics rA K β)) : M.SamplerGapLe r rA K β g := by
  intro V hV ι _ γ A κ hA hκ hκK
  have hH : IsSelfAdjoint (M.H₀ + V) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) hE.selfAdjoint hV.1
  have hsol := sampler_evolution_is_channel β hβ γ hA.1 _ hH A κ hκ.le
  exact Memory.kmsGap_le_of_stores hM hE hdim hβ.le hhalf hfinal hV
    ((sampler_detailed_balance hβ hH hA).smul_real κ) hsol
    (h V hV _ ⟨ι, _, γ, A, κ, hA, hκ, hκK, rfl⟩ _ (Real.exp_pos _).le le_rfl)

/-! ### Families of locally testable codes -/

variable {N mX mZ : ℕ → ℕ} {C : ∀ i, CSSCode (N i) (mX i) (mZ i)} {w : ℕ} {α δ ρ cm : ℝ}

/-- The members of the family satisfy (Q1), (Q3) and linear distance with uniform constants. -/
theorem IsLTCFamily.isGood (h : IsLTCFamily N mX mZ C w α δ ρ cm) (i : ℕ) (hi : 0 < N i) :
    (C i).IsGood (2 * w) (ρ * cm) δ := by
  refine ⟨fun q => ?_, ?_, h.dist i⟩
  · obtain ⟨h₁, h₂⟩ := h.cols i q
    omega
  · exact prop_2_1_sound_proof (C i) ρ cm h.pos.2.2.2.1 h.pos.2.2.2.2 hi (h.checks i).1 (h.checks i).2
      (h.sound i).1 (h.sound i).2

/-- The number of logical qubits is at least one for every nonempty member. -/
theorem IsLTCFamily.one_le_k (h : IsLTCFamily N mX mZ C w α δ ρ cm) (i : ℕ) (hi : 0 < N i) :
    1 ≤ (C i).k := by
  have h1 : 0 < α * N i := mul_pos h.pos.2.1 (by exact_mod_cast hi)
  have h2 : (0 : ℝ) < (C i).k := h1.trans_le (h.k_ge i)
  exact_mod_cast h2

/-- A property of all large sizes holds for all large members of the family. -/
theorem IsLTCFamily.eventually (h : IsLTCFamily N mX mZ C w α δ ρ cm) (n₀ : ℕ) :
    ∀ᶠ i in atTop, n₀ ≤ N i ∧ 0 < N i := by
  filter_upwards [h.top.eventually_ge_atTop (max n₀ 1)] with i hi
  exact ⟨(le_max_left _ _).trans hi, (le_max_right n₀ 1).trans hi⟩

end PassiveMemory
