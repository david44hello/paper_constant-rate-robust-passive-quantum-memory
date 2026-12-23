-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.TransferDiamond
public import PassiveMemory.Proofs.GibbsInvariance
public import PassiveMemory.Proofs.Storage
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary

/-!
# Diamond-norm storage under local Markovian dynamics

For any decoder whose Heisenberg picture commutes with the unperturbed Hamiltonian and has vanishing
local commutators on the low-energy window, a local Lindblad evolution with a stationary Gibbs state
stores the code for an exponentially long time.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

local notation "adj" => ContinuousLinearMap.adjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### The local generator and its trace dual as superoperators -/

/-- The local Lindblad generator `ρ ↦ -i γ [H, ρ] + Σ_μ T_μ ρ S_μ†`, written as a sum of sandwich
superoperators. -/
noncomputable def rl_gen {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E) (T S : ι → E →L[ℂ] E) :
    SuperOp E E :=
  (-(Complex.I * γ)) • (sandwich H 1 - sandwich 1 (adj H)) + ∑ μ, sandwich (T μ) (S μ)

/-- The trace dual `X ↦ i γ [H, X] + Σ_μ S_μ† X T_μ` of the local Lindblad generator. -/
noncomputable def rl_dual {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E) (T S : ι → E →L[ℂ] E) :
    SuperOp E E :=
  (-(Complex.I * γ)) • (sandwich 1 (adj H) - sandwich H 1) + ∑ μ, sandwich (adj (S μ)) (adj (T μ))

omit [FiniteDimensional ℂ E] in
/-- The superoperator `rl_gen` acts as the local Lindblad generator. -/
theorem rl_gen_apply {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E) (T S : ι → E →L[ℂ] E)
    (X : E →L[ℂ] E) : rl_gen γ H T S X = lindbladLocal γ H T S X := by
  simp only [rl_gen, lindbladLocal, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, am_sandwich_apply, ← ContinuousLinearMap.star_eq_adjoint, star_one,
    star_star, ← ContinuousLinearMap.mul_def, mul_one, one_mul, mul_assoc]

/-- The superoperator `rl_dual` is the trace dual of `rl_gen`. -/
theorem rl_isTraceDual {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E) (T S : ι → E →L[ℂ] E) :
    IsTraceDual (rl_gen γ H T S) (rl_dual γ H T S) := by
  have h := (((isTraceDual_sandwich H 1).sub (isTraceDual_sandwich 1 (adj H))).smul
    (-(Complex.I * γ))).add
    (isTraceDual_sum Finset.univ fun μ _ => isTraceDual_sandwich (T μ) (S μ))
  rw [ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_adjoint] at h
  exact h

omit [FiniteDimensional ℂ E] in
/-- The norm of the local generator: `‖L(X)‖ ≤ (2 |γ| ‖H‖ + Σ_μ ‖T_μ‖ ‖S_μ‖) ‖X‖`. -/
theorem rl_norm_lindbladLocal_le {ι : Type*} [Fintype ι] (γ : ℝ) (H : E →L[ℂ] E)
    (T S : ι → E →L[ℂ] E) (X : E →L[ℂ] E) :
    ‖lindbladLocal γ H T S X‖ ≤ (|γ| * (2 * ‖H‖) + ∑ μ, ‖T μ‖ * ‖S μ‖) * ‖X‖ := by
  have hcoef : ‖-(Complex.I * (γ : ℂ))‖ = |γ| := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖(-(Complex.I * γ)) • (H * X - X * H)‖ ≤ |γ| * (2 * ‖H‖) * ‖X‖ := by
    rw [norm_smul, hcoef]
    have hc : ‖H * X - X * H‖ ≤ 2 * ‖H‖ * ‖X‖ :=
      calc ‖H * X - X * H‖ ≤ ‖H * X‖ + ‖X * H‖ := norm_sub_le _ _
        _ ≤ ‖H‖ * ‖X‖ + ‖X‖ * ‖H‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖H‖ * ‖X‖ := by ring
    calc |γ| * ‖H * X - X * H‖ ≤ |γ| * (2 * ‖H‖ * ‖X‖) :=
          mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ = |γ| * (2 * ‖H‖) * ‖X‖ := by ring
  have h2 : ‖∑ μ, T μ * X * star (S μ)‖ ≤ (∑ μ, ‖T μ‖ * ‖S μ‖) * ‖X‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    calc ‖T μ * X * star (S μ)‖ ≤ ‖T μ * X‖ * ‖star (S μ)‖ := norm_mul_le _ _
      _ ≤ ‖T μ‖ * ‖X‖ * ‖S μ‖ := by
          rw [norm_star]
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖T μ‖ * ‖S μ‖ * ‖X‖ := by ring
  unfold lindbladLocal
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-! ### The ampliated dual generator -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- Reversing a commutator flips the sign of its coefficient: `(-c) (B - A) = c (A - B)`. -/
theorem rl_neg_smul_sub (c : ℂ) (A B : E →L[ℂ] E) : (-c) • (B - A) = c • (A - B) := by
  rw [neg_smul, ← smul_neg, neg_sub]

omit [FiniteDimensional ℂ E] in
/-- With `Σ_μ S_μ† T_μ = 0`, the dual generator `th_dualOp` equals `i γ [H, D] + Σ_μ S_μ† D T_μ`. -/
theorem rl_dualOp_eq {ι : Type*} [Fintype ι] (γ : ℝ) (H D : E →L[ℂ] E) (T S : ι → E →L[ℂ] E)
    (htr : ∑ μ, star (S μ) * T μ = 0) :
    th_dualOp γ H D T S = (Complex.I * γ) • (H * D - D * H) + ∑ μ, star (S μ) * D * T μ := by
  have hsplit : ∑ μ, star (S μ) * (D * T μ - T μ * D) =
      ∑ μ, star (S μ) * D * T μ - (∑ μ, star (S μ) * T μ) * D := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_sub, mul_assoc, mul_assoc]
  unfold th_dualOp
  rw [hsplit, htr, zero_mul, sub_zero]

/-- The constraint `Σ_μ S_μ† T_μ = 0` persists after tensoring with the identity. -/
theorem rl_trace_rTensor {ι : Type*} [Fintype ι] (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] (T S : ι → E →L[ℂ] E)
    (htr : ∑ μ, star (S μ) * T μ = 0) :
    ∑ μ, star ((S μ).rTensor R) * (T μ).rTensor R = 0 := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have h := congrArg (referenceLift (E := E) R) htr
  simp only [map_sum, map_mul, map_star, map_zero] at h
  exact h

/-- The ampliation of the trace dual is `i γ [H ⊗ 1, D] + Σ_μ (S_μ ⊗ 1)† D (T_μ ⊗ 1)`. -/
theorem rl_ampl_dual {ι : Type*} [Fintype ι] (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] (γ : ℝ) (H : E →L[ℂ] E)
    (T S : ι → E →L[ℂ] E) (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (rl_dual γ H T S) R D = (Complex.I * γ) • (H.rTensor R * D - D * H.rTensor R) +
      ∑ μ, star ((S μ).rTensor R) * D * (T μ).rTensor R := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  simp only [rl_dual, ampl_add_left, ampl_smul_left, ampl_sub_left, ampl_sum_left, ampl_sandwich,
    ContinuousLinearMap.adjoint_rTensor, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.rTensor_one,
    ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, mul_one, one_mul,
    mul_assoc]
  congr 1
  exact rl_neg_smul_sub _ _ _

/-- The ampliated dual generator applied to an observable `D` that commutes with `H₀ ⊗ 1`, has
norm at most one and has local commutators vanishing on `ran (P ⊗ 1)` obeys the norm bound
`2 a (1 + b)`, and the same bound times `w` after `Q ⊗ 1` when `‖(1 - P ⊗ 1)(Q ⊗ 1)‖ ≤ w`. -/
theorem rl_ampl_dual_bounds {ι : Type*} [Fintype ι] (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] (γ : ℝ) (H₀ V P Q : E →L[ℂ] E)
    (T S : ι → E →L[ℂ] E) (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R))
    (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * P.rTensor R = 0)
    (hDT : ∀ μ, (D * (T μ).rTensor R - (T μ).rTensor R * D) * P.rTensor R = 0)
    (htr : ∑ μ, star (S μ) * T μ = 0) (a b w : ℝ) (hγ : |γ| ≤ a)
    (hTS : ∑ μ, ‖T μ‖ * ‖S μ‖ ≤ a) (hV : ‖V‖ ≤ b)
    (hwin : ‖(1 - P.rTensor R) * Q.rTensor R‖ ≤ w) :
    ‖ampl (rl_dual γ (H₀ + V) T S) R D‖ ≤ 2 * a * (1 + b) ∧
      ‖ampl (rl_dual γ (H₀ + V) T S) R D * Q.rTensor R‖ ≤ 2 * a * (1 + b) * w := by
  have hM : ampl (rl_dual γ (H₀ + V) T S) R D =
      th_dualOp γ (H₀.rTensor R + V.rTensor R) D (fun μ => (T μ).rTensor R)
        (fun μ => (S μ).rTensor R) := by
    rw [rl_ampl_dual, rl_dualOp_eq _ _ _ _ _ (rl_trace_rTensor R T S htr),
      ContinuousLinearMap.rTensor_add]
  have hTS' : ∑ μ, ‖(T μ).rTensor R‖ * ‖(S μ).rTensor R‖ ≤ a :=
    (Finset.sum_le_sum fun μ _ => mul_le_mul (ContinuousLinearMap.norm_rTensor_le R _)
      (ContinuousLinearMap.norm_rTensor_le R _) (norm_nonneg _) (norm_nonneg _)).trans hTS
  have hnorm := th_dualOp_norm_le γ (H₀.rTensor R) (V.rTensor R) D (fun μ => (T μ).rTensor R)
    (fun μ => (S μ).rTensor R) hD hDH₀ a b hγ hTS'
    ((ContinuousLinearMap.norm_rTensor_le R V).trans hV)
  have hMP := th_dualOp_mul_proj γ (H₀.rTensor R) (V.rTensor R) D (P.rTensor R)
    (fun μ => (T μ).rTensor R) (fun μ => (S μ).rTensor R) hDH₀ hDV hDT
  rw [hM]
  refine ⟨hnorm, ?_⟩
  have hsplit : th_dualOp γ (H₀.rTensor R + V.rTensor R) D (fun μ => (T μ).rTensor R)
        (fun μ => (S μ).rTensor R) * Q.rTensor R =
      th_dualOp γ (H₀.rTensor R + V.rTensor R) D (fun μ => (T μ).rTensor R)
        (fun μ => (S μ).rTensor R) * ((1 - P.rTensor R) * Q.rTensor R) := by
    rw [← mul_assoc, mul_sub, mul_one, hMP, sub_zero]
  rw [hsplit]
  exact (norm_mul_le _ _).trans
    (mul_le_mul hnorm hwin (norm_nonneg _) ((norm_nonneg _).trans hnorm))

/-! ### The storage bound -/

/-- Diamond-norm storage for a local Lindblad generator. -/
theorem sec_7_reduction_local_proof {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hK₀ : 0 < K₀) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → E →L[ℂ] E)
    (htrace : ∀ s, ∑ μ, star (S s μ) * T s μ = 0)
    (hrate : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      |γ s| ≤ K₀ * (n : ℝ) ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * (n : ℝ) ^ α₀)
    (hstat : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      lindbladLocal (γ s) (H₀ + V) (T s) (S s) (gibbsState β (H₀ + V)) = 0)
    (Φ : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun s => lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X =
      ∫ s in (0 : ℝ)..t, lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0 ∧
        ∀ s μ, (ampl Decd R A * (T s μ).rTensor R - (T s μ).rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) := by
  -- Positivity of the exponents and of the size parameter `p`.
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hη : 0 < eta lam B := by
    unfold eta
    exact div_pos (mul_pos hlam hlog) (by linarith)
  have hκ : 0 < kappa0 lam B := lt_min hη hlog
  have hκη : kappa0 lam B ≤ eta lam B := min_le_left _ _
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow : 0 < (n : ℝ) ^ α₀ := Real.rpow_pos_of_pos hn0 _
  have hp : 0 < 2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) := by positivity
  have hb : ‖V‖ ≤ lam / 4 * n := hVn.trans (mul_le_mul_of_nonneg_right hε hn0.le)
  -- The generator in superoperator form.
  have hint' : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun s => rl_gen (γ s) (H₀ + V) (T s) (S s) (Φ s X)) MeasureTheory.volume 0 t := by
    intro X t ht
    simpa only [rl_gen_apply] using hint X t ht
  have hgen' : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X =
      ∫ s in (0 : ℝ)..t, rl_gen (γ s) (H₀ + V) (T s) (S s) (Φ s X) := by
    intro X t ht
    simpa only [rl_gen_apply] using hgen X t ht
  -- The Gibbs state is invariant.
  have hbound : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → ∀ X : E →L[ℂ] E,
      ‖rl_gen (γ s) (H₀ + V) (T s) (S s) X‖ ≤
        K₀ * (n : ℝ) ^ α₀ * (2 * ‖H₀ + V‖ + 1) * ‖X‖ := by
    filter_upwards [hrate] with s hs hs0 X
    obtain ⟨hγ, hTS⟩ := hs hs0
    rw [rl_gen_apply]
    refine (rl_norm_lindbladLocal_le _ _ _ _ X).trans ?_
    calc (|γ s| * (2 * ‖H₀ + V‖) + ∑ μ, ‖T s μ‖ * ‖S s μ‖) * ‖X‖
        ≤ (K₀ * (n : ℝ) ^ α₀ * (2 * ‖H₀ + V‖) + K₀ * (n : ℝ) ^ α₀) * ‖X‖ := by
          gcongr
      _ = K₀ * (n : ℝ) ^ α₀ * (2 * ‖H₀ + V‖ + 1) * ‖X‖ := by ring
  have hstat' : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      rl_gen (γ s) (H₀ + V) (T s) (S s) (gibbsState β (H₀ + V)) = 0 := by
    filter_upwards [hstat] with s hs hs0
    rw [rl_gen_apply]
    exact hs hs0
  have hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V) :=
    fun t ht => sec_4_2_gibbs_invariance_proof (gibbsState β (H₀ + V))
      (fun s => rl_gen (γ s) (H₀ + V) (T s) (S s)) Φ _ hbound hstat' hint' hgen' t ht
  -- The decoded dual generator is bounded, and small after the low-energy projection.
  have hM : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 → ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
        ‖ampl (rl_dual (γ s) (H₀ + V) (T s) (S s)) R (ampl Decd R A)‖ ≤
            2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) ∧
        ‖ampl (rl_dual (γ s) (H₀ + V) (T s) (S s)) R (ampl Decd R A) *
            (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
          2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) * Real.exp (-(kappa0 lam B) * n / 2) := by
    intro R _ _ _ A hA
    obtain ⟨hD, hDH₀, hDV, hDT⟩ := hP R A hA
    have hwin := (lemma_3_2_reference_proof R H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband
      (5 * lam / 2) (16 * lam) (by linarith)).1
    have hexp : Real.exp (-(eta lam B) * n) ≤ Real.exp (-(kappa0 lam B) * n / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hκη hn0.le, mul_pos hκ hn0]
    filter_upwards [hrate] with s hs hs0
    obtain ⟨hγ, hTS⟩ := hs hs0
    obtain ⟨h1, h2⟩ := rl_ampl_dual_bounds R (γ s) H₀ V (specProj H₀ (16 * lam * n))
      (specProj (H₀ + V) (5 * lam / 2 * n)) (T s) (S s) (ampl Decd R A) hD hDH₀ hDV (hDT s)
      (htrace s) _ _ _ hγ hTS hb hwin
    have hpe : 2 * (K₀ * (n : ℝ) ^ α₀) * (1 + lam / 4 * n) =
        2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) := by ring
    rw [hpe] at h1 h2
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left hexp hp.le)⟩
  exact lemma_4_2_diamond_proof H₀ V hH₀ hV n hn B lam ε β _ hB hlam hp hVn hε hband hdim hβ Φ
    (fun s => rl_gen (γ s) (H₀ + V) (T s) (S s)) (fun s => rl_dual (γ s) (H₀ + V) (T s) (S s))
    hΦ hΦgibbs (fun s => rl_isTraceDual _ _ _ _) hint' hgen' Dec Decd hDec hDecd hM hsize K 𝓕 h𝓕
    hsupp t ht₀ ht

end PassiveMemory
