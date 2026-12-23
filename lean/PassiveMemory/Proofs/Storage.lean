-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Spectral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The storage estimate from its ingredients

The storage estimate in abstract operator form follows from three inputs proved elsewhere: the
spectral-window overlap bound, time-uniform energy confinement, and the decoded-observable estimate.
The link is the dual generator `M = i γ [H, D] + Σ_μ S_μ† [D, T_μ]`: it satisfies
`Tr(D L(ρ)) = Tr(M ρ)` (because `Σ_μ S_μ† T_μ = 0`), it vanishes on the low-energy subspace of `H₀`,
and its norm is at most `p = 2 K₀ n^{α₀} (1 + (λ/4) n)`.
-/

@[expose] public section

namespace PassiveMemory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### Linearity and cyclicity of the trace -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem th_tr_zero : tr (0 : E →L[ℂ] E) = 0 := by
  simp only [tr, ContinuousLinearMap.toLinearMap_zero, map_zero]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem th_tr_add (A B : E →L[ℂ] E) : tr (A + B) = tr A + tr B := by
  simp only [tr, ContinuousLinearMap.toLinearMap_add, map_add]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem th_tr_sub (A B : E →L[ℂ] E) : tr (A - B) = tr A - tr B := by
  simp only [tr, ContinuousLinearMap.toLinearMap_sub, map_sub]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem th_tr_smul (c : ℂ) (A : E →L[ℂ] E) : tr (c • A) = c * tr A := by
  simp only [tr, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem th_tr_sum {ι : Type*} (s : Finset ι) (f : ι → E →L[ℂ] E) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  simp only [tr, ContinuousLinearMap.toLinearMap_sum, map_sum]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem th_tr_mul_comm (A B : E →L[ℂ] E) : tr (A * B) = tr (B * A) :=
  LinearMap.trace_mul_comm ℂ (A : E →ₗ[ℂ] E) (B : E →ₗ[ℂ] E)

/-! ### The dual generator -/

/-- The dual generator `M = i γ [H, D] + Σ_μ S_μ† [D, T_μ]` of `L(ρ) = -i γ [H, ρ] + Σ_μ T_μ ρ S_μ†`
with respect to the observable `D`. -/
noncomputable def th_dualOp {ι : Type*} [Fintype ι] (γ : ℝ) (H D : E →L[ℂ] E)
    (T S : ι → E →L[ℂ] E) : E →L[ℂ] E :=
  (Complex.I * γ) • (H * D - D * H) + ∑ μ, star (S μ) * (D * T μ - T μ * D)

omit [FiniteDimensional ℂ E] in
/-- Duality: if `Σ_μ S_μ† T_μ = 0`, then `Tr(D L(ρ)) = Tr(M ρ)` for every `ρ`. -/
theorem th_duality {ι : Type*} [Fintype ι] (γ : ℝ) (H D : E →L[ℂ] E) (T S : ι → E →L[ℂ] E)
    (htr : ∑ μ, star (S μ) * T μ = 0) (ρ : E →L[ℂ] E) :
    tr (D * lindbladLocal γ H T S ρ) = tr (th_dualOp γ H D T S * ρ) := by
  have hcoh : tr (D * ((-(Complex.I * γ)) • (H * ρ - ρ * H))) =
      tr (((Complex.I * γ) • (H * D - D * H)) * ρ) := by
    have hcyc := th_tr_mul_comm (D * ρ) H
    rw [mul_smul_comm, th_tr_smul, smul_mul_assoc, th_tr_smul, mul_sub, sub_mul, th_tr_sub,
      th_tr_sub]
    simp only [mul_assoc] at hcyc ⊢
    rw [hcyc]
    ring
  have hzero : ∑ μ, tr (star (S μ) * T μ * (D * ρ)) = 0 := by
    rw [← th_tr_sum, ← Finset.sum_mul, htr, zero_mul, th_tr_zero]
  have hdis : tr (D * ∑ μ, T μ * ρ * star (S μ)) =
      tr ((∑ μ, star (S μ) * (D * T μ - T μ * D)) * ρ) := by
    rw [Finset.mul_sum, Finset.sum_mul, th_tr_sum, th_tr_sum]
    calc ∑ μ, tr (D * (T μ * ρ * star (S μ)))
        = ∑ μ, (tr (star (S μ) * (D * T μ) * ρ) - tr (star (S μ) * T μ * (D * ρ))) := by
          rw [Finset.sum_sub_distrib, hzero, sub_zero]
          refine Finset.sum_congr rfl fun μ _ => ?_
          have hcyc := th_tr_mul_comm (D * T μ * ρ) (star (S μ))
          simp only [mul_assoc] at hcyc ⊢
          exact hcyc
      _ = ∑ μ, tr (star (S μ) * (D * T μ - T μ * D) * ρ) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [mul_sub, sub_mul, th_tr_sub]
          simp only [mul_assoc]
  unfold lindbladLocal th_dualOp
  rw [mul_add, add_mul, th_tr_add, th_tr_add, hcoh, hdis]

omit [FiniteDimensional ℂ E] in
/-- The dual generator vanishes on a subspace `ran P` whenever `[D, V]` and every `[D, T_μ]` vanish
there, given `[D, H₀] = 0`. -/
theorem th_dualOp_mul_proj {ι : Type*} [Fintype ι] (γ : ℝ) (H₀ V D P : E →L[ℂ] E)
    (T S : ι → E →L[ℂ] E) (hDH₀ : D * H₀ = H₀ * D) (hDV : (D * V - V * D) * P = 0)
    (hDT : ∀ μ, (D * T μ - T μ * D) * P = 0) :
    th_dualOp γ (H₀ + V) D T S * P = 0 := by
  have hcomm : (H₀ + V) * D - D * (H₀ + V) = -(D * V - V * D) := by
    rw [add_mul, mul_add, hDH₀]
    abel
  unfold th_dualOp
  rw [add_mul, Finset.sum_mul, hcomm, smul_mul_assoc, neg_mul, hDV, neg_zero, smul_zero,
    zero_add]
  exact Finset.sum_eq_zero fun μ _ => by rw [mul_assoc, hDT μ, mul_zero]

omit [FiniteDimensional ℂ E] in
/-- A commutator with an operator of norm at most one has norm at most `2 ‖X‖`. -/
theorem th_norm_comm_le (D X : E →L[ℂ] E) (hD : ‖D‖ ≤ 1) : ‖D * X - X * D‖ ≤ 2 * ‖X‖ := by
  calc ‖D * X - X * D‖ ≤ ‖D * X‖ + ‖X * D‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * ‖X‖ + ‖X‖ * ‖D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1 * ‖X‖ + ‖X‖ * 1 := by gcongr
    _ = 2 * ‖X‖ := by ring

omit [FiniteDimensional ℂ E] in
/-- Norm bound for the dual generator: `‖M‖ ≤ 2 a (1 + b)` when `|γ| ≤ a`,
`Σ_μ ‖T_μ‖ ‖S_μ‖ ≤ a`, `‖V‖ ≤ b`, `‖D‖ ≤ 1` and `[D, H₀] = 0`. -/
theorem th_dualOp_norm_le {ι : Type*} [Fintype ι] (γ : ℝ) (H₀ V D : E →L[ℂ] E)
    (T S : ι → E →L[ℂ] E) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D) (a b : ℝ) (hγ : |γ| ≤ a)
    (hTS : ∑ μ, ‖T μ‖ * ‖S μ‖ ≤ a) (hV : ‖V‖ ≤ b) :
    ‖th_dualOp γ (H₀ + V) D T S‖ ≤ 2 * a * (1 + b) := by
  have hcomm : (H₀ + V) * D - D * (H₀ + V) = -(D * V - V * D) := by
    rw [add_mul, mul_add, hDH₀]
    abel
  have hcoef : ‖Complex.I * (γ : ℂ)‖ = |γ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖(Complex.I * γ) • ((H₀ + V) * D - D * (H₀ + V))‖ ≤ a * (2 * b) := by
    rw [norm_smul, hcomm, norm_neg, hcoef]
    exact mul_le_mul hγ ((th_norm_comm_le D V hD).trans (by linarith)) (norm_nonneg _)
      ((abs_nonneg _).trans hγ)
  have h2 : ‖∑ μ, star (S μ) * (D * T μ - T μ * D)‖ ≤ 2 * a := by
    calc ‖∑ μ, star (S μ) * (D * T μ - T μ * D)‖
        ≤ ∑ μ, ‖star (S μ) * (D * T μ - T μ * D)‖ := norm_sum_le _ _
      _ ≤ ∑ μ, 2 * (‖T μ‖ * ‖S μ‖) := Finset.sum_le_sum fun μ _ => by
          calc ‖star (S μ) * (D * T μ - T μ * D)‖
              ≤ ‖star (S μ)‖ * ‖D * T μ - T μ * D‖ := norm_mul_le _ _
            _ ≤ ‖S μ‖ * (2 * ‖T μ‖) := by
                rw [norm_star]
                exact mul_le_mul_of_nonneg_left (th_norm_comm_le D (T μ) hD) (norm_nonneg _)
            _ = 2 * (‖T μ‖ * ‖S μ‖) := by ring
      _ = 2 * ∑ μ, ‖T μ‖ * ‖S μ‖ := by rw [Finset.mul_sum]
      _ ≤ 2 * a := by linarith
  unfold th_dualOp
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ a * (2 * b) + 2 * a := add_le_add h1 h2
    _ = 2 * a * (1 + b) := by ring

/-! ### The storage estimate -/

/-- **The storage estimate** (abstract operator form), from three inputs proved elsewhere: the
spectral-window overlap bound `hwin`, time-uniform confinement `hconf`, and the decoded-observable
estimate `h42`. It is applied with `Q = 1{H₀ + V ≤ (5λ/2) n}`, `ρ_s = Φ_s(ρ₀)`, `κ₀ = min {η, log 2}`,
`p = 2 K₀ n^{α₀} (1 + (λ/4) n)` and the dual generator `M_s`. -/
theorem thm_1_1_abstract_of (H₀ V D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hK₀ : 0 < K₀)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → E →L[ℂ] E)
    (hDT : ∀ s μ, (D * T s μ - T s μ * D) * specProj H₀ (16 * lam * n) = 0)
    (htrace : ∀ s, ∑ μ, star (S s μ) * T s μ = 0)
    (hrate : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      |γ s| ≤ K₀ * n ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * n ^ α₀)
    (Φ : ℝ → (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E))
    (hΦpos : ∀ t, 0 ≤ t → ∀ A : E →L[ℂ] E, A.IsPositive → (Φ t A).IsPositive)
    (hΦtr : ∀ t, 0 ≤ t → ∀ A : E →L[ℂ] E, tr (Φ t A) = tr A)
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (ρ₀ : E →L[ℂ] E) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun s => tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀))) MeasureTheory.volume 0 t)
    (hmaster : ∀ t, 0 ≤ t → tr (D * Φ t ρ₀) - tr (D * ρ₀) =
      ∫ s in (0 : ℝ)..t, tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀)))
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * n ^ α₀ * (1 + lam / 4 * n)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (hwin : ‖(1 - specProj H₀ (16 * lam * n)) * specProj (H₀ + V) (5 * lam / 2 * n)‖ ≤
      Real.exp (-(eta lam B) * n))
    (hconf : ∀ t, 0 ≤ t → (tr ((1 - specProj (H₀ + V) (5 * lam / 2 * n)) * Φ t ρ₀)).re ≤
      3 * Real.exp (-(kappa0 lam B) * n))
    (h42 : ∀ (Q D : E →L[ℂ] E), IsSelfAdjoint Q → Q * Q = Q →
      ∀ (ρ M : ℝ → E →L[ℂ] E) (n : ℕ) (κ₀ p : ℝ), 0 < κ₀ → 0 < p →
      (∀ t, 0 ≤ t → IsDensity (ρ t)) →
      (∀ t, 0 ≤ t → (tr ((1 - Q) * ρ t)).re ≤ 3 * Real.exp (-κ₀ * n)) →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        ‖M t‖ ≤ p ∧ ‖M t * Q‖ ≤ p * Real.exp (-κ₀ * n / 2)) →
      (∀ t, 0 ≤ t → IntervalIntegrable (fun s => tr (M s * ρ s)) MeasureTheory.volume 0 t) →
      (∀ t, 0 ≤ t → tr (D * ρ t) - tr (D * ρ 0) = ∫ s in (0 : ℝ)..t, tr (M s * ρ s)) →
      (1 + Real.sqrt 3) * p ≤ Real.exp (κ₀ * n / 4) →
      ∀ t : ℝ, 0 ≤ t → t ≤ Real.exp (κ₀ / 8 * n) →
      ‖tr (D * (ρ t - ρ 0))‖ ≤ Real.exp (-(κ₀ / 8) * n))
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    ‖tr (D * (Φ t ρ₀ - ρ₀))‖ ≤ Real.exp (-(kappa0 lam B / 8) * n) := by
  -- Positivity of the exponents and of `p`.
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
  -- Duality turns the master equation into one driven by the dual generator.
  have hfun : (fun s => tr (D * lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s ρ₀))) =
      fun s => tr (th_dualOp (γ s) (H₀ + V) D (T s) (S s) * Φ s ρ₀) :=
    funext fun s => th_duality _ _ _ _ _ (htrace s) _
  rw [hfun] at hint hmaster
  have hΦ0 : tr (D * Φ 0 ρ₀) = tr (D * ρ₀) := by
    have h0 := hmaster 0 le_rfl
    rw [intervalIntegral.integral_same] at h0
    exact sub_eq_zero.mp h0
  -- The dual generator is bounded by `p`, and by `p e^{-κ₀ n / 2}` on `ran Q`.
  have hM : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      ‖th_dualOp (γ s) (H₀ + V) D (T s) (S s)‖ ≤ 2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) ∧
      ‖th_dualOp (γ s) (H₀ + V) D (T s) (S s) * specProj (H₀ + V) (5 * lam / 2 * n)‖ ≤
        2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) * Real.exp (-(kappa0 lam B) * n / 2) := by
    filter_upwards [hrate] with s hs hs0
    obtain ⟨hγ, hTS⟩ := hs hs0
    have hnorm : ‖th_dualOp (γ s) (H₀ + V) D (T s) (S s)‖ ≤
        2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) := by
      have hle := th_dualOp_norm_le (γ s) H₀ V D (T s) (S s) hD hDH₀ _ _ hγ hTS hb
      calc _ ≤ 2 * (K₀ * (n : ℝ) ^ α₀) * (1 + lam / 4 * n) := hle
        _ = 2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) := by ring
    refine ⟨hnorm, ?_⟩
    have hMP := th_dualOp_mul_proj (γ s) H₀ V D (specProj H₀ (16 * lam * n)) (T s) (S s) hDH₀ hDV
      (hDT s)
    have hsplit : th_dualOp (γ s) (H₀ + V) D (T s) (S s) * specProj (H₀ + V) (5 * lam / 2 * n) =
        th_dualOp (γ s) (H₀ + V) D (T s) (S s) *
          ((1 - specProj H₀ (16 * lam * n)) * specProj (H₀ + V) (5 * lam / 2 * n)) := by
      rw [sub_mul, one_mul, mul_sub, ← mul_assoc, hMP, zero_mul, sub_zero]
    have hexp : Real.exp (-(eta lam B) * n) ≤ Real.exp (-(kappa0 lam B) * n / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hκη hn0.le, mul_pos hκ hn0]
    rw [hsplit]
    calc _ ≤ _ := norm_mul_le _ _
      _ ≤ 2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n) * Real.exp (-(eta lam B) * n) :=
          mul_le_mul hnorm hwin (norm_nonneg _) hp.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp hp.le
  -- Apply the decoded-observable estimate.
  have key := h42 (specProj (H₀ + V) (5 * lam / 2 * n)) D (specProj_selfAdjoint _ _)
    (specProj_idem _ _) (fun s => Φ s ρ₀) (fun s => th_dualOp (γ s) (H₀ + V) D (T s) (S s)) n
    (kappa0 lam B) (2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n)) hκ hp
    (fun s hs => (And.intro (hΦpos s hs ρ₀ hρ₀.1) ((hΦtr s hs ρ₀).trans hρ₀.2) :
      IsDensity (Φ s ρ₀)))
    hconf hM hint
    (fun s hs => by
      have hm := hmaster s hs
      rw [← hΦ0] at hm
      exact hm)
    hsize t ht₀ ht
  have hshift : tr (D * (Φ t ρ₀ - ρ₀)) = tr (D * (Φ t ρ₀ - Φ 0 ρ₀)) := by
    rw [mul_sub, mul_sub, th_tr_sub, th_tr_sub, hΦ0]
  rw [hshift]
  exact key

end PassiveMemory
