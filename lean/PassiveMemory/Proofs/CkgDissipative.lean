-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgDissLeaves
public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Proofs.FilteredBounds
public import PassiveMemory.Proofs.GaussFilter
public import PassiveMemory.Proofs.CssAssembly
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.CheckBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Proposition 5.5: the dissipative part of the CKG samplers

For the adjoint dissipator `Φ_γ†` of the CKG generator and a decoded observable `D`:
`‖(Φ_γ† ⊗ id_R)(D)‖ ≤ 2` and `‖(Φ_γ† ⊗ id_R)(D) Q_{5λ/2}‖ ≤ C₁ (1 + ε₀)² (1 + β)² n² e^{-η n/2}`
with `C₁ = 200`.

The proof follows the paper. Write `Ĵ = Â^a(ω) ⊗ I`, `K̂ = Σ_a ∫ γ Ĵ†Ĵ` and `Q̂ = Q_{5λ/2} ⊗ I`.

* Norm bound: `(Φ_γ† ⊗ id)(D) = Σ_a ∫ γ Ĵ† D Ĵ - ½ (K̂ D + D K̂)`, and operator Cauchy–Schwarz with
  the Plancherel bound `Σ_a ∫ γ ‖Ĵ u‖² ≤ ‖u‖²` gives `‖Σ_a ∫ γ Ĵ† D Ĵ‖ ≤ 1` and `‖K̂‖ ≤ 1`.
* Window bound: `(Φ_γ† ⊗ id)(D) Q̂ = ½ T₁ - ½ T₂` with `T₁ = Σ_a ∫ γ Ĵ† [D, Ĵ] Q̂` and
  `T₂ = Σ_a ∫ γ [D, Ĵ†] Ĵ Q̂`. Cauchy–Schwarz and Plancherel for `F(t) = [D, A(t) ⊗ I] Q̂` with
  Lemma 5.1(b) give `‖T₁‖ ≤ (6 + 2 ε n β) e^{-ηn}`; the pointwise bound on `[D, Ĵ†] Ĵ Q̂` and
  Corollary 5.4 give `‖T₂‖ ≤ β ((5λ/2 + ε) n + 8/β) ((6 + 4εnβ) e^{-ηn} + 2√2 e^{-ηn/2})`.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace
open ContinuousLinearMap MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ## Scalar facts -/

/-- Both CKG weights are continuous with values in `[0, 1]`. -/
theorem d55a_gamma (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β) :
    Continuous γ ∧ ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1 := by
  rcases hγ with rfl | rfl
  · refine ⟨?_, fun ω => ⟨(Real.exp_pos _).le, ?_⟩⟩
    · unfold gammaG
      exact Real.continuous_exp.comp ((((continuous_const.mul continuous_id).add
        continuous_const).pow 2).neg.div_const 2)
    · unfold gammaG
      rw [Real.exp_le_one_iff]
      have := sq_nonneg (β * ω + 1)
      linarith
  · refine ⟨?_, fun ω => ⟨(Real.exp_pos _).le, ?_⟩⟩
    · unfold gammaM
      exact Real.continuous_exp.comp (continuous_const.mul
        ((continuous_id.add continuous_const).max continuous_const)).neg
    · unfold gammaM
      rw [Real.exp_le_one_iff]
      have h0 : 0 ≤ β * max (ω + 1 / (2 * β)) 0 := mul_nonneg hβ.le (le_max_right _ _)
      linarith

/-- `‖f‖₁² / (2π) = β / √(2π) ≤ β`. -/
theorem d55a_F1 (β : ℝ) (hβ : 0 < β) :
    (∫ t : ℝ, |ckgFilter β t|) ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 ≤ β := by
  have habs : ∀ t, |ckgFilter β t| =
      Real.exp (-(t ^ 2) / β ^ 2) / Real.sqrt (β * Real.sqrt (Real.pi / 2)) :=
    fun t => abs_of_pos (gaussFilter_pos β hβ t)
  simp_rw [habs]
  rw [gaussFilter_integral β hβ,
    Real.sq_sqrt (show (0 : ℝ) ≤ Real.sqrt (2 * Real.pi) * β by positivity), inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.pi by positivity), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have h2 : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have h3 : 0 ≤ β * Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) - 1) :=
    mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
  nlinarith

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- A sum weighted by `‖A_a‖²` with `Σ ‖A_a‖² ≤ 1`. -/
theorem d55a_sum_le {ι : Type*} [Fintype ι] (A : ι → E →L[ℂ] E) (hAsum : ∑ a, ‖A a‖ ^ 2 ≤ 1)
    (f : ι → ℝ) (K : ℝ) (hK : 0 ≤ K) (hf : ∀ a, f a ≤ ‖A a‖ ^ 2 * K) : ∑ a, f a ≤ K :=
  calc ∑ a, f a ≤ ∑ a, ‖A a‖ ^ 2 * K := Finset.sum_le_sum fun a _ => hf a
    _ = (∑ a, ‖A a‖ ^ 2) * K := by rw [Finset.sum_mul]
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right hAsum hK
    _ = K := one_mul K

/-- `c (k e) c + 2 c √(2c) e' √c = c² (k e + 2 √2 e')`, the coefficient of the second term. -/
theorem d55a_c_identity (c M₀ k e e' : ℝ) (hc : 0 ≤ c) :
    c * k * e * (c ^ (1 : ℝ) * M₀) +
        2 * c * Real.sqrt (2 * c) * e' * (c ^ (1 / 2 : ℝ) * M₀) =
      c ^ 2 * M₀ * (k * e + 2 * Real.sqrt 2 * e') := by
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) c]
  have h := Real.mul_self_sqrt hc
  linear_combination (2 * c * Real.sqrt 2 * e' * M₀) * h

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The sum over the jump family of the second-term coefficients. -/
theorem d55a_T2_sum {ι : Type*} [Fintype ι] (A : ι → E →L[ℂ] E) (hAsum : ∑ a, ‖A a‖ ^ 2 ≤ 1)
    (F1 s β M₀ k e e' : ℝ) (hF1s : F1 ^ 2 * s ^ 2 ≤ β) (hF1 : 0 ≤ F1) (hs : 0 ≤ s)
    (hM₀ : 0 ≤ M₀) (hW : 0 ≤ k * e + 2 * Real.sqrt 2 * e') :
    ∑ a, ((‖A a‖ * F1 * s) * k * e * ((‖A a‖ * F1 * s) ^ (1 : ℝ) * M₀) +
        2 * (‖A a‖ * F1 * s) * Real.sqrt (2 * (‖A a‖ * F1 * s)) * e' *
          ((‖A a‖ * F1 * s) ^ (1 / 2 : ℝ) * M₀)) ≤
      β * M₀ * (k * e + 2 * Real.sqrt 2 * e') := by
  have hK : 0 ≤ β * M₀ * (k * e + 2 * Real.sqrt 2 * e') :=
    mul_nonneg (mul_nonneg ((mul_nonneg (sq_nonneg F1) (sq_nonneg s)).trans hF1s) hM₀) hW
  refine d55a_sum_le A hAsum _ _ hK fun a => ?_
  rw [d55a_c_identity _ _ _ _ _ (by positivity)]
  have hMW : 0 ≤ M₀ * (k * e + 2 * Real.sqrt 2 * e') := mul_nonneg hM₀ hW
  calc (‖A a‖ * F1 * s) ^ 2 * M₀ * (k * e + 2 * Real.sqrt 2 * e')
      = ‖A a‖ ^ 2 * (F1 ^ 2 * s ^ 2) * (M₀ * (k * e + 2 * Real.sqrt 2 * e')) := by ring
    _ ≤ ‖A a‖ ^ 2 * β * (M₀ * (k * e + 2 * Real.sqrt 2 * e')) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1s (sq_nonneg _)) hMW
    _ = ‖A a‖ ^ 2 * (β * M₀ * (k * e + 2 * Real.sqrt 2 * e')) := by ring

/-- The final arithmetic: the explicit window bound is at most
`200 (1 + λ/4)² (1 + β)² n² e^{-ηn/2}`. -/
theorem d55a_final (lam ε β e e' : ℝ) (n : ℕ) (hn : 1 ≤ n) (hlam : 0 < lam) (hε0 : 0 ≤ ε)
    (hε : ε ≤ lam / 4) (hβ : 0 < β) (he : 0 ≤ e) (hee : e ≤ e') :
    (6 + 2 * ε * n * β) * e / 2 +
        β * ((5 * lam / 2 + ε) * n + 8 / β) *
          ((6 + 4 * ε * n * β) * e + 2 * Real.sqrt 2 * e') / 2 ≤
      200 * (1 + lam / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 * e' := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he' : 0 ≤ e' := he.trans hee
  have hx0 : 0 ≤ lam / 4 := by positivity
  set P := (1 + lam / 4) * (1 + β) * n with hP
  have hP1 : 1 ≤ P := by
    have h1 : 1 ≤ (1 + lam / 4) * (1 + β) := by nlinarith
    nlinarith
  set S := ε * n * β with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ P := by
    have t1 : ε * (n * β) ≤ lam / 4 * (n * β) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    have t2 : 0 ≤ (n : ℝ) * (1 + lam / 4 + β) := by positivity
    nlinarith
  set T := β * ((5 * lam / 2 + ε) * n) with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hT : T ≤ 11 * P := by
    have h1 : 5 * lam / 2 + ε ≤ 11 * (1 + lam / 4) := by linarith
    have h2 : (5 * lam / 2 + ε) * n ≤ 11 * (1 + lam / 4) * n :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : T ≤ (1 + β) * (11 * (1 + lam / 4) * n) :=
      mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    linarith [h3, show (1 + β) * (11 * (1 + lam / 4) * n) = 11 * P by rw [hP]; ring]
  have h8 : β * ((5 * lam / 2 + ε) * n + 8 / β) = T + 8 := by
    rw [hTdef, mul_add]; field_simp
  have h4S : 4 * ε * n * β = 4 * S := by rw [hSdef]; ring
  have h2S : 2 * ε * n * β = 2 * S := by rw [hSdef]; ring
  have hsq : Real.sqrt 2 ≤ 3 / 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  rw [h8, h4S, h2S]
  have hW : (6 + 4 * S) * e + 2 * Real.sqrt 2 * e' ≤ (9 + 4 * S) * e' := by
    have := mul_le_mul_of_nonneg_left hee (show (0 : ℝ) ≤ 6 + 4 * S by positivity)
    nlinarith
  have hA1 : (6 + 2 * S) * e ≤ 8 * P * e' := by
    have := mul_le_mul_of_nonneg_left hee (show (0 : ℝ) ≤ 6 + 2 * S by positivity)
    nlinarith
  have hA2 : (T + 8) * ((6 + 4 * S) * e + 2 * Real.sqrt 2 * e') ≤ (19 * P) * (13 * P) * e' := by
    have k1 := mul_le_mul_of_nonneg_left hW (show (0 : ℝ) ≤ T + 8 by positivity)
    have k2 : (T + 8) * (9 + 4 * S) ≤ (19 * P) * (13 * P) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have k3 := mul_le_mul_of_nonneg_right k2 he'
    nlinarith
  have hPP : P * e' ≤ P ^ 2 * e' := mul_le_mul_of_nonneg_right (by nlinarith) he'
  have hgoal : 200 * (1 + lam / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 * e' = 200 * (P ^ 2 * e') := by
    rw [hP]; ring
  rw [hgoal]
  nlinarith [mul_nonneg (sq_nonneg P) he']

/-! ## Operator facts -/

omit [FiniteDimensional ℂ E] in
/-- `‖T - ½ (K D + D K)‖ ≤ 2` for `‖T‖, ‖K‖, ‖D‖ ≤ 1`. -/
theorem d55a_norm_combo {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T K D : G →L[ℂ] G) (hT : ‖T‖ ≤ 1) (hK : ‖K‖ ≤ 1) (hD : ‖D‖ ≤ 1) :
    ‖T - (1 / 2 : ℂ) • (K * D + D * K)‖ ≤ 2 := by
  have hKD : ‖K * D‖ ≤ 1 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg K, norm_nonneg D])
  have hDK : ‖D * K‖ ≤ 1 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg K, norm_nonneg D])
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖T - (1 / 2 : ℂ) • (K * D + D * K)‖ ≤ ‖T‖ + ‖(1 / 2 : ℂ) • (K * D + D * K)‖ :=
        norm_sub_le _ _
    _ ≤ ‖T‖ + 1 / 2 * (‖K * D‖ + ‖D * K‖) := by
        rw [norm_smul, hh]
        gcongr
        exact norm_add_le _ _
    _ ≤ 2 := by linarith

omit [FiniteDimensional ℂ E] in
/-- `‖½ T₁ - ½ T₂‖ ≤ x/2 + y/2`. -/
theorem d55a_half_combo {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T₁ T₂ : G →L[ℂ] G) (x y : ℝ) (h₁ : ‖T₁‖ ≤ x) (h₂ : ‖T₂‖ ≤ y) :
    ‖(1 / 2 : ℂ) • T₁ - (1 / 2 : ℂ) • T₂‖ ≤ x / 2 + y / 2 := by
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖(1 / 2 : ℂ) • T₁ - (1 / 2 : ℂ) • T₂‖ ≤ ‖(1 / 2 : ℂ) • T₁‖ + ‖(1 / 2 : ℂ) • T₂‖ :=
        norm_sub_le _ _
    _ = 1 / 2 * ‖T₁‖ + 1 / 2 * ‖T₂‖ := by rw [norm_smul, norm_smul, hh]
    _ ≤ x / 2 + y / 2 := by linarith

/-- The Plancherel bound `∫ γ ‖Ĵ u‖² ≤ ‖A‖² ‖u‖²`. -/
theorem d55a_quadJ (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (γ : ℝ → ℝ)
    (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (u : E ⊗[ℂ] R) :
    Integrable (fun ω => γ ω * ‖(oft β H A ω).rTensor R u‖ ^ 2) ∧
      ∫ ω, γ ω * ‖(oft β H A ω).rTensor R u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨hc, hb, hf⟩ := d55_filt_rTensor β hβ H A hH R 0 0
  have hf1 : ∀ ω, filtTransform β (fun t => (heis H A t).rTensor R) ω =
      (oft β H A ω).rTensor R := fun ω => (hf ω).1
  have h := d55_plancherel_quad (G := E ⊗[ℂ] R) β hβ (fun t => (heis H A t).rTensor R) hc
    ‖A‖ ‖A‖ 0 hb (norm_nonneg _) le_rfl (fun t => by simpa using hb t) γ hγm hγ u
  simp only [hf1] at h
  exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

/-- The Plancherel bound for the commutator:
`∫ γ ‖[D, Ĵ] Q̂ v‖² ≤ ‖A‖² ((6 + 2 ε n β) e^{-ηn})² ‖v‖²`. -/
theorem d55a_quadC (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hβ : 0 < β)
    (hAband : HasBandwidth H₀ A B) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDA : (D * A.rTensor R - A.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (v : E ⊗[ℂ] R) :
    Integrable (fun ω => γ ω * ‖((D * (oft β (H₀ + V) A ω).rTensor R -
        (oft β (H₀ + V) A ω).rTensor R * D) *
          (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R) v‖ ^ 2) ∧
      ∫ ω, γ ω * ‖((D * (oft β (H₀ + V) A ω).rTensor R -
        (oft β (H₀ + V) A ω).rTensor R * D) *
          (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R) v‖ ^ 2 ≤
        ‖A‖ ^ 2 * ((6 + 2 * ε * n * β) * Real.exp (-(eta lam B) * n)) ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨hc, hb, hf⟩ := d55_filt_rTensor β hβ (H₀ + V) A (hH₀.add hV) R D
    ((specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R)
  have hf2 : ∀ ω, filtTransform β (fun t => (D * (heis (H₀ + V) A t).rTensor R -
      (heis (H₀ + V) A t).rTensor R * D) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R) ω =
      (D * (oft β (H₀ + V) A ω).rTensor R - (oft β (H₀ + V) A ω).rTensor R * D) *
        (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R := fun ω => (hf ω).2
  have hQ1 : ‖(specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤ 1 :=
    (norm_rTensor_le R _).trans (norm_specProj_le _ _)
  have hε0 : 0 ≤ ε := h3_eps_nonneg V hn hVn
  have he0 : 0 ≤ Real.exp (-(eta lam B) * n) := (Real.exp_pos _).le
  have hM : ∀ t, ‖(D * (heis (H₀ + V) A t).rTensor R - (heis (H₀ + V) A t).rTensor R * D) *
      (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤ 2 * ‖A‖ := fun t =>
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hQ1).trans
      ((ev_comm_norm hD _).trans (by linarith [hb t])))
  have hlin : ∀ t, ‖(D * (heis (H₀ + V) A t).rTensor R - (heis (H₀ + V) A t).rTensor R * D) *
      (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
      ‖A‖ * 6 * Real.exp (-(eta lam B) * n) +
        ‖A‖ * (4 * ε * n) * Real.exp (-(eta lam B) * n) * |t| := by
    intro t
    have h := d55_comm_lift H₀ V A hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hAband R D hD
      hDH₀ hDV hDA t (5 / 2) (by norm_num) (by norm_num)
    rw [show (5 / 2 : ℝ) * lam * n = 5 * lam / 2 * n by ring] at h
    exact h.trans (le_of_eq (by ring))
  have hcont : Continuous (fun t => (D * (heis (H₀ + V) A t).rTensor R -
      (heis (H₀ + V) A t).rTensor R * D) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R) :=
    ((continuous_const.mul hc).sub (hc.mul continuous_const)).mul continuous_const
  have hc₀ : 0 ≤ ‖A‖ * 6 * Real.exp (-(eta lam B) * n) := by positivity
  have hc₁ : 0 ≤ ‖A‖ * (4 * ε * n) * Real.exp (-(eta lam B) * n) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) he0
  have h := d55_plancherel_quad (G := E ⊗[ℂ] R) β hβ _ hcont (2 * ‖A‖) _ _ hM hc₀ hc₁ hlin γ hγm
    hγ v
  simp only [hf2] at h
  exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

/-! ## The abstract proposition -/

/-- **Proposition 5.5**, abstract form with explicit constants, for `H = H₀ + V` on any
finite-dimensional space `E`. -/
theorem d55a_main {ι : Type*} [Fintype ι] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hβ : 0 < β) (hEmin : ∀ v : E, -(ε * n) * ‖v‖ ^ 2 ≤ (⟪v, (H₀ + V) v⟫_ℂ).re)
    (A : ι → E →L[ℂ] E) (hAsum : ∑ a, ‖A a‖ ^ 2 ≤ 1)
    (hAband : ∀ a, HasBandwidth H₀ (A a) B) (hAdband : ∀ a, HasBandwidth H₀ (star (A a)) B)
    (γ : ℝ → ℝ) (hγg : γ = gammaG β ∨ γ = gammaM β)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDA : ∀ a, (D * (A a).rTensor R - (A a).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDAd : ∀ a, (D * (star (A a)).rTensor R - (star (A a)).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0) :
    ‖ampl (ckgDissipatorDual β γ (H₀ + V) A) R D‖ ≤ 2 ∧
      ‖ampl (ckgDissipatorDual β γ (H₀ + V) A) R D *
          (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
        (6 + 2 * ε * n * β) * Real.exp (-(eta lam B) * n) / 2 +
          β * ((5 * lam / 2 + ε) * n + 8 / β) *
            ((6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) +
              2 * Real.sqrt 2 * Real.exp (-(eta lam B) * n / 2)) / 2 := by
  have hH : IsSelfAdjoint (H₀ + V) := hH₀.add hV
  obtain ⟨hγc, hγ⟩ := d55a_gamma β hβ γ hγg
  have hγm : Measurable γ := hγc.measurable
  have hγ0 : ∀ ω, 0 ≤ γ ω := fun ω => (hγ ω).1
  have hε0 : 0 ≤ ε := h3_eps_nonneg V hn hVn
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hreg := fun a => d55_oft_regular β hβ (H₀ + V) (A a) hH γ hγg
  have hφ : Continuous (referenceLift (E := E) R) :=
    (referenceLift (E := E) R).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hφn : ∀ X : E →L[ℂ] E, ‖referenceLift (E := E) R X‖ ≤ ‖X‖ := fun X => norm_rTensor_le R X
  have e : ∀ X : E →L[ℂ] E, referenceLift (E := E) R X = X.rTensor R := fun X => rfl
  obtain ⟨hsup, hZ, hT1i, hT2i, hsp1, hsp2⟩ := d55_split (G := E ⊗[ℂ] R)
    (referenceLift (E := E) R) hφ hφn γ hγc hγ0 (fun a => oft β (H₀ + V) (A a))
    (fun a => ‖A a‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹)
    (fun a => (hreg a).1) (fun a => (hreg a).2.1) (fun a => (hreg a).2.2) D
    ((specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R)
  simp only [e] at hZ hT1i hT2i hsp1 hsp2
  have hamp := d55_ampl_eq β γ (H₀ + V) A hsup R D
  have hXd : ∀ a ω, (star (oft β (H₀ + V) (A a) ω)).rTensor R =
      star ((oft β (H₀ + V) (A a) ω).rTensor R) :=
    fun a ω => map_star (referenceLift (E := E) R) _
  have hqJ := fun a u => d55a_quadJ β hβ (H₀ + V) (A a) hH γ hγm hγ R u
  have hXsum : ∀ u : E ⊗[ℂ] R, ∑ a, ∫ ω, γ ω * ‖(oft β (H₀ + V) (A a) ω).rTensor R u‖ ^ 2 ≤
      1 * ‖u‖ ^ 2 := fun u =>
    (d55a_sum_le A hAsum _ _ (sq_nonneg _) fun a => (hqJ a u).2).trans (le_of_eq (one_mul _).symm)
  have h1 : ‖(1 : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine ⟨?_, ?_⟩
  · -- the norm bound
    have hT0 := d55_cs (G := E ⊗[ℂ] R) γ hγ0 (fun a ω => (oft β (H₀ + V) (A a) ω).rTensor R)
      (fun a ω => (star (oft β (H₀ + V) (A a) ω)).rTensor R)
      (fun a ω => (oft β (H₀ + V) (A a) ω).rTensor R) hXd D 1 1 zero_le_one zero_le_one
      (fun a u => (hqJ a u).1) (fun a u => (hqJ a u).1) hXsum hXsum (fun a => hZ a D)
    have hK := d55_cs (G := E ⊗[ℂ] R) γ hγ0 (fun a ω => (oft β (H₀ + V) (A a) ω).rTensor R)
      (fun a ω => (star (oft β (H₀ + V) (A a) ω)).rTensor R)
      (fun a ω => (oft β (H₀ + V) (A a) ω).rTensor R) hXd 1 1 1 zero_le_one zero_le_one
      (fun a u => (hqJ a u).1) (fun a u => (hqJ a u).1) hXsum hXsum (fun a => hZ a 1)
    simp only [mul_one, Real.sqrt_one] at hT0 hK
    rw [hamp, hsp1]
    exact d55a_norm_combo _ _ _ (hT0.trans hD) (hK.trans h1) hD
  · -- the window bound
    have hqC := fun a v => d55a_quadC H₀ V (A a) hH₀ hV n hn B lam ε β hB hlam hBn hVn hε hband
      hβ (hAband a) γ hγm hγ R D hD hDH₀ hDV (hDA a) v
    have hYsum : ∀ v : E ⊗[ℂ] R, ∑ a, ∫ ω, γ ω * ‖((D * (oft β (H₀ + V) (A a) ω).rTensor R -
        (oft β (H₀ + V) (A a) ω).rTensor R * D) *
          (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R) v‖ ^ 2 ≤
        ((6 + 2 * ε * n * β) * Real.exp (-(eta lam B) * n)) ^ 2 * ‖v‖ ^ 2 := fun v =>
      d55a_sum_le A hAsum _ _ (by positivity) fun a =>
        (hqC a v).2.trans (le_of_eq (mul_assoc _ _ _))
    have hT1 := d55_cs (G := E ⊗[ℂ] R) γ hγ0 (fun a ω => (oft β (H₀ + V) (A a) ω).rTensor R)
      (fun a ω => (star (oft β (H₀ + V) (A a) ω)).rTensor R)
      (fun a ω => (D * (oft β (H₀ + V) (A a) ω).rTensor R -
        (oft β (H₀ + V) (A a) ω).rTensor R * D) *
          (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R) hXd 1 1
      (((6 + 2 * ε * n * β) * Real.exp (-(eta lam B) * n)) ^ 2) zero_le_one (sq_nonneg _)
      (fun a u => (hqJ a u).1) (fun a v => (hqC a v).1) hXsum hYsum
      (fun a => by simpa only [mul_one] using hT1i a)
    simp only [mul_one, one_mul] at hT1
    have hK₁ : 0 ≤ (6 + 2 * ε * n * β) * Real.exp (-(eta lam B) * n) := by positivity
    rw [Real.sqrt_sq hK₁] at hT1
    have hT2 := d55_int_bound (G := E ⊗[ℂ] R) γ hγ0
      (fun a ω => (D * (star (oft β (H₀ + V) (A a) ω)).rTensor R -
          (star (oft β (H₀ + V) (A a) ω)).rTensor R * D) *
        ((oft β (H₀ + V) (A a) ω).rTensor R * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R))
      (fun a ω => ‖oft β (H₀ + V) (A a) ω * specProj (H₀ + V) (5 * lam / 2 * n)‖)
      (fun a => ‖A a‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
        (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n))
      (fun a => 2 * (‖A a‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) *
        Real.sqrt (2 * (‖A a‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹)) *
          Real.exp (-(eta lam B) * n / 2))
      (fun a => (‖A a‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ^ (1 : ℝ) *
        ((5 * lam / 2 + ε) * n + 8 / β))
      (fun a => (‖A a‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ^ (1 / 2 : ℝ) *
        ((5 * lam / 2 + ε) * n + 8 / β))
      hT2i
      (fun a => (cor_5_4_api (H₀ + V) (A a) hH n β (5 * lam / 2) ε 1 hβ (by positivity) hε0
        hEmin γ hγg (Or.inr rfl)).1)
      (fun a => (cor_5_4_api (H₀ + V) (A a) hH n β (5 * lam / 2) ε (1 / 2) hβ (by positivity) hε0
        hEmin γ hγg (Or.inl rfl)).1)
      (fun a => by positivity) (fun a => by positivity)
      (fun a ω => d55_second_pointwise H₀ V (A a) hH₀ hV n hn B lam ε β hB hlam hBn hVn hε hband
        hβ (hAband a) (hAdband a) R D hD hDH₀ hDV (hDA a) (hDAd a) _ rfl ω ((hreg a).2.1 ω))
      (fun a => (cor_5_4_api (H₀ + V) (A a) hH n β (5 * lam / 2) ε 1 hβ (by positivity) hε0
        hEmin γ hγg (Or.inr rfl)).2)
      (fun a => (cor_5_4_api (H₀ + V) (A a) hH n β (5 * lam / 2) ε (1 / 2) hβ (by positivity) hε0
        hEmin γ hγg (Or.inl rfl)).2)
    have hF1 : 0 ≤ ∫ t : ℝ, |ckgFilter β t| := integral_nonneg fun t => abs_nonneg _
    have hM₀ : 0 ≤ (5 * lam / 2 + ε) * n + 8 / β := by positivity
    have hW : 0 ≤ (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) +
        2 * Real.sqrt 2 * Real.exp (-(eta lam B) * n / 2) := by positivity
    have hsum := d55a_T2_sum A hAsum (∫ t : ℝ, |ckgFilter β t|) (Real.sqrt (2 * Real.pi))⁻¹ β
      ((5 * lam / 2 + ε) * n + 8 / β) (6 + 4 * ε * n * β) (Real.exp (-(eta lam B) * n))
      (Real.exp (-(eta lam B) * n / 2)) (d55a_F1 β hβ) hF1 (by positivity) hM₀ hW
    rw [hamp, hsp2]
    exact d55a_half_combo _ _ _ _ (hT1.trans (mul_le_of_le_one_left hK₁ h1))
      (hT2.trans (le_of_eq_of_le (by ring) hsum))

/-! ## The qubit instance -/

/-- The lowest energy of `H₀ + V` is at least `-ε n`. -/
theorem d55a_emin {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (V : Qubits n →L[ℂ] Qubits n) (ε : ℝ) (hVn : ‖V‖ ≤ ε * n) (x : Qubits n) :
    -(ε * n) * ‖x‖ ^ 2 ≤ (⟪x, (checkHam C + V) x⟫_ℂ).re := by
  have h0 := ((app_b_check_bounds_proof (n := n) Δ).1 mX mZ C hinc x).1
  have h1 : (⟪x, checkHam C x⟫_ℂ).re = RCLike.re ⟪checkHam C x, x⟫_ℂ :=
    inner_re_symm (𝕜 := ℂ) _ _
  have h3 : ‖⟪x, V x⟫_ℂ‖ ≤ ‖V‖ * ‖x‖ ^ 2 :=
    calc ‖⟪x, V x⟫_ℂ‖ ≤ ‖x‖ * ‖V x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖V‖ * ‖x‖) := mul_le_mul_of_nonneg_left (V.le_opNorm x) (norm_nonneg _)
      _ = ‖V‖ * ‖x‖ ^ 2 := by ring
  have h4 : -‖⟪x, V x⟫_ℂ‖ ≤ (⟪x, V x⟫_ℂ).re := by
    have := Complex.abs_re_le_norm (⟪x, V x⟫_ℂ)
    linarith [neg_abs_le (⟪x, V x⟫_ℂ).re]
  have h5 : ‖V‖ * ‖x‖ ^ 2 ≤ ε * n * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hVn (sq_nonneg _)
  rw [add_apply, inner_add_right, Complex.add_re, h1]
  linarith

/-- The size condition forces `n ≥ 1`. -/
theorem d55a_n_pos (rs Δ : ℕ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀) (n : ℕ)
    (hn : 10 * ((rs : ℝ) * Δ / s + rs) / d₀ < n) : 1 ≤ n := by
  have h0 : 0 ≤ 10 * ((rs : ℝ) * Δ / s + rs) / d₀ := by positivity
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp (h0.trans_lt hn))

/-- A jump operator on at most `r_A ≤ r_*` qubits has bandwidth `max(1, r_* Δ)`, and so does its
adjoint. -/
theorem d55a_jump_band {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ rs : ℕ) (hinc : C.IncidenceLe Δ)
    (T : Qubits n →L[ℂ] Qubits n) (St : Finset (Fin n)) (hT : SupportedOn T St)
    (hcard : St.card ≤ rs) :
    HasBandwidth (checkHam C) T (max 1 ((rs : ℝ) * Δ)) ∧
      HasBandwidth (checkHam C) (star T) (max 1 ((rs : ℝ) * Δ)) := by
  refine lemma_2_3_bandwidth_proof C Δ hinc St T hT _ ?_
  refine le_trans ?_ (le_max_right _ _)
  have hr : (St.card : ℝ) ≤ rs := by exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

/-- **Proposition 5.5** (CKG dissipative part) on `n` qubits, with `C₁ = 200`. -/
theorem prop_5_5_proof : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ (Δ r rA : ℕ) (s d₀ β : ℝ), 0 < s → 0 < d₀ → 0 < β →
    ∀ (n mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      10 * (((max r rA : ℕ) : ℝ) * Δ / s + (max r rA : ℕ)) / d₀ < n →
      max 1 (((max r rA : ℕ) : ℝ) * Δ) ≤ s * d₀ / 80 * n →
    ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
      (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
    ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
    ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
      (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
    ∀ γ : ℝ → ℝ, (γ = gammaG β ∨ γ = gammaM β) →
    ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (Ao : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖Ao‖ ≤ 1 →
        ‖ampl (ckgDissipatorDual β γ (checkHam C + ∑ j, v j) A) R
            (ampl (C.decChanDual E) R Ao)‖ ≤ 2 ∧
        ‖ampl (ckgDissipatorDual β γ (checkHam C + ∑ j, v j) A) R
              (ampl (C.decChanDual E) R Ao) *
            (specProj (checkHam C + ∑ j, v j) (5 * (s * d₀ / 80) / 2 * n)).rTensor R‖ ≤
          C₁ * (1 + s * d₀ / 80 / 4) ^ 2 * (1 + β) ^ 2 * (n : ℝ) ^ 2 *
            Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n / 2) := by
  refine ⟨200, by norm_num, ?_⟩
  intro Δ r rA s d₀ β hs hd₀ hβ n mX mZ C Er hinc hsound hdist hn hBn κ _ v Sv hv hV ε hVn hε
    ι _ A hA hAsupp γ hγ R _ _ _ Ao hAo
  have hn1 : 1 ≤ n := d55a_n_pos (max r rA) Δ s d₀ hs hd₀ n hn
  have hlam : 0 < s * d₀ / 80 := by positivity
  have hB : 0 < max 1 (((max r rA : ℕ) : ℝ) * Δ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hv' : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ max r rA :=
    fun j => ⟨(hv j).1, (hv j).2.trans (le_max_left _ _)⟩
  obtain ⟨⟨σ, hσ⟩, hAsum⟩ := hA
  obtain ⟨hD, hDH, hloc⟩ :=
    css_decoded_props C Er Δ (max r rA) hinc s d₀ hs hd₀ hsound hdist hn R Ao hAo
  have hDV := css_decoded_comm_sum C Er Δ (max r rA) hinc s d₀ hs hd₀ hsound hdist hn R Ao hAo
    v Sv hv'
  have hAb : ∀ a, HasBandwidth (checkHam C) (A a) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) ∧
      HasBandwidth (checkHam C) (star (A a)) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) := fun a => by
    obtain ⟨Sa, hSa, hcard⟩ := hAsupp a
    exact d55a_jump_band C Δ (max r rA) hinc (A a) Sa hSa (hcard.trans (le_max_right _ _))
  have hDA : ∀ a, (ampl (C.decChanDual Er) R Ao * (A a).rTensor R -
      (A a).rTensor R * ampl (C.decChanDual Er) R Ao) *
        (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 := fun a => by
    obtain ⟨Sa, hSa, hcard⟩ := hAsupp a
    exact hloc (A a) Sa hSa (hcard.trans (le_max_right _ _))
  have hDAd : ∀ a, (ampl (C.decChanDual Er) R Ao * (star (A a)).rTensor R -
      (star (A a)).rTensor R * ampl (C.decChanDual Er) R Ao) *
        (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 := fun a => by
    rw [← hσ a]
    exact hDA (σ a)
  obtain ⟨h1, h2⟩ := d55a_main (checkHam C) (∑ j, v j) (qb_checkHam_selfAdjoint C) hV n hn1
    (max 1 (((max r rA : ℕ) : ℝ) * Δ)) (s * d₀ / 80) ε β hB hlam hBn hVn hε
    (tq_band C Δ (max r rA) hinc v Sv hv') hβ (d55a_emin C Δ hinc (∑ j, v j) ε hVn) A hAsum
    (fun a => (hAb a).1) (fun a => (hAb a).2) γ hγ R (ampl (C.decChanDual Er) R Ao) hD hDH hDV
    hDA hDAd
  refine ⟨h1, h2.trans ?_⟩
  have heta : 0 ≤ eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) := by
    unfold eta
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hee : Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n) ≤
      Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n / 2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) * n :=
      mul_nonneg heta (Nat.cast_nonneg _)
    linarith
  exact d55a_final (s * d₀ / 80) ε β _ _ n hn1 hlam (h3_eps_nonneg _ hn1 hVn) hε hβ
    (Real.exp_pos _).le hee

end PassiveMemory
