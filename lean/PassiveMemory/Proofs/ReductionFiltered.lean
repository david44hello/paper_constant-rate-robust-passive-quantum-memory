-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.TransferDiamond
public import PassiveMemory.Proofs.GibbsInvariance
public import PassiveMemory.Proofs.FilteredBounds
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.AmpliationMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diamond-norm storage under filtered generators and Gibbs samplers

The transfer lemma is applied to generators of the Heisenberg-filtered class and to generators of
the form `κ (i [B, ·] + Φ†)` with the two bounds of a quantum Gibbs sampler.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### Exponents and arithmetic -/

/-- The confinement exponent `κ₀ = min {η, log 2}` is nonnegative. -/
theorem rf_kappa0_nonneg {lam B : ℝ} (hlam : 0 < lam) (hB : 0 < B) : 0 ≤ kappa0 lam B := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hη : 0 < eta lam B := by
    unfold eta
    exact div_pos (mul_pos hlam hlog) (by linarith)
  exact (lt_min hη hlog).le

/-- For `0 ≤ κ ≤ η` and `0 ≤ x`, `e^{-η x} ≤ e^{-κ x / 2}`. -/
theorem rf_exp_le {η κ x : ℝ} (hκ : 0 ≤ κ) (hκη : κ ≤ η) (hx : 0 ≤ x) :
    Real.exp (-η * x) ≤ Real.exp (-κ * x / 2) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hκη hx, mul_nonneg hκ hx]

/-- For `κ ≤ η` and `0 ≤ x`, `e^{-η x / 2} ≤ e^{-κ x / 2}`. -/
theorem rf_exp_half_le {η κ x : ℝ} (hκη : κ ≤ η) (hx : 0 ≤ x) :
    Real.exp (-η * x / 2) ≤ Real.exp (-κ * x / 2) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hκη hx]

/-- The bounds `2 m` and `(16 + 8 ε n) m e^{-η n}` of the filtered class imply the bounds `p` and
`p e^{-κ₀ n / 2}` with `p = (16 + 2 λ n) m`. -/
theorem rf_filtered_arith {lam ε B mass a c : ℝ} {n : ℕ} (hlam : 0 < lam) (hB : 0 < B)
    (hε : ε ≤ lam / 4) (hmass : 0 < mass) (ha : a ≤ 2 * mass)
    (hc : c ≤ (16 + 8 * ε * n) * mass * Real.exp (-(eta lam B) * n)) :
    a ≤ (16 + 8 * (lam / 4) * n) * mass ∧
      c ≤ (16 + 8 * (lam / 4) * n) * mass * Real.exp (-(kappa0 lam B) * n / 2) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : 0 ≤ (16 + 8 * (lam / 4) * n) * mass := by positivity
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (mul_nonneg hlam.le hn0) hmass.le]
  · have hcoef : (16 + 8 * ε * n) * mass ≤ (16 + 8 * (lam / 4) * n) * mass := by
      refine mul_le_mul_of_nonneg_right ?_ hmass.le
      nlinarith [mul_le_mul_of_nonneg_right hε hn0]
    calc c ≤ (16 + 8 * ε * n) * mass * Real.exp (-(eta lam B) * n) := hc
      _ ≤ (16 + 8 * (lam / 4) * n) * mass * Real.exp (-(eta lam B) * n) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (rf_exp_le (rf_kappa0_nonneg hlam hB) (min_le_left _ _) hn0) hp

/-- From `x ≤ a₆ e₁`, `y ≤ a₅ e₂` and `e₁, e₂ ≤ e₃`: `κ (x + y) ≤ κ (2 + 2 b + a₅ + a₆) e₃`. -/
theorem rf_sampler_arith {κc b a₅ a₆ e₁ e₂ e₃ x y : ℝ} (hκc : 0 < κc) (hb : 0 ≤ b)
    (ha₅ : 0 ≤ a₅) (ha₆ : 0 ≤ a₆) (he₁ : e₁ ≤ e₃) (he₂ : e₂ ≤ e₃) (he₃ : 0 ≤ e₃)
    (hx : x ≤ a₆ * e₁) (hy : y ≤ a₅ * e₂) :
    κc * (x + y) ≤ κc * (2 + 2 * b + a₅ + a₆) * e₃ := by
  have hsum : x + y ≤ (2 + 2 * b + a₅ + a₆) * e₃ := by
    nlinarith [mul_le_mul_of_nonneg_left he₁ ha₆, mul_le_mul_of_nonneg_left he₂ ha₅,
      mul_nonneg hb he₃]
  calc κc * (x + y) ≤ κc * ((2 + 2 * b + a₅ + a₆) * e₃) := mul_le_mul_of_nonneg_left hsum hκc.le
    _ = κc * (2 + 2 * b + a₅ + a₆) * e₃ := by ring

/-! ### Norm estimates in a normed algebra -/

/-- `‖κ (i C + M)‖ ≤ κ (‖C‖ + ‖M‖)` for a real `κ ≥ 0`. -/
theorem rf_norm_smul_I_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {κc : ℝ}
    (hκc : 0 ≤ κc) (C M : X) : ‖(κc : ℂ) • (Complex.I • C + M)‖ ≤ κc * (‖C‖ + ‖M‖) := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hκc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hκc
  rw [norm_smul, Complex.norm_I, one_mul]

/-- A commutator with an element of norm at most `b` and a contraction has norm at most `2 b`. -/
theorem rf_comm_le {X : Type*} [NormedRing X] {T D : X} {b : ℝ} (hT : ‖T‖ ≤ b) (hD : ‖D‖ ≤ 1) :
    ‖T * D - D * T‖ ≤ 2 * b := by
  have h1 : ‖T * D‖ ≤ b :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg T, norm_nonneg D])
  have h2 : ‖D * T‖ ≤ b :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg T, norm_nonneg D])
  linarith [norm_sub_le (T * D) (D * T)]

/-- If `A = κ (i [T, D] + M)` with `‖T‖ ≤ b`, `‖D‖ ≤ 1`, `‖M‖ ≤ 2`, `‖M Q‖ ≤ a₅ e₂` and
`‖[D, T] Q‖ ≤ a₆ e₁`, then `‖A‖ ≤ κ (2 + 2 b + a₅ + a₆)` and `‖A Q‖ ≤ κ (2 + 2 b + a₅ + a₆) e₃`. -/
theorem rf_sampler_norms {X : Type*} [NormedRing X] [NormedAlgebra ℂ X] {A T D M Q : X}
    {κc b a₅ a₆ e₁ e₂ e₃ : ℝ} (hκc : 0 < κc) (hb : 0 ≤ b) (ha₅ : 0 ≤ a₅) (ha₆ : 0 ≤ a₆)
    (he₁ : e₁ ≤ e₃) (he₂ : e₂ ≤ e₃) (he₃ : 0 ≤ e₃)
    (hA : A = (κc : ℂ) • (Complex.I • (T * D - D * T) + M)) (hT : ‖T‖ ≤ b) (hD : ‖D‖ ≤ 1)
    (hM : ‖M‖ ≤ 2) (hMQ : ‖M * Q‖ ≤ a₅ * e₂) (hcomm : ‖(D * T - T * D) * Q‖ ≤ a₆ * e₁) :
    ‖A‖ ≤ κc * (2 + 2 * b + a₅ + a₆) ∧ ‖A * Q‖ ≤ κc * (2 + 2 * b + a₅ + a₆) * e₃ := by
  have hC := rf_comm_le hT hD
  have hCQ : ‖(T * D - D * T) * Q‖ ≤ a₆ * e₁ := by
    rw [← neg_sub (D * T), neg_mul, norm_neg]
    exact hcomm
  subst hA
  refine ⟨(rf_norm_smul_I_add hκc.le _ _).trans ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add hC hM) hκc.le]
  · rw [smul_mul_assoc, add_mul, smul_mul_assoc]
    exact (rf_norm_smul_I_add hκc.le _ _).trans
      (rf_sampler_arith hκc hb ha₅ ha₆ he₁ he₂ he₃ hCQ hMQ)

/-! ### The sampler generator -/

set_option backward.isDefEq.respectTransparency false in
/-- The ampliation of `X ↦ κ (i [B, X] + Φ(X))` is `D ↦ κ (i [B ⊗ 1, D] + (Φ ⊗ id)(D))`. -/
theorem rf_ampl_sampler (Ld Φd : SuperOp E E) (Bγ : E →L[ℂ] E) (κc : ℝ)
    (hLd : ∀ X : E →L[ℂ] E, Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X))
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Ld R D =
      (κc : ℂ) • (Complex.I • (Bγ.rTensor R * D - D * Bγ.rTensor R) + ampl Φd R D) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hsup : Ld = (κc : ℂ) • (Complex.I • (sandwich Bγ 1 -
      sandwich 1 (ContinuousLinearMap.adjoint Bγ)) + Φd) := by
    refine LinearMap.ext fun X => ?_
    rw [hLd, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      am_sandwich_apply, am_sandwich_apply, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_one]
    rfl
  rw [hsup, ampl_smul_left, ampl_add_left, ampl_smul_left, ampl_sub_left, ampl_sandwich,
    ampl_sandwich, ContinuousLinearMap.rTensor_one, ContinuousLinearMap.adjoint_one,
    ContinuousLinearMap.adjoint_rTensor, ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- A time-independent generator `L` with `L(σ) = 0` leaves `σ` invariant under the evolution it
generates. -/
theorem rf_gibbs_const (L : SuperOp E E) (Φ : ℝ → SuperOp E E) (σ : E →L[ℂ] E) (hstat : L σ = 0)
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (t : ℝ) (ht : 0 ≤ t) : Φ t σ = σ := by
  have hKb : ∀ X : E →L[ℂ] E, ‖L X‖ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖X‖ := fun X => by
    simpa using (LinearMap.toContinuousLinearMap L).le_opNorm X
  exact sec_4_2_gibbs_invariance_proof σ (fun _ => L) Φ ‖LinearMap.toContinuousLinearMap L‖
    (Filter.Eventually.of_forall fun _ _ => hKb) (Filter.Eventually.of_forall fun _ _ => hstat)
    hint hgen t ht

/-! ### The two storage theorems -/

/-- Diamond-norm storage for generators of the Heisenberg-filtered class. -/
theorem sec_7_reduction_filtered_proof {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hK₀ : 0 < K₀) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4)
    (hband : HasBandwidth H₀ V B) (hdim : Module.finrank ℂ E ≤ 2 ^ n)
    (hβ : 2 * Real.log 2 / lam ≤ β)
    (Φ L Ld : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (hdual : ∀ s, IsTraceDual (L s) (Ld s))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (𝒮 : Set (E →L[ℂ] E)) (h𝒮 : ∀ S ∈ 𝒮, ‖S‖ ≤ 1 ∧ HasBandwidth H₀ S B)
    (hclass : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      Ld s 1 = 0 ∧ InFilteredClass (H₀ + V) 𝒮 (Ld s) (K₀ * (n : ℝ) ^ α₀))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0 ∧
        ∀ S ∈ 𝒮, (ampl Decd R A * S.rTensor R - S.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hsize : (1 + Real.sqrt 3) * ((16 + 8 * (lam / 4) * n) * (K₀ * (n : ℝ) ^ α₀)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmass : 0 < K₀ * (n : ℝ) ^ α₀ := mul_pos hK₀ (Real.rpow_pos_of_pos hn0 α₀)
  have hp : 0 < (16 + 8 * (lam / 4) * n) * (K₀ * (n : ℝ) ^ α₀) := by positivity
  refine lemma_4_2_diamond_proof H₀ V hH₀ hV n hn B lam ε β _ hB hlam hp hVn hε hband hdim hβ
    Φ L Ld hΦ hΦgibbs hdual hint hgen Dec Decd hDec hDecd ?_ hsize K 𝓕 h𝓕 hsupp t ht₀ ht
  intro R _ _ _ A hA
  obtain ⟨hD, hDH₀, hDV, hDS⟩ := hP R A hA
  filter_upwards [hclass] with s hs hs0
  obtain ⟨h1, hcl⟩ := hs hs0
  have h := prop_5_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband 𝒮 (Ld s) _ h1 hcl R
    (ampl Decd R A) hD hDH₀ hDV fun S hS => ⟨(h𝒮 S hS).1, (h𝒮 S hS).2, hDS S hS⟩
  exact rf_filtered_arith hlam hB hε hmass h.1 h.2

set_option backward.isDefEq.respectTransparency false in
/-- Diamond-norm storage for a Gibbs sampler with the two sampler bounds. -/
theorem sec_7_reduction_sampler_proof {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (L Ld Φd : SuperOp E E) (Bγ : E →L[ℂ] E) (κc b a₅ a₆ : ℝ) (hκc : 0 < κc) (hb : 0 ≤ b)
    (ha₅ : 0 ≤ a₅) (ha₆ : 0 ≤ a₆)
    (hdual : IsTraceDual L Ld)
    (hLd : ∀ X : E →L[ℂ] E, Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X))
    (hstat : L (gibbsState β (H₀ + V)) = 0)
    (Φ : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hBγ : ‖Bγ‖ ≤ b)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧
        ‖ampl Φd R (ampl Decd R A)‖ ≤ 2 ∧
        ‖ampl Φd R (ampl Decd R A) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
          a₅ * Real.exp (-(eta lam B) * n / 2) ∧
        ‖(ampl Decd R A * Bγ.rTensor R - Bγ.rTensor R * ampl Decd R A) *
            (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤ a₆ * Real.exp (-(eta lam B) * n))
    (hsize : (1 + Real.sqrt 3) * (κc * (2 + 2 * b + a₅ + a₆)) ≤ Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hκ : 0 ≤ kappa0 lam B := rf_kappa0_nonneg hlam hB
  have hκη : kappa0 lam B ≤ eta lam B := min_le_left _ _
  have hp : 0 < κc * (2 + 2 * b + a₅ + a₆) := mul_pos hκc (by linarith)
  refine lemma_4_2_diamond_proof H₀ V hH₀ hV n hn B lam ε β _ hB hlam hp hVn hε hband hdim hβ
    Φ (fun _ => L) (fun _ => Ld) hΦ (rf_gibbs_const L Φ _ hstat hint hgen) (fun _ => hdual)
    hint hgen Dec Decd hDec hDecd ?_ hsize K 𝓕 h𝓕 hsupp t ht₀ ht
  intro R _ _ _ A hA
  obtain ⟨hD, hΦD, hΦDQ, hcomm⟩ := hP R A hA
  refine Filter.Eventually.of_forall fun _ _ => ?_
  exact rf_sampler_norms hκc hb ha₅ ha₆ (rf_exp_le hκ hκη hn0) (rf_exp_half_le hκη hn0)
    (Real.exp_pos _).le (rf_ampl_sampler Ld Φd Bγ κc hLd R _)
    ((ContinuousLinearMap.norm_rTensor_le R Bγ).trans hBγ) hD hΦD hΦDQ hcomm

end PassiveMemory
