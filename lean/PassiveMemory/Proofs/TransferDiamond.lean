-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Hermitianize
public import PassiveMemory.Proofs.AmpliationMaps
public import PassiveMemory.Proofs.AmpliationChannels
public import PassiveMemory.Proofs.Windows
public import PassiveMemory.Proofs.Reference

/-!
# Transfer to diamond-norm storage

The decoded-observable estimate is lifted to the trace norm of decoded joint states, and from there,
by the Hermitianization step, to the diamond norm.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### Auxiliary facts -/

/-- The confinement exponent `κ₀` is positive. -/
theorem td_kappa0_pos {lam B : ℝ} (hlam : 0 < lam) (hB : 0 < B) : 0 < kappa0 lam B := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact lt_min (div_pos (mul_pos hlam hlog) (by linarith)) hlog

/-- A self-adjoint operator tensored with the identity is self-adjoint. -/
theorem td_rTensor_isSelfAdjoint {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] {P : E →L[ℂ] E} (hP : IsSelfAdjoint P) :
    IsSelfAdjoint (P.rTensor R) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hadj : ContinuousLinearMap.adjoint P = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hP.star_eq
  show star (P.rTensor R) = P.rTensor R
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor, hadj]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- An idempotent operator tensored with the identity is idempotent. -/
theorem td_rTensor_idem {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] {P : E →L[ℂ] E} (hPP : P * P = P) :
    P.rTensor R * P.rTensor R = P.rTensor R := by
  rw [← ContinuousLinearMap.rTensor_mul, hPP]

/-- The partial trace of `(X ⊗ 1) Y (Z ⊗ 1)` is `X (Tr_R Y) Z`. -/
theorem td_ptr_conj {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (X Z : E →L[ℂ] E) (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ptr (X.rTensor R * Y * Z.rTensor R) = X * ptr Y * Z := by
  simp only [ptr, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  set T := tmulRight E (stdOrthonormalBasis ℂ R a)
  have h1 : Z.rTensor R ∘L T = T ∘L Z := rTensor_comp_tmulRight Z _
  have h2 : ContinuousLinearMap.adjoint T ∘L X.rTensor R = X ∘L ContinuousLinearMap.adjoint T :=
    am_adjoint_tmulRight_comp_rTensor X _
  calc ContinuousLinearMap.adjoint T ∘L ((X.rTensor R ∘L Y) ∘L Z.rTensor R) ∘L T
      = (ContinuousLinearMap.adjoint T ∘L X.rTensor R) ∘L Y ∘L (Z.rTensor R ∘L T) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (X ∘L ContinuousLinearMap.adjoint T) ∘L Y ∘L (T ∘L Z) := by rw [h1, h2]
    _ = (X ∘L ContinuousLinearMap.adjoint T ∘L Y ∘L T) ∘L Z := by
        simp only [ContinuousLinearMap.comp_assoc]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- A generator equation `Φ_t X - X = ∫₀ᵗ L_s(Φ_s X) ds` forces `Φ_0 = id`. -/
theorem td_phi_zero (Φ L : ℝ → SuperOp E E)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X)) :
    Φ 0 = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  have h := hgen X 0 le_rfl
  rw [intervalIntegral.integral_same, sub_eq_zero] at h
  exact h

/-- Energy confinement of `(Φ ⊗ id)(ω₀)` for a channel `Φ` fixing the Gibbs state, when `ω₀` is a
density supported in the low-energy subspace of `H₀` tensored with the reference space. -/
theorem td_conf_ref (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hdim : Module.finrank ℂ E ≤ 2 ^ n)
    (hβ : 2 * Real.log 2 / lam ≤ β) (Φ : SuperOp E E) (hΦ : IsChannel Φ)
    (hΦgibbs : Φ (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (ω₀ : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hω₀ : IsDensity ω₀)
    (hsupp : (specProj H₀ (lam / 2 * n)).rTensor R * ω₀ * (specProj H₀ (lam / 2 * n)).rTensor R = ω₀) :
    (tr ((1 - (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R) * ampl Φ R ω₀)).re ≤
      3 * Real.exp (-(kappa0 lam B) * n) := by
  have hm : IsDensity (ptr ω₀) := ⟨ptr_isPositive hω₀.1, (tr_ptr ω₀).trans hω₀.2⟩
  have hms : specProj H₀ (lam / 2 * n) * ptr ω₀ * specProj H₀ (lam / 2 * n) = ptr ω₀ := by
    rw [← td_ptr_conj, hsupp]
  have hwin := (lemma_3_2_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband (lam / 2)
    (3 * lam / 2) (by linarith)).2
  have h41 := prop_4_1_of_window H₀ V hH₀ hV n hn B lam ε β hlam hdim hβ Φ
    (fun A hA => hΦ.1.map_isPositive hA) hΦ.2 hΦgibbs (ptr ω₀) hm hms hwin
  have h1 : (1 : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) - (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R =
      (1 - specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R := by
    rw [ContinuousLinearMap.rTensor_sub, ContinuousLinearMap.rTensor_one]
  rw [h1, tr_rTensor_mul_ampl]
  exact h41.2.1.trans h41.2.2

/-- The generator equation, paired with an operator `D` on `E ⊗ R` and moved to the dual side:
`Tr(D ρ_t) - Tr(D ρ_0) = ∫₀ᵗ Tr((L_s^† ⊗ id)(D) ρ_s) ds` for `ρ_s = (Φ_s ⊗ id)(ω₀)`. -/
theorem td_ftc (Φ L Ld : ℝ → SuperOp E E) (hdual : ∀ s, IsTraceDual (L s) (Ld s))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D ω₀ : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => tr (ampl (Ld s) R D * ampl (Φ s) R ω₀)) MeasureTheory.volume 0 t ∧
      tr (D * ampl (Φ t) R ω₀) - tr (D * ampl (Φ 0) R ω₀) =
        ∫ s in (0 : ℝ)..t, tr (ampl (Ld s) R D * ampl (Φ s) R ω₀) := by
  have h := tr_mul_ampl_sub_eq_integral LinearMap.id (Φ t) (fun s => L s ∘ₗ Φ s)
    (fun X => hint X t ht) (fun X => hgen X t ht) D ω₀
  have e : ∀ s, tr (D * ampl (L s ∘ₗ Φ s) R ω₀) = tr (ampl (Ld s) R D * ampl (Φ s) R ω₀) := by
    intro s
    rw [ampl_comp, tr_mul_ampl_of_isTraceDual (hdual s)]
  simp only [e] at h
  rw [td_phi_zero Φ L hgen]
  exact h

/-- If `P 𝓕(τ) P = 𝓕(τ)` for a self-adjoint `P` and every `τ`, then
`(P ⊗ 1) (𝓕 ⊗ id)(w) (P ⊗ 1) = (𝓕 ⊗ id)(w)` on every reference space. -/
theorem td_supp_ampl {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [CompleteSpace K] {P : E →L[ℂ] E} (hP : IsSelfAdjoint P)
    {𝓕 : SuperOp K E} (hsupp : ∀ τ : K →L[ℂ] K, P * 𝓕 τ * P = 𝓕 τ)
    {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (w : (K ⊗[ℂ] R) →L[ℂ] (K ⊗[ℂ] R)) :
    P.rTensor R * ampl 𝓕 R w * P.rTensor R = ampl 𝓕 R w := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hadj : ContinuousLinearMap.adjoint P = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hP.star_eq
  have hF : sandwich P P ∘ₗ 𝓕 = 𝓕 := by
    refine LinearMap.ext fun τ => ?_
    rw [LinearMap.comp_apply, am_sandwich_apply, hadj]
    exact hsupp τ
  have h := ampl_sandwich (R := R) P P (ampl 𝓕 R w)
  rw [← ampl_comp, hF, ContinuousLinearMap.adjoint_rTensor, hadj] at h
  exact h.symm

/-! ### The trace-norm and diamond-norm bounds -/

/-- The trace-norm bound on decoded joint states. -/
theorem lemma_4_2_states_proof {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β p : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hp : 0 < p) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (Φ L Ld : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (hdual : ∀ s, IsTraceDual (L s) (Ld s))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hM : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 → ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
        ‖ampl (Ld s) R (ampl Decd R A)‖ ≤ p ∧
        ‖ampl (Ld s) R (ampl Decd R A) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
          p * Real.exp (-(kappa0 lam B) * n / 2))
    (hsize : (1 + Real.sqrt 3) * p ≤ Real.exp (kappa0 lam B * n / 4))
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (ω₀ : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hω₀ : IsDensity ω₀)
    (hsupp : (specProj H₀ (lam / 2 * n)).rTensor R * ω₀ * (specProj H₀ (lam / 2 * n)).rTensor R = ω₀)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    traceNorm (ampl Dec R (ampl (Φ t) R ω₀ - ω₀)) ≤ Real.exp (-(kappa0 lam B / 8) * n) := by
  have hκ : 0 < kappa0 lam B := td_kappa0_pos hlam hB
  have hQ := td_rTensor_isSelfAdjoint (R := R) (specProj_selfAdjoint (H₀ + V) (5 * lam / 2 * n))
  have hQQ := td_rTensor_idem (R := R) (specProj_idem (H₀ + V) (5 * lam / 2 * n))
  have h0 : ampl (Φ 0) R ω₀ = ω₀ := by rw [td_phi_zero Φ L hgen, ampl_id]
  refine traceNorm_le_of_forall fun A hA => ?_
  rw [tr_mul_ampl_of_isTraceDual hDecd]
  have key : ‖tr (ampl Decd R A * (ampl (Φ t) R ω₀ - ampl (Φ 0) R ω₀))‖ ≤
      Real.exp (-(kappa0 lam B / 8) * n) :=
    lemma_4_2_observable_proof ((specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R)
      (ampl Decd R A) hQ hQQ (fun s => ampl (Φ s) R ω₀) (fun s => ampl (Ld s) R (ampl Decd R A)) n
      (kappa0 lam B) p hκ hp (fun s hs => (hΦ s hs).ampl_isDensity hω₀)
      (fun s hs => td_conf_ref H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ (Φ s)
        (hΦ s hs) (hΦgibbs s hs) ω₀ hω₀ hsupp)
      (hM R A hA)
      (fun s hs => (td_ftc Φ L Ld hdual hint hgen (ampl Decd R A) ω₀ s hs).1)
      (fun s hs => (td_ftc Φ L Ld hdual hint hgen (ampl Decd R A) ω₀ s hs).2)
      hsize t ht₀ ht
  rwa [h0] at key

/-- The diamond-norm bound for every preparation channel with low-energy outputs. -/
theorem lemma_4_2_diamond_proof {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β p : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hp : 0 < p) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (Φ L Ld : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (hdual : ∀ s, IsTraceDual (L s) (Ld s))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hM : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 → ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
        ‖ampl (Ld s) R (ampl Decd R A)‖ ≤ p ∧
        ‖ampl (Ld s) R (ampl Decd R A) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
          p * Real.exp (-(kappa0 lam B) * n / 2))
    (hsize : (1 + Real.sqrt 3) * p ≤ Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) := by
  have hP := specProj_selfAdjoint H₀ (lam / 2 * n)
  have hΨ : ∀ X : K →L[ℂ] K, (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (ContinuousLinearMap.adjoint X) =
      ContinuousLinearMap.adjoint ((Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) X) := by
    intro X
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, h𝓕.1.map_adjoint,
      (hΦ t ht₀).1.map_adjoint, hDec.1.map_adjoint, map_sub]
  refine diamondLe_of_forall_isDensity hΨ fun R _ _ _ w hw => ?_
  rw [ampl_sub_left, ampl_comp, ampl_comp, ampl_comp, ← ampl_sub]
  exact lemma_4_2_states_proof H₀ V hH₀ hV n hn B lam ε β p hB hlam hp hVn hε hband hdim hβ Φ L Ld
    hΦ hΦgibbs hdual hint hgen Dec Decd hDec hDecd hM hsize R (ampl 𝓕 R w)
    (h𝓕.ampl_isDensity hw) (td_supp_ampl hP hsupp w) t ht₀ ht

end PassiveMemory
