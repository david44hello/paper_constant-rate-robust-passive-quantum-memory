-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.Filtered
public import PassiveMemory.Defs.Channels
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.Reference
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for the ampliated filtered generator

For an adjoint generator of the Heisenberg-filtered class that annihilates the identity, the
ampliation `M = (L† ⊗ id_R)(D)` is computed block by block: it equals
`i [K ⊗ I, D] + Σ_k ∫ (W_k ⊗ I)† D (V_k ⊗ I) dμ_k`. Subtracting `(Σ_k ∫ W_k† V_k dμ_k) ⊗ I = 0`
turns the dissipative part into `Σ_k ∫ (W_k ⊗ I)† [D, V_k ⊗ I] dμ_k`, so `M` is an integral of
commutators of `D` with evolved products. The norm bound follows from `‖[D, X]‖ ≤ 2`, the window
bound from the commutator bound for evolved products on `E ⊗ R`.

The integral manipulations are stated for an abstract finite-dimensional Hilbert space `G` and a
star algebra homomorphism `φ` from the operators on `E` to those on `G`; they are applied with
`G = E ⊗ R` and `φ(A) = A ⊗ I`.
-/

public section
namespace PassiveMemory

open scoped TensorProduct InnerProductSpace
open ContinuousLinearMap MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Integrals

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable function bounded by a constant is integrable when `1 + θ` is. -/
theorem h3_integrable_of_le {X : Type*} [NormedAddCommGroup X] {μ : Measure Ω} {θ : Ω → ℝ}
    (hθ : ∀ τ, 0 ≤ θ τ) (h1 : Integrable (fun τ => 1 + θ τ) μ) {f : Ω → X}
    (hf : AEStronglyMeasurable f μ) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ τ, ‖f τ‖ ≤ c) :
    Integrable f μ :=
  (h1.const_mul c).mono' hf (ae_of_all _ fun τ =>
    (hb τ).trans (le_mul_of_one_le_right hc (by linarith [hθ τ])))

theorem h3_norm_sum_integral_le {κ : Type*} [Fintype κ] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {μ : κ → Measure Ω} {θ : Ω → ℝ} (f : κ → Ω → X) (c : ℝ)
    (h1 : ∀ k, Integrable (fun τ => 1 + θ τ) (μ k)) (hb : ∀ k τ, ‖f k τ‖ ≤ c * (1 + θ τ)) :
    ‖∑ k, ∫ τ, f k τ ∂μ k‖ ≤ c * ∑ k, ∫ τ, (1 + θ τ) ∂μ k := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((h1 k).const_mul c) (ae_of_all _ (hb k))

/-- A linear map out of a finite-dimensional space commutes with sums of integrals. -/
theorem h3_lin_sum_integral {κ : Type*} [Fintype κ] {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] (L : X →ₗ[ℂ] Y) (μ : κ → Measure Ω) (f : κ → Ω → X)
    (hf : ∀ k, Integrable (f k) (μ k)) :
    L (∑ k, ∫ τ, f k τ ∂μ k) = ∑ k, ∫ τ, L (f k τ) ∂μ k := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (LinearMap.toContinuousLinearMap L).integral_comp_comm (hf k)
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  exact h.symm

theorem h3_lin_integrable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {μ : Measure Ω}
    (L : X →ₗ[ℂ] Y) {f : Ω → X} (hf : Integrable f μ) : Integrable (fun τ => L (f τ)) μ := by
  have h := (LinearMap.toContinuousLinearMap L).integrable_comp hf
  simpa only [LinearMap.coe_toContinuousLinearMap'] using h

theorem h3_sum_integral_sub {κ : Type*} [Fintype κ] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {μ : κ → Measure Ω} (f g : κ → Ω → X)
    (hf : ∀ k, Integrable (f k) (μ k)) (hg : ∀ k, Integrable (g k) (μ k)) :
    ∑ k, ∫ τ, f k τ ∂μ k - ∑ k, ∫ τ, g k τ ∂μ k = ∑ k, ∫ τ, (f k τ - g k τ) ∂μ k := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => (integral_sub (hf k) (hg k)).symm

theorem h3_mul_le_one {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy0 hx).trans hy

end Integrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

section Generic

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
/-- Composition on both sides commutes with the Bochner integral. -/
theorem h3_comp_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : E →L[ℂ] G) (B : G →L[ℂ] E) {g : Ω → E →L[ℂ] E} (hg : Integrable g μ) :
    Integrable (fun τ => A ∘L (g τ ∘L B)) μ ∧
      A ∘L ((∫ τ, g τ ∂μ) ∘L B) = ∫ τ, A ∘L (g τ ∘L B) ∂μ := by
  let L := (compL ℂ G E G A).comp ((compL ℂ G E E).flip B)
  have hL : ∀ Y, L Y = A ∘L (Y ∘L B) := fun Y => rfl
  refine ⟨?_, ?_⟩
  · simpa only [hL] using L.integrable_comp hg
  · simpa only [hL] using (L.integral_comp_comm hg).symm

omit [FiniteDimensional ℂ G] in
theorem h3_norm_mul_le_one {a b : G →L[ℂ] G} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  (norm_mul_le a b).trans (h3_mul_le_one ha (norm_nonneg _) hb)

omit [FiniteDimensional ℂ G] in
theorem h3_comm_one {D X : G →L[ℂ] G} (hD : ‖D‖ ≤ 1) (hX : ‖X‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(D * X - X * D) * 1‖ ≤ 2 * (1 + t) := by
  rw [mul_one]
  exact (ev_comm_norm hD X).trans (by linarith)

omit [FiniteDimensional ℂ G] in
/-- The Hamiltonian part as an integral of commutators. -/
theorem h3_ham_decomp {Ω : Type*} [MeasurableSpace Ω] {κ' : Type*} [Fintype κ']
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (ν : κ' → Measure Ω) (U : κ' → Ω → E →L[ℂ] E)
    (hU : ∀ l, Integrable (U l) (ν l)) (D P : G →L[ℂ] G) :
    (φ (∑ l, ∫ τ, U l τ ∂ν l) * D - D * φ (∑ l, ∫ τ, U l τ ∂ν l)) * P =
      ∑ l, ∫ τ, (φ (U l τ) * D - D * φ (U l τ)) * P ∂ν l := by
  let L1 : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G) :=
    { toFun := fun Y => (φ Y * D - D * φ Y) * P
      map_add' := fun Y Y' => by rw [map_add]; noncomm_ring
      map_smul' := fun c Y => by
        rw [map_smul, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub,
          smul_mul_assoc] }
  exact h3_lin_sum_integral L1 ν U hU

/-- The dissipative part as an integral of commutators, using `Σ_k ∫ W_k† V_k dμ_k = 0`. -/
theorem h3_diss_decomp {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ]
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (μ : κ → Measure Ω) (W Vo : κ → Ω → E →L[ℂ] E)
    (hG : ∑ k, ∫ τ, star (W k τ) * Vo k τ ∂μ k = 0)
    (hWV : ∀ k, Integrable (fun τ => star (W k τ) * Vo k τ) (μ k)) (D P : G →L[ℂ] G)
    (hint : ∀ k, Integrable (fun τ => φ (star (W k τ)) * D * φ (Vo k τ)) (μ k)) :
    (∑ k, ∫ τ, φ (star (W k τ)) * D * φ (Vo k τ) ∂μ k) * P =
      ∑ k, ∫ τ, φ (star (W k τ)) * ((D * φ (Vo k τ) - φ (Vo k τ) * D) * P) ∂μ k := by
  let L3 : (E →L[ℂ] E) →ₗ[ℂ] (G →L[ℂ] G) :=
    { toFun := fun Y => φ Y * (D * P)
      map_add' := fun Y Y' => by rw [map_add, add_mul]
      map_smul' := fun c Y => by rw [map_smul, smul_mul_assoc, RingHom.id_apply] }
  have e2 : (∑ k, ∫ τ, φ (star (W k τ)) * D * φ (Vo k τ) ∂μ k) * P =
      ∑ k, ∫ τ, φ (star (W k τ)) * D * φ (Vo k τ) * P ∂μ k := by
    simpa only [LinearMap.mulRight_apply] using
      h3_lin_sum_integral (LinearMap.mulRight ℂ P) μ
        (fun k τ => φ (star (W k τ)) * D * φ (Vo k τ)) hint
  have e3 := h3_lin_sum_integral L3 μ (fun k τ => star (W k τ) * Vo k τ) hWV
  rw [hG, map_zero] at e3
  have hint2 : ∀ k, Integrable (fun τ => φ (star (W k τ)) * D * φ (Vo k τ) * P) (μ k) :=
    fun k => by
      simpa only [LinearMap.mulRight_apply] using
        h3_lin_integrable (LinearMap.mulRight ℂ P) (hint k)
  have hint3 : ∀ k, Integrable (fun τ => L3 (star (W k τ) * Vo k τ)) (μ k) :=
    fun k => h3_lin_integrable L3 (hWV k)
  rw [e2, ← sub_zero (∑ k, ∫ τ, φ (star (W k τ)) * D * φ (Vo k τ) * P ∂μ k), e3,
    h3_sum_integral_sub _ _ hint2 hint3]
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae (ae_of_all _ fun τ => ?_)
  show _ - φ (star (W k τ) * Vo k τ) * (D * P) = _
  rw [map_mul]
  noncomm_ring

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
/-- The norm of the decomposed ampliation, from pointwise commutator bounds. -/
theorem h3_bound {Ω : Type*} [MeasurableSpace Ω] {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφn : ∀ A, ‖φ A‖ ≤ ‖A‖)
    (μ : κ → Measure Ω) (ν : κ' → Measure Ω) (θ : Ω → ℝ) (W Vo : κ → Ω → E →L[ℂ] E)
    (U : κ' → Ω → E →L[ℂ] E) (hW1 : ∀ k τ, ‖W k τ‖ ≤ 1)
    (hμ1 : ∀ k, Integrable (fun τ => 1 + θ τ) (μ k))
    (hν1 : ∀ l, Integrable (fun τ => 1 + θ τ) (ν l)) (D P : G →L[ℂ] G) (c : ℝ)
    (hVoP : ∀ k τ, ‖(D * φ (Vo k τ) - φ (Vo k τ) * D) * P‖ ≤ c * (1 + θ τ))
    (hUP : ∀ l τ, ‖(D * φ (U l τ) - φ (U l τ) * D) * P‖ ≤ c * (1 + θ τ)) :
    ‖Complex.I • (∑ l, ∫ τ, (φ (U l τ) * D - D * φ (U l τ)) * P ∂ν l) +
      ∑ k, ∫ τ, φ (star (W k τ)) * ((D * φ (Vo k τ) - φ (Vo k τ) * D) * P) ∂μ k‖ ≤
      c * ((∑ l, ∫ τ, (1 + θ τ) ∂ν l) + ∑ k, ∫ τ, (1 + θ τ) ∂μ k) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, mul_add]
  refine add_le_add (h3_norm_sum_integral_le _ c hν1 fun l τ => ?_)
    (h3_norm_sum_integral_le _ c hμ1 fun k τ => ?_)
  · rw [← neg_sub, neg_mul, norm_neg]
    exact hUP l τ
  · have h1 : ‖φ (star (W k τ))‖ ≤ 1 := (hφn _).trans ((norm_star _).le.trans (hW1 k τ))
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (hVoP k τ))

/-- The generic form of both bounds: decompose `M P` and bound it. -/
theorem h3_main {Ω : Type*} [MeasurableSpace Ω] {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφ : Continuous φ) (hφn : ∀ A, ‖φ A‖ ≤ ‖A‖)
    (μ : κ → Measure Ω) (ν : κ' → Measure Ω) (θ : Ω → ℝ) (W Vo : κ → Ω → E →L[ℂ] E)
    (U : κ' → Ω → E →L[ℂ] E) (hθ : ∀ τ, 0 ≤ θ τ) (hW1 : ∀ k τ, ‖W k τ‖ ≤ 1)
    (hVo1 : ∀ k τ, ‖Vo k τ‖ ≤ 1)
    (hWm : ∀ k, AEStronglyMeasurable (W k) (μ k))
    (hVom : ∀ k, AEStronglyMeasurable (Vo k) (μ k))
    (hμ1 : ∀ k, Integrable (fun τ => 1 + θ τ) (μ k))
    (hν1 : ∀ l, Integrable (fun τ => 1 + θ τ) (ν l)) (hU : ∀ l, Integrable (U l) (ν l))
    (hG : ∑ k, ∫ τ, star (W k τ) * Vo k τ ∂μ k = 0)
    (hWV : ∀ k, Integrable (fun τ => star (W k τ) * Vo k τ) (μ k))
    (D M : G →L[ℂ] G) (hD : ‖D‖ ≤ 1)
    (hM : M = Complex.I • (φ (∑ l, ∫ τ, U l τ ∂ν l) * D - D * φ (∑ l, ∫ τ, U l τ ∂ν l)) +
      ∑ k, ∫ τ, φ (star (W k τ)) * D * φ (Vo k τ) ∂μ k)
    (P : G →L[ℂ] G) (c : ℝ)
    (hVoP : ∀ k τ, ‖(D * φ (Vo k τ) - φ (Vo k τ) * D) * P‖ ≤ c * (1 + θ τ))
    (hUP : ∀ l τ, ‖(D * φ (U l τ) - φ (U l τ) * D) * P‖ ≤ c * (1 + θ τ)) :
    ‖M * P‖ ≤ c * ((∑ l, ∫ τ, (1 + θ τ) ∂ν l) + ∑ k, ∫ τ, (1 + θ τ) ∂μ k) := by
  have hint : ∀ k, Integrable (fun τ => φ (star (W k τ)) * D * φ (Vo k τ)) (μ k) := fun k =>
    h3_integrable_of_le hθ (hμ1 k)
      (((hφ.comp_aestronglyMeasurable (hWm k).star).mul_const D).mul
        (hφ.comp_aestronglyMeasurable (hVom k)))
      zero_le_one fun τ => h3_norm_mul_le_one (h3_norm_mul_le_one
        ((hφn _).trans ((norm_star _).le.trans (hW1 k τ))) hD) ((hφn _).trans (hVo1 k τ))
  rw [hM, add_mul, smul_mul_assoc, h3_ham_decomp φ ν U hU D P,
    h3_diss_decomp φ μ W Vo hG hWV D P hint]
  exact h3_bound φ hφn μ ν θ W Vo U hW1 hμ1 hν1 D P c hVoP hUP

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
theorem h3_smul_sum2 {ι ι' : Type*} [Fintype ι] [Fintype ι'] (c : ℂ) (F : ι → ι' → G →L[ℂ] G) :
    c • ∑ i, ∑ j, F i j = ∑ i, ∑ j, c • F i j := by
  simp only [Finset.smul_sum]

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
theorem h3_comm_smul (c : ℂ) (D Y Q : G →L[ℂ] G) :
    (D * (c • Y) - (c • Y) * D) * Q = c • ((D * Y - Y * D) * Q) := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc]


omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
/-- A continuous star algebra homomorphism commutes with Heisenberg evolution. -/
theorem h3_heis_map (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφ : Continuous φ)
    (H S : E →L[ℂ] E) (t : ℝ) : φ (heis H S t) = heis (φ H) (φ S) t := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (G →L[ℂ] G) := .restrictScalars ℚ ℂ _
  unfold heis
  rw [map_mul, map_mul, NormedSpace.map_exp φ hφ, NormedSpace.map_exp φ hφ, map_smul, map_smul]

omit [FiniteDimensional ℂ G] in
theorem h3_band_map (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) {A S : E →L[ℂ] E} {B : ℝ}
    (h : HasBandwidth A S B) (hA : IsSelfAdjoint A) : HasBandwidth (φ A) (φ S) B := by
  intro t
  rw [← specProj_map φ hA, ← specProj_map φ hA]
  have heq := congrArg φ (h t)
  rw [map_mul, map_mul, map_sub, map_one, map_zero] at heq
  exact heq

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem h3_eps_nonneg (V : E →L[ℂ] E) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hVn : ‖V‖ ≤ ε * n) :
    0 ≤ ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [norm_nonneg V]

omit [FiniteDimensional ℂ E] in
theorem h3_norm_evolved {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) {𝒮 : Set (E →L[ℂ] E)} {θ : ℝ}
    (h𝒮 : ∀ S ∈ 𝒮, ‖S‖ ≤ 1) {X : E →L[ℂ] E} (hX : IsEvolvedProduct H 𝒮 θ X) : ‖X‖ ≤ 1 := by
  obtain ⟨c, S₁, S₂, u₁, u₂, hc, hS₁, hS₂, -, -, rfl⟩ := hX
  rw [norm_smul]
  refine h3_mul_le_one hc (norm_nonneg _) ((norm_mul_le _ _).trans
    (h3_mul_le_one ?_ (norm_nonneg _) ?_))
  · rw [norm_heis_eq hH]; exact h𝒮 S₁ hS₁
  · rw [norm_heis_eq hH]; exact h𝒮 S₂ hS₂

theorem h3_window_arith {ε θ u₁ u₂ : ℝ} {n : ℕ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hu₁ : |u₁| ≤ θ)
    (hu₂ : |u₂| ≤ θ) (e : ℝ) (he : 0 ≤ e) :
    (16 + 4 * ε * n * (|u₁| + |u₂|)) * e ≤ (16 + 8 * ε * n) * e * (1 + θ) := by
  have ha : 0 ≤ ε * n := mul_nonneg hε (Nat.cast_nonneg n)
  have h1 : ε * n * (|u₁| + |u₂|) ≤ ε * n * (2 * θ) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have h2 : 16 + 4 * ε * n * (|u₁| + |u₂|) ≤ (16 + 8 * ε * n) * (1 + θ) := by nlinarith
  calc (16 + 4 * ε * n * (|u₁| + |u₂|)) * e ≤ (16 + 8 * ε * n) * (1 + θ) * e :=
        mul_le_mul_of_nonneg_right h2 he
    _ = (16 + 8 * ε * n) * e * (1 + θ) := by ring

/-- The window bound for one evolved product, transported by `φ`. -/
theorem h3_window (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφ : Continuous φ)
    (hφn : ∀ A, ‖φ A‖ ≤ ‖A‖) (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (𝒮 : Set (E →L[ℂ] E)) (D : G →L[ℂ] G) (hD : ‖D‖ ≤ 1) (hDH₀ : D * φ H₀ = φ H₀ * D)
    (hDV : (D * φ V - φ V * D) * φ (specProj H₀ (16 * lam * n)) = 0)
    (h𝒮 : ∀ S ∈ 𝒮, ‖S‖ ≤ 1 ∧ HasBandwidth H₀ S B ∧
      (D * φ S - φ S * D) * φ (specProj H₀ (16 * lam * n)) = 0)
    (θ : ℝ) (hθ : 0 ≤ θ) (X : E →L[ℂ] E) (hX : IsEvolvedProduct (H₀ + V) 𝒮 θ X) :
    ‖(D * φ X - φ X * D) * φ (specProj (H₀ + V) (5 * lam / 2 * n))‖ ≤
      (16 + 8 * ε * n) * Real.exp (-(eta lam B) * n) * (1 + θ) := by
  obtain ⟨c, S₁, S₂, u₁, u₂, hc, hS₁, hS₂, hu₁, hu₂, rfl⟩ := hX
  obtain ⟨hS₁n, hS₁b, hS₁D⟩ := h𝒮 S₁ hS₁
  obtain ⟨hS₂n, hS₂b, hS₂D⟩ := h𝒮 S₂ hS₂
  rw [specProj_map φ hH₀] at hDV hS₁D hS₂D
  have key := lemma_5_1_c_proof (φ H₀) (φ V) (φ S₁) (φ S₂) D (hH₀.map φ) (hV.map φ) n hn B lam
    ε hB hlam hBn ((hφn V).trans hVn) hε (h3_band_map φ hband hH₀) (h3_band_map φ hS₁b hH₀)
    ((hφn S₁).trans hS₁n) (h3_band_map φ hS₂b hH₀) ((hφn S₂).trans hS₂n) hD hDH₀ hDV hS₁D hS₂D
    u₁ u₂ (5 / 2) (by norm_num) (by norm_num)
  have hQ : φ (specProj (H₀ + V) (5 * lam / 2 * n)) =
      specProj (φ H₀ + φ V) (5 / 2 * lam * n) := by
    rw [specProj_map φ (hH₀.add hV), map_add]
    congr 1
    ring
  have hXr : φ (c • (heis (H₀ + V) S₁ u₁ * heis (H₀ + V) S₂ u₂)) =
      c • (heis (φ H₀ + φ V) (φ S₁) u₁ * heis (φ H₀ + φ V) (φ S₂) u₂) := by
    rw [map_smul, map_mul, h3_heis_map φ hφ, h3_heis_map φ hφ, map_add]
  rw [hQ, hXr, h3_comm_smul, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans (key.trans ?_)
  exact h3_window_arith (h3_eps_nonneg V hn hVn) hθ hu₁ hu₂ _ (Real.exp_pos _).le

end Generic

section Blocks

variable (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]

/-- The block expansion of the ampliation, for an arbitrary map on operators. -/
@[expose] noncomputable def h3_amplF (f : (E →L[ℂ] E) → (E →L[ℂ] E))
    (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R) :=
  ∑ a, ∑ b, tmulRight E (stdOrthonormalBasis ℂ R a) ∘L
    f (ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R a)) ∘L Z ∘L
      tmulRight E (stdOrthonormalBasis ℂ R b)) ∘L
    ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R b))

theorem h3_ampl_eq (Φ : SuperOp E E) (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Φ R Z = h3_amplF R Φ Z := rfl

variable {R}

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] in
theorem h3_tmulRight_apply (r : R) (x : E) : tmulRight E r x = x ⊗ₜ[ℂ] r := rfl

/-- The adjoint of `e ↦ e ⊗ r` on a pure tensor. -/
theorem h3_adj_tmul (r s : R) (x : E) :
    ContinuousLinearMap.adjoint (tmulRight E r) (x ⊗ₜ[ℂ] s) = ⟪r, s⟫_ℂ • x := by
  apply ext_inner_right ℂ
  intro v
  rw [adjoint_inner_left, h3_tmulRight_apply, TensorProduct.inner_tmul, inner_smul_left,
    inner_conj_symm]
  ring

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] in
theorem h3_tmul_comp (r : R) (a : E →L[ℂ] E) :
    tmulRight E r ∘L a = a.rTensor R ∘L tmulRight E r := by
  ext x
  rfl

theorem h3_comp_adj (r : R) (b : E →L[ℂ] E) :
    b ∘L ContinuousLinearMap.adjoint (tmulRight E r) =
      ContinuousLinearMap.adjoint (tmulRight E r) ∘L b.rTensor R := by
  refine ContinuousLinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul x s =>
    rw [comp_apply, comp_apply, h3_adj_tmul, rTensor_tmul, h3_adj_tmul, map_smul]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

variable (R) in
/-- The blocks `e ↦ e ⊗ e_a` resolve the identity of `E ⊗ R`. -/
theorem h3_sum_tmul_adj :
    ∑ a, tmulRight E (stdOrthonormalBasis ℂ R a) ∘L
      ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R a)) =
      (1 : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) := by
  refine ContinuousLinearMap.ext fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul x s =>
    simp only [_root_.sum_apply, one_apply_eq_self, comp_apply, h3_adj_tmul,
      map_smul, h3_tmulRight_apply]
    conv_rhs => rw [← (stdOrthonormalBasis ℂ R).sum_repr' s, TensorProduct.tmul_sum]
    simp only [TensorProduct.tmul_smul]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

variable (R)

theorem h3_amplF_sandwich (a b : E →L[ℂ] E) (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => a * X * b) Z = a.rTensor R * Z * b.rTensor R := by
  have key : ∀ i j,
      tmulRight E (stdOrthonormalBasis ℂ R i) ∘L
        (a * (ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R i)) ∘L Z ∘L
          tmulRight E (stdOrthonormalBasis ℂ R j)) * b) ∘L
        ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R j)) =
      a.rTensor R ∘L ((tmulRight E (stdOrthonormalBasis ℂ R i) ∘L
        ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R i))) ∘L
        (Z ∘L ((tmulRight E (stdOrthonormalBasis ℂ R j) ∘L
        ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R j))) ∘L
        b.rTensor R))) := by
    intro i j
    simp only [mul_def, comp_assoc, h3_comp_adj]
    rw [← comp_assoc (tmulRight E _) a, h3_tmul_comp, comp_assoc]
  calc h3_amplF R (fun X => a * X * b) Z
      = a.rTensor R ∘L ((∑ i, tmulRight E (stdOrthonormalBasis ℂ R i) ∘L
          ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R i))) ∘L
          (Z ∘L ((∑ j, tmulRight E (stdOrthonormalBasis ℂ R j) ∘L
          ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R j))) ∘L
          b.rTensor R))) := by
        simp only [h3_amplF, key, comp_finsetSum, finsetSum_comp]
        exact Finset.sum_comm
    _ = a.rTensor R * Z * b.rTensor R := by
        rw [h3_sum_tmul_adj R]
        rfl

theorem h3_amplF_left (a : E →L[ℂ] E) (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => a * X) Z = a.rTensor R * Z := by
  simpa using h3_amplF_sandwich R a 1 Z

theorem h3_amplF_right (b : E →L[ℂ] E) (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => X * b) Z = Z * b.rTensor R := by
  simpa using h3_amplF_sandwich R 1 b Z

theorem h3_amplF_add (f g : (E →L[ℂ] E) → (E →L[ℂ] E)) (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => f X + g X) Z = h3_amplF R f Z + h3_amplF R g Z := by
  simp only [h3_amplF, add_comp, comp_add, Finset.sum_add_distrib]

theorem h3_amplF_sub (f g : (E →L[ℂ] E) → (E →L[ℂ] E)) (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => f X - g X) Z = h3_amplF R f Z - h3_amplF R g Z := by
  simp only [h3_amplF, sub_comp, comp_sub, Finset.sum_sub_distrib]

theorem h3_amplF_smul (c : ℂ) (f : (E →L[ℂ] E) → (E →L[ℂ] E))
    (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => c • f X) Z = c • h3_amplF R f Z := by
  simp only [h3_amplF, smul_comp, comp_smul]
  exact (h3_smul_sum2 (G := E ⊗[ℂ] R) c _).symm

theorem h3_amplF_sum {κ : Type*} [Fintype κ] (f : κ → (E →L[ℂ] E) → (E →L[ℂ] E))
    (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => ∑ k, f k X) Z = ∑ k, h3_amplF R (f k) Z := by
  simp only [h3_amplF, finsetSum_comp, comp_finsetSum]
  calc _ = ∑ a, ∑ k, ∑ b, tmulRight E (stdOrthonormalBasis ℂ R a) ∘L
        f k (ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R a)) ∘L Z ∘L
          tmulRight E (stdOrthonormalBasis ℂ R b)) ∘L
        ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R b)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem h3_amplF_congr {f g : (E →L[ℂ] E) → (E →L[ℂ] E)} (h : ∀ X, f X = g X)
    (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) : h3_amplF R f Z = h3_amplF R g Z := by
  rw [show f = g from funext h]

theorem h3_amplF_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → (E →L[ℂ] E) → (E →L[ℂ] E)) (hf : ∀ X, Integrable (fun τ => f τ X) μ)
    (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    h3_amplF R (fun X => ∫ τ, f τ X ∂μ) Z = ∫ τ, h3_amplF R (f τ) Z ∂μ := by
  have hc := fun a b X => h3_comp_integral (G := E ⊗[ℂ] R) (μ := μ)
    (tmulRight E (stdOrthonormalBasis ℂ R a))
    (ContinuousLinearMap.adjoint (tmulRight E (stdOrthonormalBasis ℂ R b))) (hf X)
  unfold h3_amplF
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun b _ => (hc a b _).2
    · exact fun b _ => (hc a b _).1
  · exact fun a _ => integrable_finsetSum _ fun b _ => (hc a b _).1

/-- The ampliation of a generator in the filtered representation. -/
theorem h3_ampl_filtered {Ω : Type*} [MeasurableSpace Ω] {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] (μ : κ → Measure Ω) (ν : κ' → Measure Ω) (W Vo : κ → Ω → E →L[ℂ] E)
    (U : κ' → Ω → E →L[ℂ] E) (Ld : SuperOp E E)
    (hrep : ∀ X : E →L[ℂ] E, Ld X =
      Complex.I • ((∑ l, ∫ τ, U l τ ∂(ν l)) * X - X * (∑ l, ∫ τ, U l τ ∂(ν l))) +
        ∑ k, ∫ τ, star (W k τ) * X * Vo k τ ∂(μ k))
    (hint : ∀ k (X : E →L[ℂ] E), Integrable (fun τ => star (W k τ) * X * Vo k τ) (μ k))
    (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Ld R Z = Complex.I • ((∑ l, ∫ τ, U l τ ∂(ν l)).rTensor R * Z -
        Z * (∑ l, ∫ τ, U l τ ∂(ν l)).rTensor R) +
      ∑ k, ∫ τ, (star (W k τ)).rTensor R * Z * (Vo k τ).rTensor R ∂(μ k) := by
  rw [h3_ampl_eq, h3_amplF_congr R hrep, h3_amplF_add, h3_amplF_smul, h3_amplF_sub,
    h3_amplF_left, h3_amplF_right, h3_amplF_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h3_amplF_integral R (μ k) (fun τ X => star (W k τ) * X * Vo k τ) (hint k)]
  simp only [h3_amplF_sandwich]

end Blocks


theorem prop_5_2_proof (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (𝒮 : Set (E →L[ℂ] E)) (Ld : SuperOp E E) (mass : ℝ) (hLd1 : Ld 1 = 0)
    (hclass : InFilteredClass (H₀ + V) 𝒮 Ld mass)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (h𝒮 : ∀ S ∈ 𝒮, ‖S‖ ≤ 1 ∧ HasBandwidth H₀ S B ∧
      (D * S.rTensor R - S.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0) :
    ‖ampl Ld R D‖ ≤ 2 * mass ∧
      ‖ampl Ld R D * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
        (16 + 8 * ε * n) * mass * Real.exp (-(eta lam B) * n) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  obtain ⟨Ω, mΩ, κ, κ', fκ, fκ', μ, ν, θ, W, Vo, U, hθ, hW1, hVoE, hUE, hWm, hVom, hUm, hμ1,
    hν1, hmass, hrep⟩ := hclass
  have h𝒮1 : ∀ S ∈ 𝒮, ‖S‖ ≤ 1 := fun S hS => (h𝒮 S hS).1
  have hVo1 : ∀ k τ, ‖Vo k τ‖ ≤ 1 := fun k τ => h3_norm_evolved (hH₀.add hV) h𝒮1 (hVoE k τ)
  have hU1 : ∀ l τ, ‖U l τ‖ ≤ 1 := fun l τ => h3_norm_evolved (hH₀.add hV) h𝒮1 (hUE l τ)
  have hint : ∀ k (X : E →L[ℂ] E), Integrable (fun τ => star (W k τ) * X * Vo k τ) (μ k) :=
    fun k X => h3_integrable_of_le hθ (hμ1 k) (((hWm k).star.mul_const X).mul (hVom k))
      (norm_nonneg X) fun τ => (ev_mul_right (hVo1 k τ) _).trans
        (ev_mul_left ((norm_star _).le.trans (hW1 k τ)) X)
  have hUi : ∀ l, Integrable (U l) (ν l) := fun l =>
    h3_integrable_of_le hθ (hν1 l) (hUm l) zero_le_one (hU1 l)
  have hG : ∑ k, ∫ τ, star (W k τ) * Vo k τ ∂μ k = 0 := by
    have h := hrep 1
    rw [hLd1] at h
    simpa using h.symm
  have hWV : ∀ k, Integrable (fun τ => star (W k τ) * Vo k τ) (μ k) := fun k => by
    simpa using hint k 1
  have hM := h3_ampl_filtered R μ ν W Vo U Ld hrep hint D
  have hφ : Continuous (referenceLift (E := E) R) :=
    (referenceLift (E := E) R).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hφn : ∀ A : E →L[ℂ] E, ‖referenceLift (E := E) R A‖ ≤ ‖A‖ := fun A => norm_rTensor_le R A
  have hmain := h3_main (referenceLift (E := E) R) hφ hφn μ ν θ W Vo U hθ hW1 hVo1 hWm hVom
    hμ1 hν1 hUi hG hWV D (ampl Ld R D) hD hM
  have hA0 : 0 ≤ ∑ k, ∫ τ, (1 + θ τ) ∂μ k :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun τ => show (0 : ℝ) ≤ 1 + θ τ by linarith [hθ τ]
  have hε0 : 0 ≤ ε := h3_eps_nonneg V hn hVn
  refine ⟨?_, ?_⟩
  · have h := hmain 1 2 (fun k τ => h3_comm_one hD ((hφn _).trans (hVo1 k τ)) (hθ τ))
      (fun l τ => h3_comm_one hD ((hφn _).trans (hU1 l τ)) (hθ τ))
    calc ‖ampl Ld R D‖ = ‖ampl Ld R D * 1‖ := by rw [mul_one]
      _ ≤ _ := h
      _ ≤ 2 * mass := by linarith
  · have hc0 : 0 ≤ (16 + 8 * ε * n) * Real.exp (-(eta lam B) * n) :=
      mul_nonneg (by positivity) (Real.exp_pos _).le
    have hwin := h3_window (referenceLift (E := E) R) hφ hφn H₀ V hH₀ hV n hn B lam ε hB hlam
      hBn hVn hε hband 𝒮 D hD hDH₀ hDV h𝒮
    have h := hmain (referenceLift (E := E) R (specProj (H₀ + V) (5 * lam / 2 * n)))
      ((16 + 8 * ε * n) * Real.exp (-(eta lam B) * n))
      (fun k τ => hwin (θ τ) (hθ τ) (Vo k τ) (hVoE k τ))
      (fun l τ => hwin (θ τ) (hθ τ) (U l τ) (hUE l τ))
    calc _ ≤ _ := h
      _ ≤ (16 + 8 * ε * n) * Real.exp (-(eta lam B) * n) * mass :=
        mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = _ := by ring

end PassiveMemory
