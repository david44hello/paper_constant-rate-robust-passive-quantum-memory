-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Hermitianize
public import PassiveMemory.Proofs.AmpliationMaps
public import PassiveMemory.Proofs.AmpliationChannels
public import PassiveMemory.Proofs.Unitary
public import PassiveMemory.Proofs.Reference
public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary

/-!
# Diamond-norm storage under unitary evolution

For any decoder whose Heisenberg picture commutes with the unperturbed Hamiltonian and has a vanishing
commutator with the perturbation on the low-energy window, the unitary evolution stores the code.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### Auxiliary facts -/

/-- The difference of two composites of completely positive maps commutes with adjoints. -/
theorem ru_map_adjoint {K G : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [CompleteSpace K] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] {Dec : SuperOp E G} {S : SuperOp E E}
    {𝓕 : SuperOp K E} (hDec : IsCP Dec) (hS : IsCP S) (h𝓕 : IsCP 𝓕) (X : K →L[ℂ] K) :
    (Dec ∘ₗ S ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (ContinuousLinearMap.adjoint X) =
      ContinuousLinearMap.adjoint ((Dec ∘ₗ S ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) X) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, h𝓕.map_adjoint, hS.map_adjoint,
    hDec.map_adjoint, map_sub]

omit [FiniteDimensional ℂ E] in
/-- The adjoint of `e^{-itH}` is `e^{itH}` for a self-adjoint `H`. -/
theorem ru_adjoint_exp (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) :
    ContinuousLinearMap.adjoint (NormedSpace.exp ((-(t * Complex.I)) • H)) =
      NormedSpace.exp ((t * Complex.I) • H) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, NormedSpace.star_exp, star_smul, hH.star_eq]
  congr 2
  simp [Complex.conj_ofReal]

/-- A unital star algebra homomorphism of operator algebras commutes with the exponential. -/
theorem ru_map_exp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (F →L[ℂ] F)) (c : ℂ) (H : E →L[ℂ] E) :
    φ (NormedSpace.exp (c • H)) = NormedSpace.exp (c • φ H) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (F →L[ℂ] F) := .restrictScalars ℚ ℂ _
  have hc : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  rw [NormedSpace.map_exp φ hc, map_smul]

/-- Tensoring with the identity of a reference space commutes with the exponential. -/
theorem ru_rTensor_exp (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (c : ℂ) (H : E →L[ℂ] E) :
    (NormedSpace.exp (c • H)).rTensor R = NormedSpace.exp (c • H.rTensor R) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  exact ru_map_exp (referenceLift (E := E) R) c H

/-- The ampliation of `Dec ∘ (U · U†) ∘ 𝓕 - Dec ∘ 𝓕` is `Dec ⊗ id` applied to
`(U ⊗ 1) ω (U ⊗ 1)† - ω`, with `ω = (𝓕 ⊗ id)(w)`. -/
theorem ru_ampl_split {K G : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [CompleteSpace K] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (Dec : SuperOp E G) (U : E →L[ℂ] E)
    (𝓕 : SuperOp K E) (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (w : (K ⊗[ℂ] R) →L[ℂ] (K ⊗[ℂ] R)) :
    ampl (Dec ∘ₗ sandwich U U ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) R w =
      ampl Dec R (U.rTensor R * ampl 𝓕 R w * (ContinuousLinearMap.adjoint U).rTensor R -
        ampl 𝓕 R w) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  rw [ampl_sub_left, ampl_comp, ampl_comp, ampl_comp, ampl_sandwich, ampl_sub,
    ContinuousLinearMap.adjoint_rTensor]
  rfl

/-- If every output of `𝓕` lives in the range of a self-adjoint `P`, then so does every output of
`𝓕 ⊗ id`, in the range of `P ⊗ 1`. -/
theorem ru_ampl_supp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [CompleteSpace K] (𝓕 : SuperOp K E) (P : E →L[ℂ] E)
    (hP : IsSelfAdjoint P) (hsupp : ∀ τ : K →L[ℂ] K, P * 𝓕 τ * P = 𝓕 τ) (R : Type*)
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (w : (K ⊗[ℂ] R) →L[ℂ] (K ⊗[ℂ] R)) :
    P.rTensor R * ampl 𝓕 R w * P.rTensor R = ampl 𝓕 R w := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hPP : ContinuousLinearMap.adjoint P = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hP.star_eq]
  have hcomp : sandwich P P ∘ₗ 𝓕 = 𝓕 := by
    refine LinearMap.ext fun τ => ?_
    rw [LinearMap.comp_apply, am_sandwich_apply, hPP]
    exact hsupp τ
  have h := ampl_comp (R := R) (sandwich P P) 𝓕 w
  rw [hcomp, ampl_sandwich, ContinuousLinearMap.adjoint_rTensor, hPP] at h
  conv_rhs => rw [h]
  rfl

/-- The zero-temperature estimate for a decoded observable `D` on `E ⊗ R`, for an initial density
supported at low energy of `H₀ ⊗ 1` and the evolution generated by `(H₀ + V) ⊗ 1`. -/
theorem ru_core (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (n : ℕ)
    (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (ω₀ : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hω₀ : IsDensity ω₀)
    (hsupp : (specProj H₀ (lam / 2 * n)).rTensor R * ω₀ *
      (specProj H₀ (lam / 2 * n)).rTensor R = ω₀)
    (t : ℝ) (ht : |t| ≤ Real.exp (eta lam B * n / 2)) :
    ‖tr (D * ((NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V))).rTensor R * ω₀ *
        (NormedSpace.exp ((t * Complex.I) • (H₀ + V))).rTensor R - ω₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta lam B * n / 2)) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have hH₀' : IsSelfAdjoint (H₀.rTensor R) := hH₀.map (referenceLift (E := E) R)
  have hV' : IsSelfAdjoint (V.rTensor R) := hV.map (referenceLift (E := E) R)
  have hVn' : ‖V.rTensor R‖ ≤ ε * n := (ContinuousLinearMap.norm_rTensor_le R V).trans hVn
  have hband' := HasBandwidth.rTensor R hband hH₀
  have hwin := lemma_3_2_proof (H₀.rTensor R) (V.rTensor R) hH₀' hV' n hn B lam ε hB hlam hVn'
    hε hband'
  rw [specProj_rTensor R hH₀] at hDV hsupp
  rw [ru_rTensor_exp, ru_rTensor_exp, ContinuousLinearMap.rTensor_add]
  exact thm_1_2_c_abstract_of (H₀.rTensor R) (V.rTensor R) D hH₀' hV' n hn B lam ε hB hlam hVn'
    hε hband' hD hDH₀ hDV ω₀ hω₀ hsupp t ht
    (hwin (lam / 2) (3 * lam / 2) (by linarith)).2
    (hwin (3 * lam / 2) (16 * lam) (by linarith)).1

/-! ### The diamond-norm bound -/

/-- Diamond-norm storage for the unitary evolution of the perturbed Hamiltonian. -/
theorem sec_7_reduction_unitary_proof {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht : |t| ≤ Real.exp (eta lam B * n / 2)) :
    DiamondLe
      (Dec ∘ₗ sandwich (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V)))
          (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V))) ∘ₗ 𝓕 - Dec ∘ₗ 𝓕)
      ((4 + 2 * ε * n) * Real.exp (-(eta lam B * n / 2))) := by
  have hadj := ru_adjoint_exp (H₀ + V) (hH₀.add hV) t
  refine diamondLe_of_forall_isDensity
    (fun X => ru_map_adjoint hDec.1 (isCP_sandwich _) h𝓕.1 X) ?_
  intro R _ _ _ w hw
  rw [ru_ampl_split, hadj]
  refine traceNorm_le_of_forall fun A hA => ?_
  rw [tr_mul_ampl_of_isTraceDual hDecd]
  obtain ⟨hD, hDH₀, hDV⟩ := hP R A hA
  exact ru_core H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband R _ hD hDH₀ hDV _
    (h𝓕.ampl_isDensity hw) (ru_ampl_supp 𝓕 _ (specProj_selfAdjoint _ _) hsupp R w) t ht

end PassiveMemory
