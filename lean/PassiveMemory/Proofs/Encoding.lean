-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Hermitianize
public import PassiveMemory.Proofs.AmpliationMaps

/-!
# Encoding isometries

An isometry `W` onto the code space gives the encoding channel `τ ↦ W τ W†`. If a decoder fixes
every operator on the code space and the code space lies in a low-energy window, then a
diamond-norm bound for all preparation channels with outputs in that window gives the bound
`‖W† 𝒟(Ψ(W · W†)) W - id‖_◇ ≤ δ` for the encoded memory.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace

local notation "adj" => ContinuousLinearMap.adjoint

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

/-- Composing with `X ↦ L X M†` for contractions `L`, `M` does not increase the diamond norm. -/
theorem DiamondLe.sandwich_comp {Ψ : SuperOp E F} {δ : ℝ} (h : DiamondLe Ψ δ) {L M : F →L[ℂ] G}
    (hL : ‖L‖ ≤ 1) (hM : ‖M‖ ≤ 1) : DiamondLe (sandwich L M ∘ₗ Ψ) δ := by
  intro R _ _ _ X
  rw [ampl_comp, ampl_sandwich]
  have h1 := traceNorm_conj_le (L.rTensor R) (M.rTensor R) (ampl Ψ R X)
  have h2 : ‖L.rTensor R‖ * ‖M.rTensor R‖ ≤ 1 :=
    (mul_le_mul ((ContinuousLinearMap.norm_rTensor_le R L).trans hL)
      ((ContinuousLinearMap.norm_rTensor_le R M).trans hM)
      (ContinuousLinearMap.opNorm_nonneg (M.rTensor R)) zero_le_one).trans
      (one_mul 1).le
  have h3 := traceNorm_nonneg (ampl Ψ R X)
  calc traceNorm (L.rTensor R ∘L ampl Ψ R X ∘L adj (M.rTensor R))
      ≤ ‖L.rTensor R‖ * ‖M.rTensor R‖ * traceNorm (ampl Ψ R X) := h1
    _ ≤ 1 * traceNorm (ampl Ψ R X) := mul_le_mul_of_nonneg_right h2 h3
    _ = traceNorm (ampl Ψ R X) := one_mul _
    _ ≤ δ * traceNorm X := h R X

/-- An isometry `W` gives the channel `τ ↦ W τ W†`. -/
theorem enc_isChannel_sandwich {W : E →L[ℂ] F} (hW : adj W ∘L W = 1) :
    IsChannel (sandwich W W) := by
  refine ⟨isCP_sandwich W, fun X => ?_⟩
  change tr (W ∘L X ∘L adj W) = tr X
  rw [tr_comp_comm W (X ∘L adj W), ContinuousLinearMap.comp_assoc, hW,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- From preparation channels to the encoded memory: let the decoder `Dec` fix every operator
supported on the range of the projection `Pi`, and let `P Pi = Pi` for a self-adjoint `P`. If
`‖Dec ∘ Ψ ∘ ℱ - Dec ∘ ℱ‖_◇ ≤ δ` for every channel `ℱ` whose outputs are supported in the range of
`P`, then for every isometry `W` with `W W† = Pi`:
`‖W† Dec(Ψ(W · W†)) W - id‖_◇ ≤ δ`. -/
theorem diamondLe_encoding_of_preparation (Dec Ψ : SuperOp E E) (Pi P : E →L[ℂ] E)
    (hP : IsSelfAdjoint P) (hPPi : P * Pi = Pi)
    (hfix : ∀ τ : E →L[ℂ] E, Pi * τ * Pi = τ → Dec τ = τ) (δ : ℝ)
    (hprep : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
      [CompleteSpace K] (𝓕 : SuperOp K E), IsChannel 𝓕 →
      (∀ τ : K →L[ℂ] K, P * 𝓕 τ * P = 𝓕 τ) → DiamondLe (Dec ∘ₗ Ψ ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) δ)
    (Lg : Type) [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
    [CompleteSpace Lg] (W : Lg →L[ℂ] E) (hW : adj W ∘L W = 1) (hWW : W ∘L adj W = Pi) :
    DiamondLe (sandwich (adj W) (adj W) ∘ₗ Dec ∘ₗ Ψ ∘ₗ sandwich W W - LinearMap.id) δ := by
  have hPi : adj Pi = Pi := by
    rw [← hWW, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hPiP : Pi * P = Pi := by
    have h := congrArg adj hPPi
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hPi,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hP] at h
    exact h
  have h1 : Pi ∘L W = W := by
    rw [← hWW, ContinuousLinearMap.comp_assoc, hW, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id]
  have h2 : adj W ∘L Pi = adj W := by
    rw [← hWW, ← ContinuousLinearMap.comp_assoc, hW, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  have hout (τ : Lg →L[ℂ] Lg) : Pi * sandwich W W τ * Pi = sandwich W W τ := by
    change Pi * (W ∘L τ ∘L adj W) * Pi = W ∘L τ ∘L adj W
    calc Pi * (W ∘L τ ∘L adj W) * Pi = (Pi ∘L W) ∘L τ ∘L (adj W ∘L Pi) := by
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = W ∘L τ ∘L adj W := by rw [h1, h2]
  have hsupp (τ : Lg →L[ℂ] Lg) : P * sandwich W W τ * P = sandwich W W τ := by
    calc P * sandwich W W τ * P = P * (Pi * sandwich W W τ * Pi) * P := by rw [hout]
      _ = (P * Pi) * sandwich W W τ * (Pi * P) := by simp only [mul_assoc]
      _ = sandwich W W τ := by rw [hPPi, hPiP, hout]
  have hid : sandwich (adj W) (adj W) ∘ₗ Dec ∘ₗ sandwich W W = LinearMap.id := by
    apply LinearMap.ext
    intro τ
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hfix _ (hout τ)]
    change adj W ∘L (W ∘L τ ∘L adj W) ∘L adj (adj W) = τ
    rw [ContinuousLinearMap.adjoint_adjoint]
    calc adj W ∘L (W ∘L τ ∘L adj W) ∘L W = (adj W ∘L W) ∘L τ ∘L (adj W ∘L W) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = τ := by
          rw [hW, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_id]
  have heq : sandwich (adj W) (adj W) ∘ₗ Dec ∘ₗ Ψ ∘ₗ sandwich W W - LinearMap.id =
      sandwich (adj W) (adj W) ∘ₗ (Dec ∘ₗ Ψ ∘ₗ sandwich W W - Dec ∘ₗ sandwich W W) := by
    rw [LinearMap.comp_sub, hid]
  have hWn : ‖adj W‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_le_one_of_adjoint_comp_self hW
  rw [heq]
  exact (hprep Lg (sandwich W W) (enc_isChannel_sandwich hW) hsupp).sandwich_comp hWn hWn

end PassiveMemory
