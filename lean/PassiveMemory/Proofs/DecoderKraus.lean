-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs.DecoderChannel
public import PassiveMemory.Defs.DecoderRef
public import PassiveMemory.Proofs.DecoderBlocks
public import PassiveMemory.Proofs.AmpliationMaps

/-!
# The minimum-weight decoder as a Kraus channel

The decoder `𝒟(τ) = Σ_j Π E_j† τ E_j Π` has the Kraus operators `K_j = Π E_j†`, and
`Σ_j K_j† K_j = Σ_j E_j Π E_j† = 1`, so it is a channel. Its trace dual is
`𝒟†(A) = Σ_j E_j Π A Π E_j†`. Its outputs live on the code space. On an operator `τ = Π τ Π` of the
code space only the zero syndrome contributes, because the block `Π E_j† Π` vanishes for every other
feasible syndrome; the zero syndrome has the identity as its representative, so `𝒟(τ) = τ`.

With an encoding isometry `W` (`W† W = 1`, `W W† = Π`), the encoding `τ ↦ W τ W†` and the decoding
`τ ↦ W† 𝒟(τ) W` are channels, and decoding undoes encoding. With a reference space, the ampliated
Heisenberg decoder is the decoded observable of the projected operator.
-/

public section

namespace PassiveMemory

open scoped TensorProduct
open ContinuousLinearMap

section Kraus

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)

local notation "P" => C.codeProj

theorem h19_PP (X : Qubits n →L[ℂ] Qubits n) : P * (P * X) = P * X := by
  rw [← mul_assoc, dec_proj_idem]

/-- The adjoint of the Kraus operator `Π V†` is `V Π`. -/
theorem h19_adj_kraus (V : Qubits n →L[ℂ] Qubits n) :
    ContinuousLinearMap.adjoint (P * star V) = V * P := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star, dec_proj_star]

theorem h19_kraus_sq (V : Qubits n →L[ℂ] Qubits n) :
    ContinuousLinearMap.adjoint (P * star V) ∘L (P * star V) = V * P * star V := by
  rw [h19_adj_kraus]
  change V * P * (P * star V) = V * P * star V
  simp only [mul_assoc, h19_PP]

/-- One Kraus term of the decoder: `Π V† τ V Π`. -/
theorem h19_term (V τ : Qubits n →L[ℂ] Qubits n) :
    sandwich (P * star V) (P * star V) τ = P * (star V * τ * V) * P := by
  rw [am_sandwich_apply, h19_adj_kraus]
  change P * star V * (τ * (V * P)) = P * (star V * τ * V) * P
  simp only [mul_assoc]

/-- The completeness relation of the Kraus operators: `Σ_j E_j Π Π E_j† = 1`. -/
theorem h19_kraus_sum :
    ∑ j ∈ C.feasible, ContinuousLinearMap.adjoint (P * star (pauli (E.rep j).1 (E.rep j).2)) ∘L
      (P * star (pauli (E.rep j).1 (E.rep j).2)) = ContinuousLinearMap.id ℂ (Qubits n) := by
  rw [Finset.sum_congr rfl fun j _ => h19_kraus_sq C (pauli (E.rep j).1 (E.rep j).2)]
  exact dec_identity C E

theorem h19_channel : IsChannel (C.decChan E) := by
  unfold CSSCode.decChan
  exact isChannel_sum_sandwich _ _ (h19_kraus_sum C E)

theorem h19_dual : IsTraceDual (C.decChan E) (C.decChanDual E) := by
  unfold CSSCode.decChan CSSCode.decChanDual
  refine isTraceDual_sum _ fun j _ => ?_
  have h := isTraceDual_sandwich (P * star (pauli (E.rep j).1 (E.rep j).2))
    (P * star (pauli (E.rep j).1 (E.rep j).2))
  rw [h19_adj_kraus] at h
  exact h

/-- The outputs of the decoder live on the code space. -/
theorem h19_proj_dec (τ : Qubits n →L[ℂ] Qubits n) : P * C.decChan E τ * P = C.decChan E τ := by
  unfold CSSCode.decChan
  rw [LinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h19_term]
  simp only [mul_assoc, h19_PP, dec_proj_idem]

theorem h19_dec_mul_proj (τ : Qubits n →L[ℂ] Qubits n) : C.decChan E τ * P = C.decChan E τ := by
  conv_lhs => rw [← h19_proj_dec C E τ]
  rw [mul_assoc, dec_proj_idem, h19_proj_dec]

theorem h19_zero_feasible : (0 : Syndrome mX mZ) ∈ C.feasible := by
  have h := dec_mem C 0 0
  rwa [dec_syndrome_zero] at h

/-- The representative of the zero syndrome is the identity. -/
theorem h19_rep_zero : pauli (E.rep 0).1 (E.rep 0).2 = 1 := by
  rw [E.rep_zero]
  exact qb_pauli_zero_zero

/-- For a feasible nonzero syndrome the block `Π E_j† Π` vanishes. -/
theorem h19_block_zero (j : Syndrome mX mZ) (hj : j ∈ C.feasible) (hne : j ≠ 0) :
    P * star (pauli (E.rep j).1 (E.rep j).2) * P = 0 := by
  have hb := dec_blocks_disjoint C E j 0 hj (h19_zero_feasible C) hne
  unfold dec_rep at hb
  rw [h19_rep_zero, mul_one] at hb
  exact hb

/-- A nonzero feasible syndrome contributes nothing on an operator of the code space. -/
theorem h19_term_zero (τ : Qubits n →L[ℂ] Qubits n) (hτ : P * τ * P = τ) (j : Syndrome mX mZ)
    (hj : j ∈ C.feasible) (hne : j ≠ 0) :
    sandwich (P * star (pauli (E.rep j).1 (E.rep j).2)) (P * star (pauli (E.rep j).1 (E.rep j).2))
      τ = 0 := by
  rw [h19_term, ← hτ]
  set V := pauli (E.rep j).1 (E.rep j).2
  rw [show P * (star V * (P * τ * P) * V) * P = (P * star V * P) * τ * (P * V * P) by
    simp only [mul_assoc], h19_block_zero C E j hj hne, zero_mul, zero_mul]

/-- The decoder fixes every operator on the code space. -/
theorem h19_fix (τ : Qubits n →L[ℂ] Qubits n) (hτ : P * τ * P = τ) : C.decChan E τ = τ := by
  unfold CSSCode.decChan
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem 0 (h19_zero_feasible C)
    fun j hj hne => h19_term_zero C E τ hτ j hj hne, h19_term, h19_rep_zero, star_one, one_mul,
    mul_one, hτ]

end Kraus

/-- **Definition 2.2**, the minimum-weight decoder is a channel: `𝒟` is completely positive and
trace-preserving, its outputs live on the code space, it fixes every operator on the code space,
and its Heisenberg picture is `𝒟†(A) = Σ_j E_j Π A Π E_j†`. -/
theorem def_2_2_decoder_channel_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) :
    IsChannel (C.decChan E) ∧ IsTraceDual (C.decChan E) (C.decChanDual E) ∧
      (∀ τ : Qubits n →L[ℂ] Qubits n, C.codeProj * C.decChan E τ * C.codeProj = C.decChan E τ) ∧
      ∀ τ : Qubits n →L[ℂ] Qubits n, C.codeProj * τ * C.codeProj = τ → C.decChan E τ = τ :=
  ⟨h19_channel C E, h19_dual C E, h19_proj_dec C E, h19_fix C E⟩

/-! ### The Heisenberg decoder with a reference space -/

theorem h19_star_rTensor {n : ℕ} (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (X : Qubits n →L[ℂ] Qubits n) :
    star (X.rTensor R) = (star X).rTensor R := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_rTensor]

/-- The ampliation of the Heisenberg decoder is the decoded observable of the operator projected
onto the code space: `(𝒟† ⊗ id_R)(A) = Σ_j (E_j ⊗ I) (Π ⊗ I) A (Π ⊗ I) (E_j ⊗ I)†`. -/
theorem ampl_decChanDual {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps) (R : Type*)
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) :
    ampl (C.decChanDual E) R A =
      C.decObsRef E R (C.codeProj.rTensor R * A * C.codeProj.rTensor R) := by
  unfold CSSCode.decChanDual CSSCode.decObsRef
  rw [ampl_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ampl_sandwich, ← ContinuousLinearMap.star_eq_adjoint, h19_star_rTensor, star_mul,
    dec_proj_star, rTensor_mul, rTensor_mul, h19_star_rTensor]
  set V := pauli (E.rep j).1 (E.rep j).2
  change V.rTensor R * C.codeProj.rTensor R *
      (A * (C.codeProj.rTensor R * (star V).rTensor R)) =
    V.rTensor R * (C.codeProj.rTensor R * A * C.codeProj.rTensor R) * (star V).rTensor R
  simp only [mul_assoc]

/-! ### Encoding and decoding with an isometry -/

/-- The encoding `τ ↦ W τ W†` by an isometry `W` is a channel. -/
theorem isChannel_sandwich_of_isometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] (W : E →L[ℂ] F)
    (hW : ContinuousLinearMap.adjoint W ∘L W = 1) : IsChannel (sandwich W W) := by
  refine ⟨isCP_sandwich W, fun X => ?_⟩
  rw [am_sandwich_apply, tr_comp_comm, ContinuousLinearMap.comp_assoc, hW]
  exact congrArg tr (mul_one X)

section Isometry

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
  {Lg : Type*} [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
  [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n)

omit [FiniteDimensional ℂ Lg] in
theorem h19_proj_W (hW : ContinuousLinearMap.adjoint W ∘L W = 1)
    (hWW : W ∘L ContinuousLinearMap.adjoint W = C.codeProj) : C.codeProj ∘L W = W := by
  rw [← hWW, ContinuousLinearMap.comp_assoc, hW]
  exact ContinuousLinearMap.comp_id W

omit [FiniteDimensional ℂ Lg] in
theorem h19_W_proj (hW : ContinuousLinearMap.adjoint W ∘L W = 1)
    (hWW : W ∘L ContinuousLinearMap.adjoint W = C.codeProj) :
    ContinuousLinearMap.adjoint W ∘L C.codeProj = ContinuousLinearMap.adjoint W := by
  rw [← hWW, ← ContinuousLinearMap.comp_assoc, hW]
  exact ContinuousLinearMap.id_comp _

omit [FiniteDimensional ℂ Lg] in
/-- An encoded operator `W τ W†` lies on the code space. -/
theorem h19_encoded_on_code (hW : ContinuousLinearMap.adjoint W ∘L W = 1)
    (hWW : W ∘L ContinuousLinearMap.adjoint W = C.codeProj) (τ : Lg →L[ℂ] Lg) :
    C.codeProj * sandwich W W τ * C.codeProj = sandwich W W τ := by
  rw [am_sandwich_apply]
  change (C.codeProj ∘L (W ∘L (τ ∘L ContinuousLinearMap.adjoint W))) ∘L C.codeProj =
    W ∘L (τ ∘L ContinuousLinearMap.adjoint W)
  rw [← ContinuousLinearMap.comp_assoc, h19_proj_W C W hW hWW, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, h19_W_proj C W hW hWW]

end Isometry

set_option linter.unusedVariables false in
/-- Decoding into the logical space, `τ ↦ W† 𝒟(τ) W`, is a channel. (Only `W W† = Π` is used.) -/
theorem isChannel_decode_of_isometry {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    {Lg : Type*} [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
    [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n) (hW : ContinuousLinearMap.adjoint W ∘L W = 1)
    (hWW : W ∘L ContinuousLinearMap.adjoint W = C.codeProj) :
    IsChannel (sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ
      C.decChan E) := by
  refine ⟨(isCP_sandwich _).comp (h19_channel C E).1, fun τ => ?_⟩
  rw [LinearMap.comp_apply, am_sandwich_apply, ContinuousLinearMap.adjoint_adjoint, tr_comp_comm,
    ContinuousLinearMap.comp_assoc, hWW]
  change tr (C.decChan E τ * C.codeProj) = tr τ
  rw [h19_dec_mul_proj, (h19_channel C E).2 τ]

/-- Decoding undoes encoding: `W† 𝒟(W τ W†) W = τ`. -/
theorem decode_encode_of_isometry {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    {Lg : Type*} [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg] [FiniteDimensional ℂ Lg]
    [CompleteSpace Lg] (W : Lg →L[ℂ] Qubits n) (hW : ContinuousLinearMap.adjoint W ∘L W = 1)
    (hWW : W ∘L ContinuousLinearMap.adjoint W = C.codeProj) :
    sandwich (ContinuousLinearMap.adjoint W) (ContinuousLinearMap.adjoint W) ∘ₗ C.decChan E ∘ₗ
        sandwich W W = LinearMap.id := by
  refine LinearMap.ext fun τ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    h19_fix C E _ (h19_encoded_on_code C W hW hWW τ), am_sandwich_apply, am_sandwich_apply,
    ContinuousLinearMap.adjoint_adjoint]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [hW, ← ContinuousLinearMap.comp_assoc (ContinuousLinearMap.adjoint W) W, hW]
  change (1 : Lg →L[ℂ] Lg) * (τ * 1) = τ
  rw [one_mul, mul_one]

end PassiveMemory
