-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.DecoderLift
public import PassiveMemory.Proofs.Reference
public import PassiveMemory.Proofs.QubitStorage

/-! # Decoding with an untouched reference space -/

@[expose] public section
namespace PassiveMemory

open scoped TensorProduct
open ContinuousLinearMap

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Reference
variable {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
variable (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]

/-- The concrete tensor representation on the physical and reference registers. -/
noncomputable def dec_embed (n : ℕ) : (Qubits n →L[ℂ] Qubits n) →⋆ₐ[ℂ]
    ((Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) := by
  let := FiniteDimensional.complete ℂ R
  exact referenceLift R

theorem dec_embed_apply (X : Qubits n →L[ℂ] Qubits n) : dec_embed R n X = X.rTensor R := by
  rfl

theorem dec_ref_eq (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) :
    dec_amp C E (dec_embed R n) A = C.decObsRef E R A := by
  unfold dec_amp CSSCode.decObsRef dec_rep
  simp only [dec_embed_apply]

end Reference

theorem sec_2_2_decoded_obs_ref_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (hA₁ : ‖A‖ ≤ 1) :
    ‖C.decObsRef E R A‖ ≤ 1 ∧
      C.decObsRef E R A * (checkHam C).rTensor R = (checkHam C).rTensor R * C.decObsRef E R A := by
  have h : dec_embed R n C.codeProj * A * dec_embed R n C.codeProj = A := by
    rwa [dec_embed_apply]
  have hn := dec_amp_norm C E (dec_embed R n) h hA₁
  have hc := dec_amp_commutes C E (dec_embed R n) h
  rw [dec_ref_eq] at hn
  rw [dec_ref_eq, dec_embed_apply] at hc
  exact ⟨hn, hc⟩

theorem lemma_2_3_commutator_ref_proof {n mX mZ : ℕ} (C : CSSCode n mX mZ) (E : C.MinWeightReps)
    (Δ r : ℕ) (hinc : C.IncidenceLe Δ) (s d₀ : ℝ) (hs : 0 < s) (hd₀ : 0 < d₀)
    (hsound : C.Sound s) (hdist : C.DistAtLeast (d₀ * n)) (hn : 10 * ((r : ℝ) * Δ / s + r) / d₀ < n)
    (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R))
    (hA : C.codeProj.rTensor R * A * C.codeProj.rTensor R = A) (S : Finset (Fin n)) (hS : S.card ≤ r)
    (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T S) :
    (C.decObsRef E R A * T.rTensor R - T.rTensor R * C.decObsRef E R A) *
      (specProj (checkHam C) (s * d₀ / 5 * n)).rTensor R = 0 := by
  have h : dec_embed R n C.codeProj * A * dec_embed R n C.codeProj = A := by
    rwa [dec_embed_apply]
  have hc := dec_amp_local C E (dec_embed R n) Δ r hinc s d₀ hs hd₀ hsound hdist hn
    A h S hS T hT
  rwa [dec_ref_eq, dec_embed_apply, dec_embed_apply] at hc

end PassiveMemory
