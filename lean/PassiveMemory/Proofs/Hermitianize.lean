-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Ampliation
public import PassiveMemory.Proofs.TraceNorm

/-!
# From density operators to the diamond norm

If a superoperator `Ψ` commutes with adjoints and `‖(Ψ ⊗ id_R)(w)‖₁ ≤ δ` for every finite-dimensional
reference space `R` and every density operator `w` on `E ⊗ R`, then `‖Ψ‖_◇ ≤ δ`.

Route: a positive operator is a nonnegative multiple of a density operator; a self-adjoint operator
is a difference of two positive operators whose traces add up to its trace norm; a general operator
`X` is the off-diagonal block of the self-adjoint operator `X ⊗ |0⟩⟨1| + X† ⊗ |1⟩⟨0|` on the
reference space enlarged by `ℂ²`, and the trace norm of that operator is `2 ‖X‖₁`.
-/

@[expose] public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace ComplexOrder

local notation "adj" => ContinuousLinearMap.adjoint

/-! ### Off-diagonal block operators -/

section Block

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
/-- An operator `V` with `V† V = 1` preserves norms. -/
theorem norm_apply_of_adjoint_comp_self {V : H →L[ℂ] K}
    (hV : adj V ∘L V = ContinuousLinearMap.id ℂ H) (x : H) : ‖V x‖ = ‖x‖ := by
  have h1 : adj V (V x) = x := by
    have := DFunLike.congr_fun hV x
    simpa using this
  have h : ⟪V x, V x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, h1]
  have h2 : ‖V x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
/-- An operator `V` with `V† V = 1` has norm at most one. -/
theorem norm_le_one_of_adjoint_comp_self {V : H →L[ℂ] K}
    (hV : adj V ∘L V = ContinuousLinearMap.id ℂ H) : ‖V‖ ≤ 1 :=
  V.opNorm_le_bound zero_le_one fun x => by rw [norm_apply_of_adjoint_comp_self hV, one_mul]

/-- The off-diagonal block operator `V₀ Y V₁† + V₁ Y† V₀†`. -/
noncomputable def offDiag (V₀ V₁ : H →L[ℂ] K) (Y : H →L[ℂ] H) : K →L[ℂ] K :=
  V₀ ∘L Y ∘L adj V₁ + V₁ ∘L adj Y ∘L adj V₀

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
theorem offDiag_isSelfAdjoint (V₀ V₁ : H →L[ℂ] K) (Y : H →L[ℂ] H) :
    IsSelfAdjoint (offDiag V₀ V₁ Y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  unfold offDiag
  simp only [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]
  exact add_comm _ _

/-- `‖V₀ Y V₁† + V₁ Y† V₀†‖₁ ≤ 2 ‖Y‖₁` for contractions `V₀`, `V₁`. -/
theorem traceNorm_offDiag_le {V₀ V₁ : H →L[ℂ] K} (h0 : ‖V₀‖ ≤ 1) (h1 : ‖V₁‖ ≤ 1)
    (Y : H →L[ℂ] H) : traceNorm (offDiag V₀ V₁ Y) ≤ 2 * traceNorm Y := by
  have ha := traceNorm_conj_le V₀ V₁ Y
  have hb := traceNorm_conj_le V₁ V₀ (adj Y)
  rw [traceNorm_adjoint] at hb
  have hY := traceNorm_nonneg Y
  have hc : ‖V₀‖ * ‖V₁‖ ≤ 1 :=
    (mul_le_mul h0 h1 (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  have hd : ‖V₁‖ * ‖V₀‖ ≤ 1 :=
    (mul_le_mul h1 h0 (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  calc traceNorm (offDiag V₀ V₁ Y)
      ≤ traceNorm (V₀ ∘L Y ∘L adj V₁) + traceNorm (V₁ ∘L adj Y ∘L adj V₀) :=
        traceNorm_add_le _ _
    _ ≤ ‖V₀‖ * ‖V₁‖ * traceNorm Y + ‖V₁‖ * ‖V₀‖ * traceNorm Y := add_le_add ha hb
    _ ≤ 2 * traceNorm Y := by
        nlinarith [mul_le_mul_of_nonneg_right hc hY, mul_le_mul_of_nonneg_right hd hY]

variable {V₀ V₁ : H →L[ℂ] K}

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
/-- If `V₀`, `V₁` are isometries with orthogonal ranges that together span `K`, then the block
operator `V₁ B V₀† + V₀ B† V₁†` of a contraction `B` is a contraction. -/
theorem norm_offDiag_le (h00 : adj V₀ ∘L V₀ = ContinuousLinearMap.id ℂ H)
    (h11 : adj V₁ ∘L V₁ = ContinuousLinearMap.id ℂ H) (h01 : adj V₀ ∘L V₁ = 0)
    (hsum : V₀ ∘L adj V₀ + V₁ ∘L adj V₁ = ContinuousLinearMap.id ℂ K) {B : H →L[ℂ] H}
    (hB : ‖B‖ ≤ 1) : ‖offDiag V₁ V₀ B‖ ≤ 1 := by
  have h10 : adj V₁ ∘L V₀ = 0 := by
    have := congrArg adj h01
    simpa [ContinuousLinearMap.adjoint_comp] using this
  have horth (a b : H) : ⟪V₁ a, V₀ b⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, h10]
    simp
  have horth' (a b : H) : ⟪V₀ a, V₁ b⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, h01]
    simp
  have hB' : ‖adj B‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact hB
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hAv : offDiag V₁ V₀ B v = V₁ (B (adj V₀ v)) + V₀ (adj B (adj V₁ v)) := rfl
  have e1 : ‖V₁ (B (adj V₀ v)) + V₀ (adj B (adj V₁ v))‖ *
      ‖V₁ (B (adj V₀ v)) + V₀ (adj B (adj V₁ v))‖ =
      ‖B (adj V₀ v)‖ * ‖B (adj V₀ v)‖ + ‖adj B (adj V₁ v)‖ * ‖adj B (adj V₁ v)‖ := by
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth _ _),
      norm_apply_of_adjoint_comp_self h11, norm_apply_of_adjoint_comp_self h00]
  have e2 : ‖v‖ * ‖v‖ = ‖adj V₀ v‖ * ‖adj V₀ v‖ + ‖adj V₁ v‖ * ‖adj V₁ v‖ := by
    have hv : V₀ (adj V₀ v) + V₁ (adj V₁ v) = v := by
      have := DFunLike.congr_fun hsum v
      simpa using this
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (horth' (adj V₀ v) (adj V₁ v))
    rw [hv, norm_apply_of_adjoint_comp_self h00, norm_apply_of_adjoint_comp_self h11] at h
    exact h
  have hx : ‖B (adj V₀ v)‖ ≤ ‖adj V₀ v‖ :=
    (B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB)
  have hy : ‖adj B (adj V₁ v)‖ ≤ ‖adj V₁ v‖ :=
    ((adj B).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB')
  rw [hAv]
  apply (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).mpr
  rw [e1, e2]
  exact add_le_add (mul_self_le_mul_self (norm_nonneg _) hx)
    (mul_self_le_mul_self (norm_nonneg _) hy)

/-- `Tr((V₁ B V₀† + V₀ B† V₁†)(V₀ Y V₁† + V₁ Y† V₀†)) = Tr(B Y) + conj Tr(B Y)`. -/
theorem tr_offDiag_mul_offDiag (h00 : adj V₀ ∘L V₀ = ContinuousLinearMap.id ℂ H)
    (h11 : adj V₁ ∘L V₁ = ContinuousLinearMap.id ℂ H) (h01 : adj V₀ ∘L V₁ = 0)
    (B Y : H →L[ℂ] H) :
    tr (offDiag V₁ V₀ B * offDiag V₀ V₁ Y) = tr (B * Y) + (starRingEnd ℂ) (tr (B * Y)) := by
  have h10 : adj V₁ ∘L V₀ = 0 := by
    have := congrArg adj h01
    simpa [ContinuousLinearMap.adjoint_comp] using this
  have r00 (Z : K →L[ℂ] H) : adj V₀ ∘L V₀ ∘L Z = Z := by
    rw [← ContinuousLinearMap.comp_assoc, h00, ContinuousLinearMap.id_comp]
  have r11 (Z : K →L[ℂ] H) : adj V₁ ∘L V₁ ∘L Z = Z := by
    rw [← ContinuousLinearMap.comp_assoc, h11, ContinuousLinearMap.id_comp]
  have r01 (Z : K →L[ℂ] H) : adj V₀ ∘L V₁ ∘L Z = 0 := by
    rw [← ContinuousLinearMap.comp_assoc, h01, ContinuousLinearMap.zero_comp]
  have r10 (Z : K →L[ℂ] H) : adj V₁ ∘L V₀ ∘L Z = 0 := by
    rw [← ContinuousLinearMap.comp_assoc, h10, ContinuousLinearMap.zero_comp]
  have hprod : offDiag V₁ V₀ B * offDiag V₀ V₁ Y =
      V₁ ∘L (B * Y) ∘L adj V₁ + V₀ ∘L (adj B * adj Y) ∘L adj V₀ := by
    unfold offDiag
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc, r00, r11, r01, r10,
      ContinuousLinearMap.comp_zero, add_zero, zero_add]
  have t1 : tr (V₁ ∘L (B * Y) ∘L adj V₁) = tr (B * Y) := by
    rw [tr_comp_comm V₁ ((B * Y) ∘L adj V₁), ContinuousLinearMap.comp_assoc, h11,
      ContinuousLinearMap.comp_id]
  have t0 : tr (V₀ ∘L (adj B * adj Y) ∘L adj V₀) = (starRingEnd ℂ) (tr (B * Y)) := by
    rw [tr_comp_comm V₀ ((adj B * adj Y) ∘L adj V₀), ContinuousLinearMap.comp_assoc, h00,
      ContinuousLinearMap.comp_id]
    have h : adj B * adj Y = adj (Y * B) := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.adjoint_comp]
    rw [h, tr_adjoint, cf_tr_mul_comm]
  rw [hprod, cf_tr_add, t1, t0]

/-- A nonzero complex number can be rotated onto the positive real axis. -/
theorem exists_phase (z : ℂ) (hz : z ≠ 0) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  have hne : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hz
  refine ⟨(starRingEnd ℂ) z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr hz)]
  · rw [div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_self_div_self]

/-- If `V₀`, `V₁` are isometries with orthogonal ranges that together span `K`, then
`2 ‖Y‖₁ ≤ ‖V₀ Y V₁† + V₁ Y† V₀†‖₁`. -/
theorem two_mul_traceNorm_le_offDiag (h00 : adj V₀ ∘L V₀ = ContinuousLinearMap.id ℂ H)
    (h11 : adj V₁ ∘L V₁ = ContinuousLinearMap.id ℂ H) (h01 : adj V₀ ∘L V₁ = 0)
    (hsum : V₀ ∘L adj V₀ + V₁ ∘L adj V₁ = ContinuousLinearMap.id ℂ K) (Y : H →L[ℂ] H) :
    2 * traceNorm Y ≤ traceNorm (offDiag V₀ V₁ Y) := by
  have key : ∀ B : H →L[ℂ] H, ‖B‖ ≤ 1 → ‖tr (B * Y)‖ ≤ traceNorm (offDiag V₀ V₁ Y) / 2 := by
    intro B hB
    by_cases hz0 : tr (B * Y) = 0
    · rw [hz0, norm_zero]
      exact div_nonneg (traceNorm_nonneg _) (by norm_num)
    · obtain ⟨u, hun, huz⟩ := exists_phase (tr (B * Y)) hz0
      have hB' : ‖u • B‖ ≤ 1 := by
        rw [norm_smul, hun, one_mul]
        exact hB
      have htr : tr ((u • B) * Y) = (‖tr (B * Y)‖ : ℂ) := by
        rw [smul_mul_assoc, cf_tr_smul, huz]
      have h1 := tr_offDiag_mul_offDiag h00 h11 h01 (u • B) Y
      rw [htr, Complex.conj_ofReal, ← Complex.ofReal_add] at h1
      have h2 := norm_tr_mul_le (offDiag V₁ V₀ (u • B)) (offDiag V₀ V₁ Y)
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
      have h3 := norm_offDiag_le h00 h11 h01 hsum hB'
      have h5 : ‖offDiag V₁ V₀ (u • B)‖ * traceNorm (offDiag V₀ V₁ Y) ≤
          traceNorm (offDiag V₀ V₁ Y) :=
        mul_le_of_le_one_left (traceNorm_nonneg _) h3
      linarith
  have := traceNorm_le_of_forall key
  linarith

end Block

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

/-! ### Ampliations and adjoints -/

/-- If `Ψ` commutes with adjoints, then so does each of its ampliations. -/
theorem ampl_adjoint_of {Ψ : SuperOp E F} (hΨ : ∀ X : E →L[ℂ] E, Ψ (adj X) = adj (Ψ X))
    {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) : ampl Ψ R (adj Y) = adj (ampl Ψ R Y) := by
  unfold ampl
  simp only [map_sum, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ← hΨ, ContinuousLinearMap.comp_assoc]
  exact Finset.sum_comm

/-! ### Enlarging the reference space -/

section Lift

variable {R S : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- The embedding `E ⊗ R → E ⊗ (R ⊗ S)`, `e ⊗ r ↦ e ⊗ (r ⊗ s)`, for a vector `s` of `S`. -/
noncomputable def refEmbed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : Type*)
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (s : S) :=
  (tmulRight R s).lTensor E

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] [FiniteDimensional ℂ S] in
theorem refEmbed_comp_tmulRight (s : S) (r : R) :
    refEmbed E R s ∘L tmulRight E r = tmulRight E (r ⊗ₜ[ℂ] s) := by
  ext e
  rfl

theorem adjoint_refEmbed_comp_refEmbed (s s' : S) :
    adj (refEmbed E R s) ∘L refEmbed E R s' =
      ⟪s, s'⟫_ℂ • ContinuousLinearMap.id ℂ (E ⊗[ℂ] R) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  unfold refEmbed
  rw [ContinuousLinearMap.adjoint_lTensor, ← ContinuousLinearMap.lTensor_comp,
    adjoint_tmulRight_comp_tmulRight, ContinuousLinearMap.lTensor_smul,
    ContinuousLinearMap.lTensor_id]

/-- Along an orthonormal basis `c₀, c₁` of `S`, the two embeddings are isometries with orthogonal
ranges that together span `E ⊗ (R ⊗ S)`. -/
theorem refEmbed_block (c : OrthonormalBasis (Fin 2) ℂ S) :
    adj (refEmbed E R (c 0)) ∘L refEmbed E R (c 0) = ContinuousLinearMap.id ℂ (E ⊗[ℂ] R) ∧
    adj (refEmbed E R (c 1)) ∘L refEmbed E R (c 1) = ContinuousLinearMap.id ℂ (E ⊗[ℂ] R) ∧
    adj (refEmbed E R (c 0)) ∘L refEmbed E R (c 1) = 0 ∧
    refEmbed E R (c 0) ∘L adj (refEmbed E R (c 0)) +
      refEmbed E R (c 1) ∘L adj (refEmbed E R (c 1)) = ContinuousLinearMap.id ℂ _ := by
  have hc (i j : Fin 2) : ⟪c i, c j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp c.orthonormal i j
  have h00 : ⟪c 0, c 0⟫_ℂ = 1 := by simp
  have h11 : ⟪c 1, c 1⟫_ℂ = 1 := by simp
  have h01 : ⟪c 0, c 1⟫_ℂ = 0 := by simp [hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [adjoint_refEmbed_comp_refEmbed, h00]
    exact one_smul ℂ _
  · rw [adjoint_refEmbed_comp_refEmbed, h11]
    exact one_smul ℂ _
  · rw [adjoint_refEmbed_comp_refEmbed, h01]
    exact zero_smul ℂ (ContinuousLinearMap.id ℂ (E ⊗[ℂ] R))
  · have : CompleteSpace R := FiniteDimensional.complete ℂ R
    have h := sum_tmulRight_comp_adjoint (E := R) c
    rw [Fin.sum_univ_two] at h
    unfold refEmbed
    rw [ContinuousLinearMap.adjoint_lTensor, ContinuousLinearMap.adjoint_lTensor,
      ← ContinuousLinearMap.lTensor_comp, ← ContinuousLinearMap.lTensor_comp,
      ← ContinuousLinearMap.lTensor_add, h, ContinuousLinearMap.lTensor_id]

theorem refEmbed_conj_block (s s' : S) (r r' : R) (A : E →L[ℂ] E) :
    refEmbed E R s ∘L (tmulRight E r ∘L A ∘L adj (tmulRight E r')) ∘L adj (refEmbed E R s') =
      tmulRight E (r ⊗ₜ[ℂ] s) ∘L A ∘L adj (tmulRight E (r' ⊗ₜ[ℂ] s')) := by
  rw [← refEmbed_comp_tmulRight, ← refEmbed_comp_tmulRight, ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]

/-- The ampliation by `R ⊗ S` of an operator that sits in one block of `S` is the ampliation by `R`
in the same block. -/
theorem ampl_lift (Ψ : SuperOp E F) (s s' : S) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Ψ (R ⊗[ℂ] S) (refEmbed E R s ∘L X ∘L adj (refEmbed E R s')) =
      refEmbed F R s ∘L ampl Ψ R X ∘L adj (refEmbed F R s') := by
  set b := stdOrthonormalBasis ℂ R with hb
  have hX : refEmbed E R s ∘L X ∘L adj (refEmbed E R s') = ∑ i, ∑ j,
      tmulRight E (b i ⊗ₜ[ℂ] s) ∘L (adj (tmulRight E (b i)) ∘L X ∘L tmulRight E (b j)) ∘L
        adj (tmulRight E (b j ⊗ₜ[ℂ] s')) := by
    conv_lhs => rw [eq_sum_blocks b X]
    simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact refEmbed_conj_block s s' (b i) (b j) _
  rw [hX]
  simp only [ampl_sum, ampl_elem]
  unfold ampl
  simp only [← hb, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (refEmbed_conj_block s s' (b i) (b j) _).symm

end Lift

/-! ### From density operators to all operators -/

section Main

variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]

/-- A bound on densities gives the bound `‖(Ψ ⊗ id)(P)‖₁ ≤ δ Tr P` on positive operators. -/
theorem traceNorm_ampl_le_of_isPositive {Ψ : SuperOp E F} {δ : ℝ}
    (h : ∀ w : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R), IsDensity w → traceNorm (ampl Ψ R w) ≤ δ)
    {P : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)} (hP : P.IsPositive) :
    traceNorm (ampl Ψ R P) ≤ δ * (tr P).re := by
  by_cases h0 : (tr P).re = 0
  · have hP0 := eq_zero_of_isPositive_of_tr_re_eq_zero hP h0
    rw [h0, mul_zero, hP0, ampl_zero, traceNorm_zero]
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (tr P).re := ⟨_, rfl⟩
    have hpos : 0 < c := by
      rw [hc]
      exact lt_of_le_of_ne (tr_re_nonneg_of_isPositive hP) (Ne.symm h0)
    have htr : tr P = (c : ℂ) := by
      rw [hc]
      exact tr_eq_re_of_isPositive hP
    have hw : IsDensity (((c⁻¹ : ℝ) : ℂ) • P) := by
      refine ⟨hP.smul_of_nonneg (Complex.zero_le_real.mpr (inv_pos.mpr hpos).le), ?_⟩
      rw [cf_tr_smul, htr, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    have h1 := h _ hw
    rw [ampl_smul, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hpos).le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel_left₀ hpos.ne'] at h2
    rw [← hc, mul_comm]
    exact h2

/-- A bound on densities gives the bound `‖(Ψ ⊗ id)(X)‖₁ ≤ δ ‖X‖₁` on self-adjoint operators. -/
theorem traceNorm_ampl_le_of_isSelfAdjoint {Ψ : SuperOp E F} {δ : ℝ}
    (h : ∀ w : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R), IsDensity w → traceNorm (ampl Ψ R w) ≤ δ)
    {X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)} (hX : IsSelfAdjoint X) :
    traceNorm (ampl Ψ R X) ≤ δ * traceNorm X := by
  obtain ⟨Xp, Xm, hp, hm, rfl, hnorm⟩ := exists_pos_parts hX
  rw [ampl_sub, hnorm, mul_add]
  exact (traceNorm_sub_le _ _).trans
    (add_le_add (traceNorm_ampl_le_of_isPositive h hp) (traceNorm_ampl_le_of_isPositive h hm))

end Main

/-- **Hermitianization.** If `Ψ` commutes with adjoints and `‖(Ψ ⊗ id_R)(w)‖₁ ≤ δ` for every
finite-dimensional reference space `R` and every density operator `w` on `E ⊗ R`, then the diamond
norm of `Ψ` is at most `δ`. -/
theorem diamondLe_of_forall_isDensity {Ψ : SuperOp E F}
    (hΨ : ∀ X : E →L[ℂ] E, Ψ (adj X) = adj (Ψ X)) {δ : ℝ}
    (h : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (w : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)), IsDensity w → traceNorm (ampl Ψ R w) ≤ δ) :
    DiamondLe Ψ δ := by
  intro R _ _ _ X
  obtain ⟨e00, e11, e01, esum⟩ :=
    refEmbed_block (E := E) (R := R) (EuclideanSpace.basisFun (Fin 2) ℂ)
  obtain ⟨f00, f11, f01, fsum⟩ :=
    refEmbed_block (E := F) (R := R) (EuclideanSpace.basisFun (Fin 2) ℂ)
  have h1 := traceNorm_ampl_le_of_isSelfAdjoint (h (R ⊗[ℂ] EuclideanSpace ℂ (Fin 2)))
    (offDiag_isSelfAdjoint (refEmbed E R (EuclideanSpace.basisFun (Fin 2) ℂ 0))
      (refEmbed E R (EuclideanSpace.basisFun (Fin 2) ℂ 1)) X)
  have h2 : ampl Ψ (R ⊗[ℂ] EuclideanSpace ℂ (Fin 2))
      (offDiag (refEmbed E R (EuclideanSpace.basisFun (Fin 2) ℂ 0))
        (refEmbed E R (EuclideanSpace.basisFun (Fin 2) ℂ 1)) X) =
      offDiag (refEmbed F R (EuclideanSpace.basisFun (Fin 2) ℂ 0))
        (refEmbed F R (EuclideanSpace.basisFun (Fin 2) ℂ 1)) (ampl Ψ R X) := by
    unfold offDiag
    rw [ampl_add, ampl_lift, ampl_lift, ampl_adjoint_of hΨ]
  have h3 := two_mul_traceNorm_le_offDiag f00 f11 f01 fsum (ampl Ψ R X)
  have h4 : traceNorm (offDiag (refEmbed E R (EuclideanSpace.basisFun (Fin 2) ℂ 0))
      (refEmbed E R (EuclideanSpace.basisFun (Fin 2) ℂ 1)) X) = 2 * traceNorm X :=
    le_antisymm
      (traceNorm_offDiag_le (norm_le_one_of_adjoint_comp_self e00)
        (norm_le_one_of_adjoint_comp_self e11) X)
      (two_mul_traceNorm_le_offDiag e00 e11 e01 esum X)
  rw [h2, h4] at h1
  have h5 : δ * (2 * traceNorm X) = 2 * (δ * traceNorm X) := by ring
  linarith

/-- The Hermitianization step, with the adjoint written as `star`. -/
theorem lemma_4_2_hermitianization_proof (Ψ : SuperOp E F)
    (hΨ : ∀ X : E →L[ℂ] E, Ψ (star X) = star (Ψ X)) (δ : ℝ)
    (hstates : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (ω : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)), IsDensity ω → traceNorm (ampl Ψ R ω) ≤ δ) :
    DiamondLe Ψ δ :=
  diamondLe_of_forall_isDensity (fun X => hΨ X) hstates

end PassiveMemory
