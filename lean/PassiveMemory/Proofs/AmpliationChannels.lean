-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.Ampliation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Channels, densities and self-adjoint operators under ampliation

A completely positive superoperator maps positive operators to positive operators and commutes with
adjoints. A channel maps density operators to density operators, and so does each of its
ampliations. Superoperators and their ampliations commute with interval integrals.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace

local notation "adj" => ContinuousLinearMap.adjoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

/-! ### Traces of blocks -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The trace is additive over finite sums. -/
theorem ac_tr_sum {ι : Type*} (s : Finset ι) (X : ι → E →L[ℂ] E) :
    tr (∑ i ∈ s, X i) = ∑ i ∈ s, tr (X i) := by
  simp [tr]

/-- `Tr((I ⊗ |r⟩) M (I ⊗ ⟨s|)) = ⟨s, r⟩ Tr M`. -/
theorem ac_tr_block {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (r s : R) (M : E →L[ℂ] E) :
    tr (tmulRight E r ∘L M ∘L adj (tmulRight E s)) = ⟪s, r⟫_ℂ * tr M := by
  rw [tr_comp_comm, ContinuousLinearMap.comp_assoc, adjoint_tmulRight_comp_tmulRight,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, cf_tr_smul]

/-- `Tr(Z (I ⊗ |r⟩) M (I ⊗ ⟨s|)) = Tr((I ⊗ ⟨s|) Z (I ⊗ |r⟩) M)`. -/
theorem ac_tr_mul_block {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
    [FiniteDimensional ℂ R] (Z : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (r s : R) (M : E →L[ℂ] E) :
    tr (Z * (tmulRight E r ∘L M ∘L adj (tmulRight E s))) =
      tr ((adj (tmulRight E s) ∘L Z ∘L tmulRight E r) * M) := by
  have h := tr_comp_comm (Z ∘L tmulRight E r ∘L M) (adj (tmulRight E s))
  simp only [ContinuousLinearMap.comp_assoc] at h
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h

/-- `Tr(Z (Φ ⊗ id)(Y))` is the sum over blocks `a, b` of
`Tr((I ⊗ ⟨b|) Z (I ⊗ |a⟩) Φ((I ⊗ ⟨a|) Y (I ⊗ |b⟩)))`. -/
theorem ac_tr_mul_ampl (Φ : SuperOp E F) {R : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] (Z : (F ⊗[ℂ] R) →L[ℂ] (F ⊗[ℂ] R))
    (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    tr (Z * ampl Φ R Y) = ∑ a, ∑ b,
      tr ((adj (tmulRight F (stdOrthonormalBasis ℂ R b)) ∘L Z ∘L
          tmulRight F (stdOrthonormalBasis ℂ R a)) *
        Φ (adj (tmulRight E (stdOrthonormalBasis ℂ R a)) ∘L Y ∘L
          tmulRight E (stdOrthonormalBasis ℂ R b))) := by
  simp only [ampl, Finset.mul_sum, ac_tr_sum, ac_tr_mul_block]

/-! ### Positivity -/

/-- A completely positive superoperator maps positive operators to positive operators. -/
theorem IsCP.map_isPositive {Φ : SuperOp E F} (hΦ : IsCP Φ) {X : E →L[ℂ] E}
    (hX : X.IsPositive) : (Φ X).IsPositive := by
  have hY := hΦ ℂ _ (hX.conj_adjoint (tmulRight E (1 : ℂ)))
  rw [ampl_elem] at hY
  have hid : adj (tmulRight F (1 : ℂ)) ∘L tmulRight F (1 : ℂ) = ContinuousLinearMap.id ℂ F := by
    rw [adjoint_tmulRight_comp_tmulRight]
    simp
  have heq : adj (tmulRight F (1 : ℂ)) ∘L
      (tmulRight F (1 : ℂ) ∘L Φ X ∘L adj (tmulRight F (1 : ℂ))) ∘L tmulRight F (1 : ℂ) = Φ X := by
    calc _ = (adj (tmulRight F (1 : ℂ)) ∘L tmulRight F (1 : ℂ)) ∘L Φ X ∘L
          (adj (tmulRight F (1 : ℂ)) ∘L tmulRight F (1 : ℂ)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = Φ X := by
          rw [hid, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  simpa only [heq] using hY.adjoint_conj (tmulRight F (1 : ℂ))

/-- The ampliation of a trace-preserving superoperator preserves the trace. -/
theorem IsTP.tr_ampl {Φ : SuperOp E F} (hΦ : IsTP Φ) {R : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    tr (ampl Φ R Y) = tr Y := by
  have htp : ∀ X, tr (Φ X) = tr X := hΦ
  conv_rhs => rw [eq_sum_blocks (stdOrthonormalBasis ℂ R) Y]
  simp only [ampl, ac_tr_sum, ac_tr_block, htp]

/-- A channel maps density operators to density operators. -/
theorem IsChannel.map_isDensity {Φ : SuperOp E F} (hΦ : IsChannel Φ) {ρ : E →L[ℂ] E}
    (hρ : IsDensity ρ) : IsDensity (Φ ρ) :=
  ⟨hΦ.1.map_isPositive hρ.1, (hΦ.2 ρ).trans hρ.2⟩

/-- Each ampliation of a channel maps density operators to density operators. -/
theorem IsChannel.ampl_isDensity {Φ : SuperOp E F} (hΦ : IsChannel Φ) {R : Type}
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    {w : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)} (hw : IsDensity w) : IsDensity (ampl Φ R w) :=
  ⟨hΦ.1 R w hw.1, (hΦ.2.tr_ampl w).trans hw.2⟩

/-! ### Adjoints -/

/-- A completely positive superoperator maps self-adjoint operators to self-adjoint operators,
since a self-adjoint operator is a difference of two positive operators. -/
theorem ac_isSelfAdjoint_map {Φ : SuperOp E F} (hΦ : IsCP Φ) {X : E →L[ℂ] E}
    (hX : IsSelfAdjoint X) : IsSelfAdjoint (Φ X) := by
  obtain ⟨Xp, Xm, hp, hm, rfl, -⟩ := exists_pos_parts hX
  rw [map_sub]
  exact (hΦ.map_isPositive hp).isSelfAdjoint.sub (hΦ.map_isPositive hm).isSelfAdjoint

/-- A completely positive superoperator commutes with adjoints. -/
theorem IsCP.map_adjoint {Φ : SuperOp E F} (hΦ : IsCP Φ) (X : E →L[ℂ] E) :
    Φ (adj X) = adj (Φ X) := by
  obtain ⟨H, K, hH, hK, rfl⟩ : ∃ H K : E →L[ℂ] E, IsSelfAdjoint H ∧ IsSelfAdjoint K ∧
      X = H + Complex.I • K :=
    ⟨realPart X, imaginaryPart X, (realPart X).prop, (imaginaryPart X).prop,
      (realPart_add_I_smul_imaginaryPart X).symm⟩
  have hH' := ac_isSelfAdjoint_map hΦ hH
  have hK' := ac_isSelfAdjoint_map hΦ hK
  simp only [map_add, map_smul, map_smulₛₗ, hH.adjoint_eq, hK.adjoint_eq,
    hH'.adjoint_eq, hK'.adjoint_eq]

/-- A completely positive superoperator maps self-adjoint operators to self-adjoint operators. -/
theorem IsCP.isSelfAdjoint_map {Φ : SuperOp E F} (hΦ : IsCP Φ) {X : E →L[ℂ] E}
    (hX : IsSelfAdjoint X) : IsSelfAdjoint (Φ X) :=
  ac_isSelfAdjoint_map hΦ hX

/-- Each ampliation of a completely positive superoperator commutes with adjoints. -/
theorem IsCP.ampl_adjoint {Φ : SuperOp E F} (hΦ : IsCP Φ) {R : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl Φ R (adj Y) = adj (ampl Φ R Y) := by
  simp only [ampl, map_sum, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ← hΦ.map_adjoint, ContinuousLinearMap.comp_assoc]
  exact Finset.sum_comm

/-- Each ampliation of a completely positive superoperator maps self-adjoint operators to
self-adjoint operators. -/
theorem IsCP.ampl_isSelfAdjoint {Φ : SuperOp E F} (hΦ : IsCP Φ) {R : Type*}
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    {Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)} (hY : IsSelfAdjoint Y) : IsSelfAdjoint (ampl Φ R Y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← hΦ.ampl_adjoint, hY.adjoint_eq]

/-! ### Interval integrals -/

omit [FiniteDimensional ℂ F] in
/-- A superoperator commutes with interval integrals. -/
theorem superOp_intervalIntegral (Φ : SuperOp E F) {Y : ℝ → E →L[ℂ] E} {a b : ℝ}
    (hY : IntervalIntegrable Y MeasureTheory.volume a b) :
    Φ (∫ t in a..b, Y t) = ∫ t in a..b, Φ (Y t) :=
  ((LinearMap.toContinuousLinearMap Φ).intervalIntegral_comp_comm hY).symm

/-- For a fixed operator `C`, the functional `B ↦ Tr(C B)` preserves interval integrability and
commutes with interval integrals. -/
theorem ac_tr_mul_intervalIntegral (C : E →L[ℂ] E) {f : ℝ → E →L[ℂ] E} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    IntervalIntegrable (fun s => tr (C * f s)) MeasureTheory.volume a b ∧
      tr (C * ∫ s in a..b, f s) = ∫ s in a..b, tr (C * f s) := by
  obtain ⟨L, hL⟩ : ∃ L : (E →L[ℂ] E) →L[ℂ] ℂ, ∀ B, L B = tr (C * B) :=
    ⟨LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℂ E) ∘ₗ (ContinuousLinearMap.coeLM ℂ) ∘ₗ (LinearMap.mulLeft ℂ C)),
      fun _ => rfl⟩
  simp only [← hL]
  exact ⟨⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩, (L.intervalIntegral_comp_comm hf).symm⟩

/-- A double finite sum of interval integrable scalar functions is interval integrable, and its
integral is the double sum of the integrals. -/
theorem ac_intervalIntegral_double_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ℝ}
    (g : ι → κ → ℝ → ℂ) (c : ι → κ → ℂ)
    (h : ∀ i j, IntervalIntegrable (g i j) MeasureTheory.volume a b ∧
      c i j = ∫ s in a..b, g i j s) :
    IntervalIntegrable (fun s => ∑ i, ∑ j, g i j s) MeasureTheory.volume a b ∧
      ∑ i, ∑ j, c i j = ∫ s in a..b, ∑ i, ∑ j, g i j s := by
  have hi : ∀ i, IntervalIntegrable (fun s => ∑ j, g i j s) MeasureTheory.volume a b := by
    intro i
    have := IntervalIntegrable.sum Finset.univ fun j (_ : j ∈ Finset.univ) => (h i j).1
    rwa [Finset.sum_fn] at this
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.sum Finset.univ fun i (_ : i ∈ Finset.univ) => hi i
    rwa [Finset.sum_fn] at this
  · rw [intervalIntegral.integral_finsetSum fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (h i j).1]
    exact Finset.sum_congr rfl fun j _ => (h i j).2

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The integral identity `Φ₁ X - Φ₀ X = ∫ Λ_s X ds`, tested by the trace against an operator
`C`. -/
theorem ac_tr_mul_sub_eq_integral (Φ₀ Φ₁ : SuperOp E F) (Λ : ℝ → SuperOp E F) {a b : ℝ}
    (hint : ∀ X : E →L[ℂ] E, IntervalIntegrable (fun s => Λ s X) MeasureTheory.volume a b)
    (heq : ∀ X : E →L[ℂ] E, Φ₁ X - Φ₀ X = ∫ s in a..b, Λ s X) (C : F →L[ℂ] F) (X : E →L[ℂ] E) :
    IntervalIntegrable (fun s => tr (C * Λ s X)) MeasureTheory.volume a b ∧
      tr (C * Φ₁ X) - tr (C * Φ₀ X) = ∫ s in a..b, tr (C * Λ s X) := by
  obtain ⟨h1, h2⟩ := ac_tr_mul_intervalIntegral C (hint X)
  exact ⟨h1, by rw [← cf_tr_sub, ← mul_sub, heq, h2]⟩

/-- An integral identity for a family of superoperators passes to the ampliations, tested against
any operator `Z`: if `Φ₁ X - Φ₀ X = ∫ Λ_s X ds` for every operator `X`, then
`Tr(Z (Φ₁ ⊗ id)(Y)) - Tr(Z (Φ₀ ⊗ id)(Y)) = ∫ Tr(Z (Λ_s ⊗ id)(Y)) ds`. -/
theorem tr_mul_ampl_sub_eq_integral (Φ₀ Φ₁ : SuperOp E F) (Λ : ℝ → SuperOp E F) {a b : ℝ}
    (hint : ∀ X : E →L[ℂ] E, IntervalIntegrable (fun s => Λ s X) MeasureTheory.volume a b)
    (heq : ∀ X : E →L[ℂ] E, Φ₁ X - Φ₀ X = ∫ s in a..b, Λ s X)
    {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (Z : (F ⊗[ℂ] R) →L[ℂ] (F ⊗[ℂ] R)) (Y : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    IntervalIntegrable (fun s => tr (Z * ampl (Λ s) R Y)) MeasureTheory.volume a b ∧
      tr (Z * ampl Φ₁ R Y) - tr (Z * ampl Φ₀ R Y) = ∫ s in a..b, tr (Z * ampl (Λ s) R Y) := by
  simp only [ac_tr_mul_ampl, ← Finset.sum_sub_distrib]
  exact ac_intervalIntegral_double_sum _ _ fun i j =>
    ac_tr_mul_sub_eq_integral Φ₀ Φ₁ Λ hint heq _ _

end PassiveMemory
