-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Unitary
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Separation of codewords and the mixing-time lower bound

If a decoder, contractive in trace norm, recovers every encoded state up to an error `δ` in diamond
norm for all times `0 ≤ t ≤ T`, then two orthogonal codewords stay at trace distance at least
`2 (1 - δ)` up to time `T`. Consequently no state `σ` is reached to accuracy `ε < (1 - δ)/2` before
time `T`, in trace norm, and hence in diamond norm.

The argument uses these facts about the trace norm `‖X‖₁ = sup { |Tr(A X)| : ‖A‖ ≤ 1 }`:

* it is subadditive and symmetric, and equals one on density operators;
* conjugation `X ↦ u X u†` by an isometry `u` preserves it;
* the ampliation by the one-dimensional reference space `ℂ` is the conjugation of the superoperator
  by the isometry `e ↦ e ⊗ b` (`b` the unit basis vector of `ℂ`), so a diamond-norm bound gives the
  plain bound `‖Ψ(X)‖₁ ≤ δ ‖X‖₁`;
* for orthonormal `x`, `y`, testing against the reflection `2 |x⟩⟨x| - 1` gives
  `‖ |x⟩⟨x| - |y⟩⟨y| ‖₁ ≥ 2`.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace TensorProduct
open InnerProductSpace

/-! ### The trace norm -/

section TraceNorm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

/-- The numbers `|Tr(A X)|`, `‖A‖ ≤ 1`, are bounded above. -/
theorem h7_bdd (X : F →L[ℂ] F) :
    BddAbove {x : ℝ | ∃ A : F →L[ℂ] F, ‖A‖ ≤ 1 ∧ ‖tr (A * X)‖ = x} := by
  set φ := LinearMap.toContinuousLinearMap
    (LinearMap.trace ℂ F ∘ₗ ContinuousLinearMap.coeLM ℂ) with hφ
  refine ⟨‖φ‖ * ‖X‖, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  have h1 : ‖tr (A * X)‖ ≤ ‖φ‖ * ‖A * X‖ := φ.le_opNorm (A * X)
  calc ‖tr (A * X)‖ ≤ ‖φ‖ * ‖A * X‖ := h1
    _ ≤ ‖φ‖ * (‖A‖ * ‖X‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖φ‖ * (1 * ‖X‖) := by gcongr
    _ = ‖φ‖ * ‖X‖ := by rw [one_mul]

theorem h7_le_traceNorm (X A : F →L[ℂ] F) (hA : ‖A‖ ≤ 1) : ‖tr (A * X)‖ ≤ traceNorm X :=
  le_csSup (h7_bdd X) ⟨A, hA, rfl⟩

omit [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem h7_traceNorm_le (X : F →L[ℂ] F) {c : ℝ}
    (h : ∀ A : F →L[ℂ] F, ‖A‖ ≤ 1 → ‖tr (A * X)‖ ≤ c) : traceNorm X ≤ c :=
  csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem h7_traceNorm_add (X Y : F →L[ℂ] F) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y :=
  h7_traceNorm_le _ fun A hA => by
    rw [mul_add, un_tr_add]
    exact (norm_add_le _ _).trans (add_le_add (h7_le_traceNorm X A hA) (h7_le_traceNorm Y A hA))

theorem h7_traceNorm_sub_le (X Y : F →L[ℂ] F) : traceNorm (X - Y) ≤ traceNorm (Y - X) :=
  h7_traceNorm_le _ fun A hA => by
    have h := h7_le_traceNorm (Y - X) (-A) (by rwa [norm_neg])
    rwa [show -A * (Y - X) = A * (X - Y) by noncomm_ring] at h

theorem h7_traceNorm_sub_comm (X Y : F →L[ℂ] F) : traceNorm (X - Y) = traceNorm (Y - X) :=
  le_antisymm (h7_traceNorm_sub_le X Y) (h7_traceNorm_sub_le Y X)

/-- The trace norm of a density operator is one. -/
theorem h7_traceNorm_density (ρ : F →L[ℂ] F) (hρ : IsDensity ρ) : traceNorm ρ = 1 := by
  refine le_antisymm (h7_traceNorm_le ρ fun A hA => (un_norm_tr_mul_le A ρ hρ).trans hA) ?_
  have h := h7_le_traceNorm ρ 1
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp)
  rw [one_mul, hρ.2] at h
  simpa using h

end TraceNorm

/-! ### Conjugation by an isometry -/

section Conjugation

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

omit [CompleteSpace F] [CompleteSpace G] in
theorem h7_tr_conj (A : G →L[ℂ] G) (u : F →L[ℂ] G) (Z : F →L[ℂ] F) (v : G →L[ℂ] F) :
    tr (A * (u ∘L Z ∘L v)) = tr ((v ∘L A ∘L u) * Z) := by
  unfold tr
  have h := LinearMap.trace_comp_comm' (R := ℂ) (v : G →ₗ[ℂ] F)
    ((A : G →ₗ[ℂ] G) ∘ₗ (u : F →ₗ[ℂ] G) ∘ₗ (Z : F →ₗ[ℂ] F))
  simp only [ContinuousLinearMap.mul_def, LinearMap.comp_assoc] at h ⊢
  exact h

omit [CompleteSpace G] in
theorem h7_traceNorm_conj_le (u : F →L[ℂ] G) (v : G →L[ℂ] F) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (Z : F →L[ℂ] F) : traceNorm (u ∘L Z ∘L v) ≤ traceNorm Z :=
  h7_traceNorm_le _ fun A hA => by
    rw [h7_tr_conj]
    refine h7_le_traceNorm Z _ ?_
    calc ‖v ∘L A ∘L u‖ ≤ ‖v‖ * (‖A‖ * ‖u‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num

/-- Conjugation by an isometry `u` (`u† u = 1`) preserves the trace norm. -/
theorem h7_traceNorm_conj_eq (u : F →L[ℂ] G) (hu : ‖u‖ ≤ 1)
    (huu : ∀ w, ContinuousLinearMap.adjoint u (u w) = w) (Z : F →L[ℂ] F) :
    traceNorm (u ∘L Z ∘L ContinuousLinearMap.adjoint u) = traceNorm Z := by
  have hadj : ‖ContinuousLinearMap.adjoint u‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  refine le_antisymm (h7_traceNorm_conj_le u _ hu hadj Z) ?_
  have h := h7_traceNorm_conj_le (ContinuousLinearMap.adjoint u) u hadj hu
    (u ∘L Z ∘L ContinuousLinearMap.adjoint u)
  have hZ : ContinuousLinearMap.adjoint u ∘L (u ∘L Z ∘L ContinuousLinearMap.adjoint u) ∘L u = Z := by
    ext w
    simp [huu]
  rwa [hZ] at h

end Conjugation

/-! ### The one-dimensional reference space -/

section Reference

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

theorem h7_subsingleton : Subsingleton (Fin (Module.finrank ℂ ℂ)) := by
  rw [Module.finrank_self]
  infer_instance

omit [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem h7_tmulRight_apply (b : ℂ) (w : F) : tmulRight F b w = w ⊗ₜ[ℂ] b := rfl

omit [FiniteDimensional ℂ F] [CompleteSpace F] in
theorem h7_norm_tmulRight_le (b : ℂ) (hb : ‖b‖ = 1) : ‖tmulRight F b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [h7_tmulRight_apply, TensorProduct.norm_tmul, hb, one_mul, mul_one]

theorem h7_adjoint_tmulRight (b : ℂ) (hb : ‖b‖ = 1) (w : F) :
    ContinuousLinearMap.adjoint (tmulRight F b) (tmulRight F b w) = w := by
  refine ext_inner_left ℂ fun w' => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, h7_tmulRight_apply, h7_tmulRight_apply,
    TensorProduct.inner_tmul, inner_self_eq_norm_sq_to_K, hb]
  simp

/-- With the one-dimensional reference space, the ampliation of `Ψ` is `Ψ` conjugated by the
isometry `e ↦ e ⊗ b`. -/
theorem h7_ampl_conj (Ψ : SuperOp F G) (a : Fin (Module.finrank ℂ ℂ)) (X : F →L[ℂ] F) :
    ampl Ψ ℂ (tmulRight F (stdOrthonormalBasis ℂ ℂ a) ∘L X ∘L
        ContinuousLinearMap.adjoint (tmulRight F (stdOrthonormalBasis ℂ ℂ a))) =
      tmulRight G (stdOrthonormalBasis ℂ ℂ a) ∘L Ψ X ∘L
        ContinuousLinearMap.adjoint (tmulRight G (stdOrthonormalBasis ℂ ℂ a)) := by
  have := h7_subsingleton
  have hb := (stdOrthonormalBasis ℂ ℂ).norm_eq_one a
  unfold ampl
  rw [Fintype.sum_subsingleton _ a, Fintype.sum_subsingleton _ a]
  have hX : ContinuousLinearMap.adjoint (tmulRight F (stdOrthonormalBasis ℂ ℂ a)) ∘L
      (tmulRight F (stdOrthonormalBasis ℂ ℂ a) ∘L X ∘L
        ContinuousLinearMap.adjoint (tmulRight F (stdOrthonormalBasis ℂ ℂ a))) ∘L
      tmulRight F (stdOrthonormalBasis ℂ ℂ a) = X := by
    ext w
    simp [h7_adjoint_tmulRight _ hb]
  rw [hX]

/-- A diamond-norm bound gives the plain trace-norm bound `‖Ψ(X)‖₁ ≤ δ ‖X‖₁`. -/
theorem h7_traceNorm_le_of_diamondLe (Ψ : SuperOp F G) (δ : ℝ) (h : DiamondLe Ψ δ)
    (X : F →L[ℂ] F) : traceNorm (Ψ X) ≤ δ * traceNorm X := by
  have a : Fin (Module.finrank ℂ ℂ) := ⟨0, by rw [Module.finrank_self]; exact Nat.one_pos⟩
  have hb := (stdOrthonormalBasis ℂ ℂ).norm_eq_one a
  have hX := h ℂ (tmulRight F (stdOrthonormalBasis ℂ ℂ a) ∘L X ∘L
    ContinuousLinearMap.adjoint (tmulRight F (stdOrthonormalBasis ℂ ℂ a)))
  rw [h7_ampl_conj, h7_traceNorm_conj_eq _ (h7_norm_tmulRight_le _ hb) (h7_adjoint_tmulRight _ hb),
    h7_traceNorm_conj_eq _ (h7_norm_tmulRight_le _ hb) (h7_adjoint_tmulRight _ hb)] at hX
  exact hX

end Reference

/-! ### Pure states -/

section Pure

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- `Tr(A |v⟩⟨v|) = ⟨v, A v⟩`. -/
theorem h7_tr_mul_rankOne (A : F →L[ℂ] F) (v : F) :
    tr (A * (innerSL ℂ v).smulRight v) = ⟪v, A v⟫_ℂ := by
  rw [← rankOne_def, ContinuousLinearMap.mul_def, comp_rankOne]
  unfold tr
  rw [toLinearMap_rankOne, LinearMap.trace_smulRight]
  rfl

omit [CompleteSpace F] in
theorem h7_density_rankOne (v : F) (hv : ‖v‖ = 1) : IsDensity ((innerSL ℂ v).smulRight v) := by
  refine ⟨isPositive_rankOne_self v, ?_⟩
  have h := h7_tr_mul_rankOne 1 v
  rw [one_mul] at h
  rw [h]
  simp [inner_self_eq_norm_sq_to_K, hv]

omit [FiniteDimensional ℂ F] [CompleteSpace F] in
/-- The reflection `2 |x⟩⟨x| - 1` has norm at most one. -/
theorem h7_norm_reflection_le (x : F) (hx : ‖x‖ = 1) :
    ‖(2 : ℂ) • (innerSL ℂ x).smulRight x - 1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  set c := ⟪x, v⟫_ℂ with hc
  have happ : ((2 : ℂ) • (innerSL ℂ x).smulRight x - 1) v = ((2 : ℂ) * c) • x - v := by
    simp [ContinuousLinearMap.smulRight_apply, smul_smul, hc]
  have h1 : ‖((2 : ℂ) * c) • x‖ ^ 2 = 4 * ‖c‖ ^ 2 := by
    rw [norm_smul, hx, mul_one, norm_mul]
    norm_num
    ring
  have h2 : RCLike.re ⟪((2 : ℂ) * c) • x, v⟫_ℂ = 2 * ‖c‖ ^ 2 := by
    rw [inner_smul_left, ← hc]
    have hcc : (starRingEnd ℂ) (2 * c) * c = ((2 * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, mul_assoc, Complex.conj_mul', map_ofNat]
      push_cast
      ring
    rw [hcc, RCLike.re_to_complex, Complex.ofReal_re]
  have hsq : ‖((2 : ℂ) * c) • x - v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, h1, h2]
    ring
  rw [happ, one_mul]
  nlinarith [norm_nonneg (((2 : ℂ) * c) • x - v), norm_nonneg v]

/-- Orthonormal pure states are at trace distance two. -/
theorem h7_two_le_traceNorm (x y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    2 ≤ traceNorm ((innerSL ℂ x).smulRight x - (innerSL ℂ y).smulRight y) := by
  have h := h7_le_traceNorm ((innerSL ℂ x).smulRight x - (innerSL ℂ y).smulRight y) _
    (h7_norm_reflection_le x hx)
  have htr : tr (((2 : ℂ) • (innerSL ℂ x).smulRight x - 1) *
      ((innerSL ℂ x).smulRight x - (innerSL ℂ y).smulRight y)) = 2 := by
    rw [mul_sub, un_tr_sub, h7_tr_mul_rankOne, h7_tr_mul_rankOne]
    simp [ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_sub_right, hxy,
      inner_self_eq_norm_sq_to_K, hx, hy]
  rw [htr] at h
  simpa using h

end Pure

/-! ### Separation of codewords and mixing times -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem h7_replaceChan_apply (σ ρ : E →L[ℂ] E) : replaceChan σ ρ = tr ρ • σ := rfl

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
/-- The evolved codewords stay separated while the memory stores. -/
theorem h7_separation {Lg : Type} [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg]
    [FiniteDimensional ℂ Lg] [CompleteSpace Lg] (Φt : SuperOp E E) (DecL : SuperOp E Lg)
    (Enc : SuperOp Lg E) (hcontr : ∀ Y : E →L[ℂ] E, traceNorm (DecL Y) ≤ traceNorm Y) (δ : ℝ)
    (hstore : DiamondLe (DecL ∘ₗ Φt ∘ₗ Enc - LinearMap.id) δ)
    (x y : Lg) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    2 * (1 - δ) ≤
      traceNorm (Φt (Enc ((innerSL ℂ x).smulRight x)) - Φt (Enc ((innerSL ℂ y).smulRight y))) := by
  set τx := (innerSL ℂ x).smulRight x with hτx
  set τy := (innerSL ℂ y).smulRight y with hτy
  have hΨ : ∀ τ : Lg →L[ℂ] Lg, IsDensity τ → traceNorm (DecL (Φt (Enc τ)) - τ) ≤ δ := by
    intro τ hτ
    have h := h7_traceNorm_le_of_diamondLe _ δ hstore τ
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    rwa [h7_traceNorm_density τ hτ, mul_one] at h
  have h1 := hΨ τx (h7_density_rankOne x hx)
  have h2 := hΨ τy (h7_density_rankOne y hy)
  have h3 := hcontr (Φt (Enc τx) - Φt (Enc τy))
  have h4 := h7_two_le_traceNorm x y hx hy hxy
  have hsplit : τx - τy = (τx - DecL (Φt (Enc τx)) + DecL (Φt (Enc τx) - Φt (Enc τy))) +
      (DecL (Φt (Enc τy)) - τy) := by
    rw [map_sub]
    abel
  have h5 := h7_traceNorm_add (τx - DecL (Φt (Enc τx)) + DecL (Φt (Enc τx) - Φt (Enc τy)))
    (DecL (Φt (Enc τy)) - τy)
  have h6 := h7_traceNorm_add (τx - DecL (Φt (Enc τx))) (DecL (Φt (Enc τx) - Φt (Enc τy)))
  rw [← hsplit] at h5
  rw [h7_traceNorm_sub_comm τx (DecL (Φt (Enc τx)))] at h6
  linarith

/-- No state is reached to accuracy `ε < (1 - δ)/2` before time `T`. -/
theorem h7_tmixTr_ge (Φ : ℝ → SuperOp E E) (T δ : ℝ) (ρx ρy : E →L[ℂ] E)
    (hsep : ∀ t, 0 ≤ t → t ≤ T → 2 * (1 - δ) ≤ traceNorm (Φ t ρx - Φ t ρy))
    (hρx : IsDensity ρx) (hρy : IsDensity ρy) (σ : E →L[ℂ] E) (εm : ℝ)
    (hε : εm < (1 - δ) / 2) : ENNReal.ofReal T ≤ tmixTr Φ σ εm := by
  refine le_sInf ?_
  rintro _ ⟨t, ht0, rfl, hall⟩
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun htT => ?_)
  have h1 := hall ρx hρx
  have h2 := hall ρy hρy
  have h3 := hsep t ht0 htT.le
  have h4 := h7_traceNorm_add (Φ t ρx - σ) (σ - Φ t ρy)
  rw [sub_add_sub_cancel, h7_traceNorm_sub_comm σ (Φ t ρy)] at h4
  linarith

/-- The diamond-norm mixing time is at least the trace-norm mixing time. -/
theorem h7_tmixTr_le_tmixDiamond (Φ : ℝ → SuperOp E E) (σ : E →L[ℂ] E) (εm : ℝ) :
    tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm := by
  refine sInf_le_sInf ?_
  rintro _ ⟨t, ht0, rfl, hD⟩
  refine ⟨t, ht0, rfl, fun ρ hρ => ?_⟩
  have h := h7_traceNorm_le_of_diamondLe _ _ hD ρ
  rw [h7_traceNorm_density ρ hρ, mul_one, LinearMap.sub_apply, h7_replaceChan_apply, hρ.2,
    one_smul] at h
  linarith

theorem thm_1_3_ii_proof {Lg : Type} [NormedAddCommGroup Lg] [InnerProductSpace ℂ Lg]
    [FiniteDimensional ℂ Lg] [CompleteSpace Lg] (Φ : ℝ → SuperOp E E) (DecL : SuperOp E Lg)
    (Enc : SuperOp Lg E) (hcontr : ∀ Y : E →L[ℂ] E, traceNorm (DecL Y) ≤ traceNorm Y)
    (hEnc : ∀ τ : Lg →L[ℂ] Lg, IsDensity τ → IsDensity (Enc τ)) (δ T : ℝ) (hT : 0 ≤ T)
    (hstore : ∀ t, 0 ≤ t → t ≤ T → DiamondLe (DecL ∘ₗ Φ t ∘ₗ Enc - LinearMap.id) δ)
    (x y : Lg) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0) :
    (∀ t, 0 ≤ t → t ≤ T → 2 * (1 - δ) ≤
        traceNorm (Φ t (Enc ((innerSL ℂ x).smulRight x)) - Φ t (Enc ((innerSL ℂ y).smulRight y)))) ∧
      ∀ (σ : E →L[ℂ] E) (εm : ℝ), εm < (1 - δ) / 2 →
        ENNReal.ofReal T ≤ tmixTr Φ σ εm ∧ tmixTr Φ σ εm ≤ tmixDiamond Φ σ εm := by
  -- the hypothesis `0 ≤ T` is not needed: for `T < 0` the bound `ofReal T = 0` is trivial
  have _hT : 0 ≤ T := hT
  have hsep : ∀ t, 0 ≤ t → t ≤ T → 2 * (1 - δ) ≤
      traceNorm (Φ t (Enc ((innerSL ℂ x).smulRight x)) - Φ t (Enc ((innerSL ℂ y).smulRight y))) :=
    fun t ht0 htT => h7_separation (Φ t) DecL Enc hcontr δ (hstore t ht0 htT) x y hx hy hxy
  refine ⟨hsep, fun σ εm hε => ⟨?_, h7_tmixTr_le_tmixDiamond Φ σ εm⟩⟩
  exact h7_tmixTr_ge Φ T δ _ _ hsep (hEnc _ (h7_density_rankOne x hx))
    (hEnc _ (h7_density_rankOne y hy)) σ εm hε

end PassiveMemory
