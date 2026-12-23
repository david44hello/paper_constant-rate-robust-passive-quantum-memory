-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.StabSectors
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The reachability decoder

The reachability decoder `𝒟_reach` and its Heisenberg picture `𝒟_reach†` are Kraus sums
`𝒟_reach(X) = Σ_c L_c† X L_c` and `𝒟_reach†(B) = Σ_c L_c B L_c†` over one finite family `L_c`:

* for a reachable syndrome `j`, the single operator `L_j = Π_j E_j Π₀`;
* for an unreachable pattern `l`, the operators `L_{l,a,b} = Π_l |a⟩⟨b| q`, with `|a⟩` the
  computational basis and `q` the positive square root of `τ₀`; they give
  `Σ_{a,b} L_{l,a,b} B L_{l,a,b}† = Tr(τ₀ B) Π_l` and `Σ_{a,b} L_{l,a,b}† X L_{l,a,b} = Tr(Π_l X) τ₀`.

The family satisfies `Σ_c L_c L_c† = Σ_j Π_j = 1`. From the Kraus form: the decoder is completely
positive and trace preserving, its trace dual is `𝒟_reach†`, and for every reference space `R` the
ampliation `D = (𝒟_reach† ⊗ id_R)(A)` equals `Σ_c (L_c ⊗ I) A (L_c ⊗ I)†`. Hence `‖D‖ ≤ ‖A‖` (a
Cauchy–Schwarz estimate on vectors), and `D` commutes with `H₀ ⊗ I`, since each `L_c` maps into a
single sector, on which `H₀` is a scalar. An operator on the code space is fixed: the zero syndrome
is corrected by the identity and every other term vanishes.
-/

@[expose] public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace
open ContinuousLinearMap InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Traces, sums and compositions -/

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem h10_tr_mul_comm (A B : E →L[ℂ] E) : tr (A * B) = tr (B * A) :=
  LinearMap.trace_mul_comm ℂ (A : E →ₗ[ℂ] E) (B : E →ₗ[ℂ] E)

theorem h10_tr_sum {ι : Type*} (s : Finset ι) (f : ι → E →L[ℂ] E) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  unfold tr
  rw [ContinuousLinearMap.toLinearMap_sum, map_sum]

theorem h10_tr_smul (c : ℂ) (A : E →L[ℂ] E) : tr (c • A) = c * tr A := by
  unfold tr
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

theorem h10_tr_zero : tr (0 : E →L[ℂ] E) = 0 := by
  unfold tr
  rw [ContinuousLinearMap.toLinearMap_zero, map_zero]

theorem h10_comp_sum {G H K : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {ι : Type*} (s : Finset ι) (g : H →L[ℂ] K) (f : ι → G →L[ℂ] H) :
    g ∘L (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘L f i := by
  ext v
  simp only [comp_apply, _root_.sum_apply, map_sum]

theorem h10_sum_comp {G H K : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] K) (g : G →L[ℂ] H) :
    (∑ i ∈ s, f i) ∘L g = ∑ i ∈ s, f i ∘L g := by
  ext v
  simp only [comp_apply, _root_.sum_apply]

end Basic

/-! ### The ampliation of a Kraus sum -/

section Ampl

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]
variable (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem h10_sandwich_apply' (L M : E →L[ℂ] F) (X : E →L[ℂ] E) :
    sandwich L M X = L ∘L X ∘L ContinuousLinearMap.adjoint M := rfl

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] in
theorem h10_tmulRight_apply (r : R) (e : E) : tmulRight E r e = e ⊗ₜ[ℂ] r := rfl

/-- `(I ⊗ ⟨r|)(e ⊗ s) = ⟨r, s⟩ e`. -/
theorem h10_adjoint_tmulRight_tmul (r : R) (e : E) (s : R) :
    ContinuousLinearMap.adjoint (tmulRight E r) (e ⊗ₜ[ℂ] s) = ⟪r, s⟫_ℂ • e := by
  refine ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, h10_tmulRight_apply, TensorProduct.inner_tmul,
    inner_smul_left, inner_conj_symm, mul_comm]

/-- The resolution of the identity `Σ_a (I ⊗ |a⟩)(I ⊗ ⟨a|) = 1` on `E ⊗ R`. -/
theorem h10_sum_tmulRight_apply {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ R)
    (w : E ⊗[ℂ] R) :
    ∑ a, tmulRight E (b a) (ContinuousLinearMap.adjoint (tmulRight E (b a)) w) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul e s =>
    simp only [h10_adjoint_tmulRight_tmul]
    calc ∑ a, tmulRight E (b a) (⟪b a, s⟫_ℂ • e) = ∑ a, e ⊗ₜ[ℂ] (⟪b a, s⟫_ℂ • b a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, h10_tmulRight_apply, TensorProduct.tmul_smul]
      _ = e ⊗ₜ[ℂ] ∑ a, ⟪b a, s⟫_ℂ • b a := (TensorProduct.tmul_sum _ _ _).symm
      _ = e ⊗ₜ[ℂ] s := by rw [b.sum_repr']
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ R] in
theorem h10_rTensor_comp_tmulRight (L : E →L[ℂ] F) (r : R) :
    L.rTensor R ∘L tmulRight E r = tmulRight F r ∘L L := by
  ext e
  simp only [comp_apply, h10_tmulRight_apply, rTensor_tmul]

/-- The ampliation of `X ↦ L X M†` is `Y ↦ (L ⊗ I) Y (M ⊗ I)†`. -/
theorem h10_ampl_sandwich (L M : E →L[ℂ] F) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (sandwich L M) R X =
      L.rTensor R ∘L X ∘L ContinuousLinearMap.adjoint (M.rTensor R) := by
  unfold ampl
  set b := stdOrthonormalBasis ℂ R
  have h2 : ∀ a, ContinuousLinearMap.adjoint M ∘L ContinuousLinearMap.adjoint (tmulRight F (b a)) =
      ContinuousLinearMap.adjoint (tmulRight E (b a)) ∘L
        ContinuousLinearMap.adjoint (M.rTensor R) := fun a => by
    rw [← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp,
      h10_rTensor_comp_tmulRight]
  have hterm : ∀ a c, tmulRight F (b a) ∘L
      sandwich L M (ContinuousLinearMap.adjoint (tmulRight E (b a)) ∘L X ∘L tmulRight E (b c)) ∘L
        ContinuousLinearMap.adjoint (tmulRight F (b c)) =
      L.rTensor R ∘L (tmulRight E (b a) ∘L (ContinuousLinearMap.adjoint (tmulRight E (b a)) ∘L
        (X ∘L (tmulRight E (b c) ∘L (ContinuousLinearMap.adjoint (tmulRight E (b c)) ∘L
          ContinuousLinearMap.adjoint (M.rTensor R)))))) := fun a c => by
    rw [h10_sandwich_apply']
    simp only [ContinuousLinearMap.comp_assoc]
    rw [h2, ← ContinuousLinearMap.comp_assoc (tmulRight F (b a)) L,
      ← h10_rTensor_comp_tmulRight R L (b a), ContinuousLinearMap.comp_assoc]
  simp only [hterm]
  ext v
  simp only [_root_.sum_apply, comp_apply]
  simp only [← map_sum, h10_sum_tmulRight_apply]

/-- The ampliation is additive in the superoperator. -/
theorem h10_ampl_sum {ι : Type*} (s : Finset ι) (Φ : ι → SuperOp E F)
    (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (∑ i ∈ s, Φ i) R X = ∑ i ∈ s, ampl (Φ i) R X := by
  simp only [ampl, LinearMap.sum_apply, h10_comp_sum, h10_sum_comp]
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

theorem h10_ampl_kraus {ι : Type*} [Fintype ι] (K : ι → E →L[ℂ] F)
    (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (∑ c, sandwich (K c) (K c)) R X =
      ∑ c, (K c).rTensor R ∘L X ∘L ContinuousLinearMap.adjoint ((K c).rTensor R) := by
  rw [h10_ampl_sum]
  simp only [h10_ampl_sandwich]

end Ampl

/-! ### Kraus sums -/

section Kraus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

theorem h10_sandwich_apply (L M X : E →L[ℂ] E) : sandwich L M X = L * X * star M := by
  rw [h10_sandwich_apply', mul_def, mul_def, star_eq_adjoint, ContinuousLinearMap.comp_assoc]

theorem h10_sandwich_zero : sandwich (0 : E →L[ℂ] E) 0 = 0 :=
  LinearMap.ext fun X => by rw [h10_sandwich_apply, zero_mul, zero_mul, LinearMap.zero_apply]

theorem h10_ampl_kraus_mul [FiniteDimensional ℂ E] (K : ι → E →L[ℂ] E) (R : Type*) [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (∑ c, sandwich (K c) (K c)) R X =
      ∑ c, (K c).rTensor R * X * star ((K c).rTensor R) := by
  rw [h10_ampl_kraus]
  simp only [mul_def, star_eq_adjoint, ContinuousLinearMap.comp_assoc]

/-- A Kraus sum is completely positive. -/
theorem h10_isCP_kraus [FiniteDimensional ℂ E] (K : ι → E →L[ℂ] E) : IsCP (∑ c, sandwich (K c) (K c)) := by
  unfold IsCP
  intro R _ _ _ X hX
  rw [h10_ampl_kraus]
  exact Finset.sum_induction _ (fun T : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R) => T.IsPositive) (fun _ _ ha hb => ha.add hb)
    isPositive_zero (fun c _ => hX.conj_adjoint _)

/-- The Kraus sum `X ↦ Σ_c L_c† X L_c` with `Σ_c L_c L_c† = 1` preserves the trace. -/
theorem h10_isTP_kraus (L : ι → E →L[ℂ] E) (hL : ∑ c, L c * star (L c) = 1) :
    IsTP (∑ c, sandwich (star (L c)) (star (L c))) := by
  unfold IsTP
  intro X
  rw [LinearMap.sum_apply, h10_tr_sum]
  simp only [h10_sandwich_apply, star_star]
  have h : ∀ c, tr (star (L c) * X * L c) = tr (L c * star (L c) * X) := fun c => by
    rw [h10_tr_mul_comm, ← mul_assoc]
  simp only [h]
  rw [← h10_tr_sum, ← Finset.sum_mul, hL, one_mul]

/-- The trace dual of `X ↦ Σ_c L_c† X L_c` is `B ↦ Σ_c L_c B L_c†`. -/
theorem h10_isTraceDual_kraus (L : ι → E →L[ℂ] E) :
    IsTraceDual (∑ c, sandwich (star (L c)) (star (L c))) (∑ c, sandwich (L c) (L c)) := by
  unfold IsTraceDual
  intro A B
  simp only [LinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul, h10_tr_sum, h10_sandwich_apply,
    star_star]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc tr (B * (star (L c) * A * L c)) = tr ((B * star (L c) * A) * L c) := by
        simp only [mul_assoc]
    _ = tr (L c * (B * star (L c) * A)) := h10_tr_mul_comm _ _
    _ = tr (L c * B * star (L c) * A) := by simp only [mul_assoc]

end Kraus

/-! ### The norm of a unital Kraus sum -/

section Norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

theorem h10_sum_norm_sq (M : ι → H →L[ℂ] H) (hM : ∑ c, M c * star (M c) = 1) (y : H) :
    ∑ c, ‖star (M c) y‖ ^ 2 = ‖y‖ ^ 2 := by
  calc ∑ c, ‖star (M c) y‖ ^ 2 = ∑ c, RCLike.re ⟪y, (M c * star (M c)) y⟫_ℂ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, ← star_eq_adjoint,
          inner_self_eq_norm_sq]
    _ = RCLike.re ⟪y, (∑ c, M c * star (M c)) y⟫_ℂ := by
        rw [_root_.sum_apply, inner_sum, map_sum]
    _ = ‖y‖ ^ 2 := by rw [hM, one_apply_eq_self, inner_self_eq_norm_sq]

/-- If `Σ_c M_c M_c† = 1`, then `‖Σ_c M_c A M_c†‖ ≤ ‖A‖`. -/
theorem h10_norm_kraus_le (M : ι → H →L[ℂ] H) (hM : ∑ c, M c * star (M c) = 1)
    (A : H →L[ℂ] H) : ‖∑ c, M c * A * star (M c)‖ ≤ ‖A‖ := by
  set T := ∑ c, M c * A * star (M c) with hT
  refine opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have hTx : T x = ∑ c, M c (A (star (M c) x)) := by
    rw [hT, _root_.sum_apply]
    rfl
  have hre : ‖T x‖ ^ 2 ≤ ∑ c, ‖star (M c) (T x)‖ * (‖A‖ * ‖star (M c) x‖) := by
    calc ‖T x‖ ^ 2 = RCLike.re ⟪T x, ∑ c, M c (A (star (M c) x))⟫_ℂ := by
          rw [← hTx, inner_self_eq_norm_sq]
      _ = ∑ c, RCLike.re ⟪star (M c) (T x), A (star (M c) x)⟫_ℂ := by
          rw [inner_sum, map_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ ≤ ∑ c, ‖star (M c) (T x)‖ * (‖A‖ * ‖star (M c) x‖) :=
          Finset.sum_le_sum fun c _ => (re_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _))
  have hcs : ∑ c, ‖star (M c) (T x)‖ * ‖star (M c) x‖ ≤ ‖T x‖ * ‖x‖ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => ‖star (M c) (T x)‖)
      (fun c => ‖star (M c) x‖)
    rw [h10_sum_norm_sq M hM, h10_sum_norm_sq M hM, ← mul_pow] at h
    exact (sq_le_sq₀ (Finset.sum_nonneg fun c _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h
  have h3 : ‖T x‖ * ‖T x‖ ≤ ‖A‖ * ‖x‖ * ‖T x‖ := by
    have h4 : ∑ c, ‖star (M c) (T x)‖ * (‖A‖ * ‖star (M c) x‖) =
        ‖A‖ * ∑ c, ‖star (M c) (T x)‖ * ‖star (M c) x‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [← sq]
    calc ‖T x‖ ^ 2 ≤ ‖A‖ * ∑ c, ‖star (M c) (T x)‖ * ‖star (M c) x‖ := h4 ▸ hre
      _ ≤ ‖A‖ * (‖T x‖ * ‖x‖) := mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
      _ = ‖A‖ * ‖x‖ * ‖T x‖ := by ring
  rcases (norm_nonneg (T x)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact le_of_mul_le_mul_right h3 h0

end Norm

/-! ### Ampliations of a unital Kraus sum -/

section Unital

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {ι : Type*} [Fintype ι]
variable (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι] [FiniteDimensional ℂ R] in
theorem h10_rTensor_sum (s : Finset ι) (f : ι → E →L[ℂ] E) :
    (∑ c ∈ s, f c).rTensor R = ∑ c ∈ s, (f c).rTensor R :=
  map_sum (AddMonoidHom.mk' (fun T : E →L[ℂ] E => T.rTensor R) (rTensor_add R)) f s

theorem h10_star_rTensor (T : E →L[ℂ] E) : star (T.rTensor R) = (star T).rTensor R := by
  have := FiniteDimensional.complete ℂ R
  rw [star_eq_adjoint, star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor]

theorem h10_ampl_norm_le (L : ι → E →L[ℂ] E) (hL : ∑ c, L c * star (L c) = 1)
    (A : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ‖ampl (∑ c, sandwich (L c) (L c)) R A‖ ≤ ‖A‖ := by
  rw [h10_ampl_kraus_mul]
  refine h10_norm_kraus_le _ ?_ A
  simp only [h10_star_rTensor, ← rTensor_mul]
  rw [← h10_rTensor_sum, hL, rTensor_one]

theorem h10_ampl_commute (L : ι → E →L[ℂ] E) (Hm : E →L[ℂ] E) (hH : IsSelfAdjoint Hm)
    (w : ι → ℕ) (hw : ∀ c, Hm * L c = (w c : ℂ) • L c) (A : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (∑ c, sandwich (L c) (L c)) R A * Hm.rTensor R =
      Hm.rTensor R * ampl (∑ c, sandwich (L c) (L c)) R A := by
  rw [h10_ampl_kraus_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : Hm.rTensor R * (L c).rTensor R = (w c : ℂ) • (L c).rTensor R := by
    rw [← rTensor_mul, hw, rTensor_smul]
  have h2 : star ((L c).rTensor R) * Hm.rTensor R = (w c : ℂ) • star ((L c).rTensor R) := by
    have h := congrArg star h1
    rw [star_mul, star_smul, star_natCast, h10_star_rTensor R Hm, hH.star_eq] at h
    exact h
  calc (L c).rTensor R * A * star ((L c).rTensor R) * Hm.rTensor R
        = (L c).rTensor R * A * (star ((L c).rTensor R) * Hm.rTensor R) := by rw [mul_assoc]
    _ = (w c : ℂ) • ((L c).rTensor R * A * star ((L c).rTensor R)) := by
        rw [h2, mul_smul_comm]
    _ = Hm.rTensor R * (L c).rTensor R * A * star ((L c).rTensor R) := by
        rw [h1, smul_mul_assoc, smul_mul_assoc]
    _ = Hm.rTensor R * ((L c).rTensor R * A * star ((L c).rTensor R)) := by
        simp only [mul_assoc]

end Unital

/-! ### Rank-one operators and square roots -/

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

theorem h10_star_rankOne (x y : E) : star (rankOne ℂ x y) = rankOne ℂ y x := by
  rw [star_eq_adjoint, adjoint_rankOne]

omit [CompleteSpace E] in
/-- `Σ_{a,c} |a⟩⟨c| Y |c⟩⟨a| = Tr(Y) 1` for an orthonormal basis `|a⟩`. -/
theorem h10_sum_rankOne_conj (b : OrthonormalBasis ι ℂ E) (Y : E →L[ℂ] E) :
    ∑ a, ∑ c, rankOne ℂ (b a) (b c) * Y * rankOne ℂ (b c) (b a) = tr Y • 1 := by
  have htr : tr Y = ∑ c, ⟪b c, Y (b c)⟫_ℂ := by
    unfold tr
    rw [LinearMap.trace_eq_sum_inner _ b]
    rfl
  ext z
  simp only [_root_.sum_apply, mul_apply_eq_comp, rankOne_apply, smul_apply,
    one_apply_eq_self, map_smul]
  conv_rhs => rw [← b.sum_repr' z]
  rw [Finset.smul_sum, htr]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.smul_sum, ← Finset.sum_smul, smul_comm]

/-- `Σ_{a,c} (P |a⟩⟨c| Q) Y (P |a⟩⟨c| Q)† = Tr(Q Y Q†) P P†`. -/
theorem h10_rankOne_kraus (b : OrthonormalBasis ι ℂ E) (P Q Y : E →L[ℂ] E) :
    ∑ a, ∑ c, sandwich (P * rankOne ℂ (b a) (b c) * Q) (P * rankOne ℂ (b a) (b c) * Q) Y =
      tr (Q * Y * star Q) • (P * star P) := by
  have hterm : ∀ a c, sandwich (P * rankOne ℂ (b a) (b c) * Q) (P * rankOne ℂ (b a) (b c) * Q) Y =
      P * (rankOne ℂ (b a) (b c) * (Q * Y * star Q) * rankOne ℂ (b c) (b a)) * star P := by
    intro a c
    rw [h10_sandwich_apply, star_mul, star_mul, h10_star_rankOne]
    simp only [mul_assoc]
  calc ∑ a, ∑ c, sandwich (P * rankOne ℂ (b a) (b c) * Q) (P * rankOne ℂ (b a) (b c) * Q) Y
        = ∑ a, ∑ c, P * (rankOne ℂ (b a) (b c) * (Q * Y * star Q) * rankOne ℂ (b c) (b a)) *
            star P := by simp only [hterm]
    _ = P * (∑ a, ∑ c, rankOne ℂ (b a) (b c) * (Q * Y * star Q) * rankOne ℂ (b c) (b a)) *
          star P := by simp only [Finset.mul_sum, Finset.sum_mul]
    _ = tr (Q * Y * star Q) • (P * star P) := by
        rw [h10_sum_rankOne_conj, mul_smul_comm, mul_one, smul_mul_assoc]

/-- A positive operator has a self-adjoint square root. -/
theorem h10_sqrt (τ : E →L[ℂ] E) (h : τ.IsPositive) : ∃ q : E →L[ℂ] E, star q = q ∧ q * q = τ := by
  have h0 : 0 ≤ τ := ContinuousLinearMap.nonneg_iff_isPositive.mpr h
  exact ⟨CFC.sqrt τ, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg τ)).star_eq,
    CFC.sqrt_mul_sqrt_self τ h0⟩

end RankOne

/-! ### The Kraus operators of the reachability decoder -/

section Reach

variable {n m : ℕ} (S : StabCode n m) (Estar : ℕ) (Rp : S.ReachReps Estar)

open Classical in
/-- The Kraus family of the Heisenberg-picture decoder, indexed by a sign pattern `j` and a pair of
basis labels: `Π_j E_j Π₀` (once) for a reachable `j`, and `Π_j |a⟩⟨b| q` otherwise. -/
noncomputable def h10_kraus (q : Qubits n →L[ℂ] Qubits n)
    (c : (Fin m → ZMod 2) × ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : Qubits n →L[ℂ] Qubits n :=
  if S.Reachable Estar c.1 then
    (if c.2 = 0 then S.sector c.1 * pauli (Rp.rep c.1).1 (Rp.rep c.1).2 * S.sector 0 else 0)
  else S.sector c.1 * rankOne ℂ (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ c.2.1)
    (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ c.2.2) * q

theorem h10_replaceChan_apply (σ X : Qubits n →L[ℂ] Qubits n) : replaceChan σ X = tr X • σ := rfl

theorem h10_star_reach (j : Fin m → ZMod 2) :
    star (S.sector j * pauli (Rp.rep j).1 (Rp.rep j).2 * S.sector 0) =
      S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j := by
  rw [star_mul, star_mul, (ss_sector_selfAdjoint S 0).star_eq,
    (ss_sector_selfAdjoint S j).star_eq, mul_assoc]

theorem h10_reach_sq (j : Fin m → ZMod 2) (hj : S.Reachable Estar j) :
    S.sector j * pauli (Rp.rep j).1 (Rp.rep j).2 * S.sector 0 *
      (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j) = S.sector j := by
  set U := pauli (Rp.rep j).1 (Rp.rep j).2 with hU_def
  have hU : U * S.sector 0 = S.sector j * U := by
    rw [hU_def, ss_pauli_sector, zero_add, Rp.rep_syn j hj]
  calc S.sector j * U * S.sector 0 * (S.sector 0 * star U * S.sector j)
        = S.sector j * (U * (S.sector 0 * S.sector 0)) * star U * S.sector j := by
          simp only [mul_assoc]
    _ = S.sector j * (S.sector j * U) * star U * S.sector j := by
          rw [ss_sector_idem, hU]
    _ = S.sector j * S.sector j * (U * star U) * S.sector j := by simp only [mul_assoc]
    _ = S.sector j := by
          rw [Unitary.mul_star_self_of_mem (dec_unitary _ _), mul_one, ss_sector_idem,
            ss_sector_idem]

theorem h10_sandwich_ite (p : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (K : Qubits n →L[ℂ] Qubits n) :
    sandwich (if p = 0 then K else 0) (if p = 0 then K else 0) =
      if p = 0 then sandwich K K else 0 := by
  split_ifs
  · rfl
  · exact h10_sandwich_zero

/-- The Heisenberg-picture decoder is the Kraus sum of the family. -/
theorem h10_dual_eq (τ₀ q : Qubits n →L[ℂ] Qubits n) (hq : star q = q) (hqq : q * q = τ₀) :
    S.reachDecDual Estar Rp τ₀ = ∑ c, sandwich (h10_kraus S Estar Rp q c) (h10_kraus S Estar Rp q c) := by
  unfold StabCode.reachDecDual
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h10_kraus]
  by_cases hj : S.Reachable Estar j
  · simp only [ite_eq_left hj, h10_sandwich_ite]
    rw [Finset.sum_ite_eq' Finset.univ (0 : (Fin n → ZMod 2) × (Fin n → ZMod 2)),
      ite_eq_left (Finset.mem_univ _)]
  · simp only [ite_eq_right hj]
    refine LinearMap.ext fun B => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, h10_replaceChan_apply, LinearMap.sum_apply,
      Fintype.sum_prod_type]
    simp only
    rw [h10_rankOne_kraus (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ) (S.sector j) q B, hq,
      (ss_sector_selfAdjoint S j).star_eq, ss_sector_idem, h10_tr_mul_comm (q * B) q,
      ← mul_assoc, hqq]

/-- The decoder is the Kraus sum of the adjoint family. -/
theorem h10_dec_eq (τ₀ q : Qubits n →L[ℂ] Qubits n) (hq : star q = q) (hqq : q * q = τ₀) :
    S.reachDec Estar Rp τ₀ =
      ∑ c, sandwich (star (h10_kraus S Estar Rp q c)) (star (h10_kraus S Estar Rp q c)) := by
  unfold StabCode.reachDec
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h10_kraus]
  by_cases hj : S.Reachable Estar j
  · simp only [ite_eq_left hj, apply_ite star, star_zero, h10_sandwich_ite, h10_star_reach]
    rw [Finset.sum_ite_eq' Finset.univ (0 : (Fin n → ZMod 2) × (Fin n → ZMod 2)),
      ite_eq_left (Finset.mem_univ _)]
  · simp only [ite_eq_right hj]
    have hst : ∀ a b : Fin n → ZMod 2,
        star (S.sector j * rankOne ℂ (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ a)
          (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ b) * q) =
        q * rankOne ℂ (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ b)
          (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ a) * S.sector j := by
      intro a b
      rw [star_mul, star_mul, hq, h10_star_rankOne, (ss_sector_selfAdjoint S j).star_eq, mul_assoc]
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, h10_replaceChan_apply, LinearMap.sum_apply,
      Fintype.sum_prod_type]
    simp only [hst]
    rw [Finset.sum_comm, h10_rankOne_kraus (EuclideanSpace.basisFun (Fin n → ZMod 2) ℂ) q
      (S.sector j) X, hq, hqq, (ss_sector_selfAdjoint S j).star_eq,
      h10_tr_mul_comm (S.sector j * X) (S.sector j), ← mul_assoc, ss_sector_idem]

/-- The Heisenberg-picture decoder is unital. -/
theorem h10_dual_one (τ₀ : Qubits n →L[ℂ] Qubits n) (htr : tr τ₀ = 1) :
    S.reachDecDual Estar Rp τ₀ 1 = 1 := by
  unfold StabCode.reachDecDual
  rw [LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (ss_sector_sum S)
  split_ifs with hj
  · rw [h10_sandwich_apply, mul_one, h10_star_reach, h10_reach_sq S Estar Rp j hj]
  · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, h10_replaceChan_apply, htr,
      one_smul]

theorem h10_kraus_complete (τ₀ q : Qubits n →L[ℂ] Qubits n) (hq : star q = q)
    (hqq : q * q = τ₀) (htr : tr τ₀ = 1) :
    ∑ c, h10_kraus S Estar Rp q c * star (h10_kraus S Estar Rp q c) = 1 := by
  have h := h10_dual_one S Estar Rp τ₀ htr
  rw [h10_dual_eq S Estar Rp τ₀ q hq hqq, LinearMap.sum_apply] at h
  simpa only [h10_sandwich_apply, mul_one] using h

/-- Each Kraus operator maps into one sector, on which `H₀` is the scalar `|j|`. -/
theorem h10_kraus_eigen (q : Qubits n →L[ℂ] Qubits n)
    (c : (Fin m → ZMod 2) × ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    S.ham * h10_kraus S Estar Rp q c = ((hw c.1 : ℕ) : ℂ) • h10_kraus S Estar Rp q c := by
  unfold h10_kraus
  split_ifs
  · rw [← mul_assoc, ← mul_assoc, ss_ham_sector, smul_mul_assoc, smul_mul_assoc]
  · rw [mul_zero]
    exact (smul_zero _).symm
  · rw [← mul_assoc, ← mul_assoc, ss_ham_sector, smul_mul_assoc, smul_mul_assoc]

/-- The decoder fixes every operator on the code space. -/
theorem h10_fix (τ₀ τ : Qubits n →L[ℂ] Qubits n) (hτ : S.sector 0 * τ * S.sector 0 = τ) :
    S.reachDec Estar Rp τ₀ τ = τ := by
  have h0 : S.Reachable Estar 0 := ⟨0, 0, StabCode.Reach.id, ss_syn_zero S⟩
  unfold StabCode.reachDec
  rw [LinearMap.sum_apply, Finset.sum_eq_single (0 : Fin m → ZMod 2)]
  · rw [ite_eq_left h0, h10_sandwich_apply, Rp.rep_zero, Prod.fst_zero, Prod.snd_zero,
      qb_pauli_zero_zero, star_one, mul_one, ss_sector_idem, (ss_sector_selfAdjoint S 0).star_eq,
      hτ]
  · intro j _ hj0
    have horth : S.sector j * S.sector 0 = 0 := ss_sector_orth S j 0 hj0
    split_ifs with hj
    · rw [h10_sandwich_apply, ← hτ]
      calc S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j *
            (S.sector 0 * τ * S.sector 0) *
            star (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j)
          = S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * (S.sector j * S.sector 0) * τ *
            S.sector 0 *
            star (S.sector 0 * star (pauli (Rp.rep j).1 (Rp.rep j).2) * S.sector j) := by
            simp only [mul_assoc]
        _ = 0 := by rw [horth]; simp only [mul_zero, zero_mul]
    · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, h10_replaceChan_apply, ← hτ,
        ← mul_assoc, ← mul_assoc, horth, zero_mul, zero_mul, h10_tr_zero]
      simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end Reach

/-- **Definition 7.1** and property (P2): the reachability decoder with a reference logical state
`τ₀` is a channel, its Heisenberg picture is `reachDecDual`, it fixes every operator on the code
space, and for every reference space `R` and contraction `A` the operator
`D = (𝒟_reach† ⊗ id_R)(A)` has `‖D‖ ≤ 1` and commutes with `H₀ ⊗ I`. Here `τ₀` is any density
operator. -/
theorem def_7_1_reach_decoder_proof {n m : ℕ} (S : StabCode n m) (Estar : ℕ)
    (Rp : S.ReachReps Estar)
    (τ₀ : Qubits n →L[ℂ] Qubits n) (hτ₀ : IsDensity τ₀) :
    IsChannel (S.reachDec Estar Rp τ₀) ∧
      IsTraceDual (S.reachDec Estar Rp τ₀) (S.reachDecDual Estar Rp τ₀) ∧
      (∀ τ : Qubits n →L[ℂ] Qubits n, S.sector 0 * τ * S.sector 0 = τ →
        S.reachDec Estar Rp τ₀ τ = τ) ∧
      ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
        (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖A‖ ≤ 1 →
          ‖ampl (S.reachDecDual Estar Rp τ₀) R A‖ ≤ 1 ∧
          ampl (S.reachDecDual Estar Rp τ₀) R A * S.ham.rTensor R =
            S.ham.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A := by
  obtain ⟨q, hq, hqq⟩ := h10_sqrt τ₀ hτ₀.1
  have hdual := h10_dual_eq S Estar Rp τ₀ q hq hqq
  have hdec := h10_dec_eq S Estar Rp τ₀ q hq hqq
  have hL := h10_kraus_complete S Estar Rp τ₀ q hq hqq hτ₀.2
  refine ⟨⟨?_, ?_⟩, ?_, fun τ hτ => h10_fix S Estar Rp τ₀ τ hτ, ?_⟩
  · rw [hdec]
    exact h10_isCP_kraus _
  · rw [hdec]
    exact h10_isTP_kraus _ hL
  · rw [hdec, hdual]
    exact h10_isTraceDual_kraus _
  · intro R _ _ _ A hA
    rw [hdual]
    exact ⟨(h10_ampl_norm_le R (h10_kraus S Estar Rp q) hL A).trans hA,
      h10_ampl_commute R (h10_kraus S Estar Rp q) S.ham (ss_ham_selfAdjoint S)
        (fun c : (Fin m → ZMod 2) × ((Fin n → ZMod 2) × (Fin n → ZMod 2)) => hw c.1)
        (h10_kraus_eigen S Estar Rp q) A⟩

end PassiveMemory
