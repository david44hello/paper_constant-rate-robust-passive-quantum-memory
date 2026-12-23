-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Spectral
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# Unitary evolution keeps the decoded observable

For a density operator `ρ₀` supported at low `H₀`-energy, the closed-system evolution
`ρ_t = e^{-itH} ρ₀ e^{itH}` (`H = H₀ + V`) changes `Tr(D ρ_t)` by at most `(4 + 2 ε n) e^{-η n / 2}`
for `|t| ≤ e^{η n / 2}`, given the two spectral-window bounds as hypotheses.

The argument: compress `ρ₀` to the spectral window `Q = 1{H ≤ 3λn/2}` of `H` (an error `2 e^{-η n}`
on each end), and bound the drift of the compressed observable `Q D Q` under conjugation by
`e^{itH}` by `|t| ‖[H, Q D Q]‖`, which is small since `[H, D] = [V, D]` vanishes below `16λn`.
-/

@[expose] public section

namespace PassiveMemory

open scoped InnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-! ### Trace facts -/

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem un_tr_mul_comm (A B : E →L[ℂ] E) : tr (A * B) = tr (B * A) :=
  LinearMap.trace_mul_comm ℂ (A : E →ₗ[ℂ] E) (B : E →ₗ[ℂ] E)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem un_tr_sub (A B : E →L[ℂ] E) : tr (A - B) = tr A - tr B := by
  unfold tr
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem un_tr_add (A B : E →L[ℂ] E) : tr (A + B) = tr A + tr B := by
  unfold tr
  rw [ContinuousLinearMap.toLinearMap_add, map_add]

omit [CompleteSpace E] in
/-- For a density operator `ρ`, `|Tr(A ρ)| ≤ ‖A‖`. -/
theorem un_norm_tr_mul_le (A ρ : E →L[ℂ] E) (hρ : IsDensity ρ) : ‖tr (A * ρ)‖ ≤ ‖A‖ := by
  obtain ⟨hpos, htr⟩ := hρ
  have hS : (ρ : E →ₗ[ℂ] E).IsSymmetric := hpos.isSymmetric
  set b := hS.eigenvectorBasis (rfl : Module.finrank ℂ E = Module.finrank ℂ E) with hb_def
  set μ := hS.eigenvalues (rfl : Module.finrank ℂ E = Module.finrank ℂ E) with hμ_def
  have hμ : ∀ i, 0 ≤ μ i := hpos.toLinearMap.nonneg_eigenvalues rfl
  have hρb : ∀ i, ρ (b i) = (μ i : ℂ) • b i := fun i => hS.apply_eigenvectorBasis rfl i
  have hsum : ∑ i, μ i = 1 := by
    have h1 : tr ρ = ∑ i, (μ i : ℂ) := by
      unfold tr
      rw [LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.coe_coe, hρb, inner_smul_right, inner_self_eq_norm_sq_to_K,
        b.norm_eq_one]
      simp
    have h2 := congrArg Complex.re (h1.symm.trans htr)
    simpa using h2
  have hA : tr (A * ρ) = ∑ i, (μ i : ℂ) * ⟪b i, A (b i)⟫_ℂ := by
    unfold tr
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.coe_coe]
    change ⟪b i, A (ρ (b i))⟫_ℂ = _
    rw [hρb, map_smul, inner_smul_right]
  rw [hA]
  calc ‖∑ i, (μ i : ℂ) * ⟪b i, A (b i)⟫_ℂ‖
      ≤ ∑ i, ‖(μ i : ℂ) * ⟪b i, A (b i)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ i, μ i * ‖A‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ i)]
        refine mul_le_mul_of_nonneg_left ?_ (hμ i)
        calc ‖⟪b i, A (b i)⟫_ℂ‖ ≤ ‖b i‖ * ‖A (b i)‖ := norm_inner_le_norm _ _
          _ ≤ ‖b i‖ * (‖A‖ * ‖b i‖) := by gcongr; exact A.le_opNorm _
          _ = ‖A‖ := by rw [b.norm_eq_one]; ring
    _ = ‖A‖ := by rw [← Finset.sum_mul, hsum, one_mul]

/-! ### Unitary groups -/

omit [FiniteDimensional ℂ E] in
theorem un_norm_le_one_of_mem_unitary {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    ‖U‖ ≤ 1 := by
  have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  have h2 : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, Unitary.star_mul_self_of_mem hU]
    exact h1
  nlinarith [norm_nonneg U]

omit [FiniteDimensional ℂ E] in
theorem un_exp_mem_unitary (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (s : ℝ) :
    NormedSpace.exp (((s : ℂ) * Complex.I) • H) ∈ unitary (E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hH.star_eq, ← neg_smul]
  congr 1
  simp [Complex.conj_ofReal]

omit [FiniteDimensional ℂ E] in
theorem un_norm_exp_le (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (s : ℝ) :
    ‖NormedSpace.exp (((s : ℂ) * Complex.I) • H)‖ ≤ 1 :=
  un_norm_le_one_of_mem_unitary (un_exp_mem_unitary H hH s)

omit [FiniteDimensional ℂ E] in
theorem un_commute_exp {Q H : E →L[ℂ] E} (hQH : Commute Q H) (c : ℂ) :
    Commute Q (NormedSpace.exp (c • H)) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  exact SemiconjBy.exp_right (hQH.smul_right c)

omit [FiniteDimensional ℂ E] in
/-- Drift of a conjugated observable: `‖e^{itH} X e^{-itH} - X‖ ≤ |t| ‖[H, X]‖`. -/
theorem un_conj_sub_le (H X : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) :
    ‖NormedSpace.exp ((t * Complex.I) • H) * X * NormedSpace.exp ((-(t * Complex.I)) • H) - X‖ ≤
      ‖H * X - X * H‖ * |t| := by
  set A : E →L[ℂ] E := Complex.I • H with hA_def
  have hfun : ∀ s : ℝ, NormedSpace.exp (((s : ℂ) * Complex.I) • H) = NormedSpace.exp (s • A) := by
    intro s
    rw [hA_def, ← smul_assoc, Complex.real_smul]
  have hfun' : ∀ s : ℝ,
      NormedSpace.exp ((-((s : ℂ) * Complex.I)) • H) = NormedSpace.exp (s • (-A)) := by
    intro s
    rw [smul_neg, hA_def, ← smul_assoc, Complex.real_smul, neg_smul]
  set f : ℝ → E →L[ℂ] E := fun s => NormedSpace.exp (s • A) * X * NormedSpace.exp (s • (-A))
    with hf_def
  set f' : ℝ → E →L[ℂ] E :=
    fun s => NormedSpace.exp (s • A) * (A * X - X * A) * NormedSpace.exp (s • (-A)) with hf'_def
  have hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const A s
    have h2 := hasDerivAt_exp_smul_const' (-A) s
    have h3 := (h1.mul_const X).mul h2
    convert h3 using 1
    simp only [hf'_def]
    noncomm_ring
  have hcomm : A * X - X * A = Complex.I • (H * X - X * H) := by
    rw [hA_def, smul_sub, smul_mul_assoc, mul_smul_comm]
  have hbound : ∀ s : ℝ, ‖f' s‖ ≤ ‖H * X - X * H‖ := by
    intro s
    have e1 : ‖NormedSpace.exp (s • A)‖ ≤ 1 := by
      rw [← hfun]; exact un_norm_exp_le H hH s
    have e2 : ‖NormedSpace.exp (s • (-A))‖ ≤ 1 := by
      rw [smul_neg, ← neg_smul, ← hfun]; exact un_norm_exp_le H hH (-s)
    have e3 : ‖A * X - X * A‖ = ‖H * X - X * H‖ := by
      rw [hcomm, norm_smul, Complex.norm_I, one_mul]
    calc ‖f' s‖ ≤ ‖NormedSpace.exp (s • A)‖ * ‖A * X - X * A‖ * ‖NormedSpace.exp (s • (-A))‖ :=
          norm_mul₃_le
      _ ≤ 1 * ‖A * X - X * A‖ * 1 := by gcongr
      _ = ‖H * X - X * H‖ := by rw [e3]; ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun x _ => (hderiv x).hasDerivWithinAt) (fun x _ => hbound x) convex_univ
    (Set.mem_univ 0) (Set.mem_univ t)
  have hf0 : f 0 = X := by simp [hf_def]
  have hft : f t = NormedSpace.exp ((t * Complex.I) • H) * X *
      NormedSpace.exp ((-(t * Complex.I)) • H) := by
    simp only [hf_def, hfun, hfun']
  rw [hf0, hft, sub_zero, Real.norm_eq_abs] at hmv
  exact hmv

/-! ### The compression step -/

/-- Compressing an observable `Z` (`‖Z‖ ≤ 1`) to `ran Q` changes `Tr(Z ρ₀)` by at most `2 w`
when `ρ₀` lives in `ran P` and `‖(1 - Q) P‖ ≤ w`. -/
theorem un_compress (Z ρ₀ P Q : E →L[ℂ] E) (w : ℝ) (hρ₀ : IsDensity ρ₀) (hρP : ρ₀ * P = ρ₀)
    (hPρ : P * ρ₀ = ρ₀) (hQ : ‖Q‖ ≤ 1) (hwQP : ‖(1 - Q) * P‖ ≤ w) (hwPQ : ‖P * (1 - Q)‖ ≤ w)
    (hZ : ‖Z‖ ≤ 1) :
    ‖tr ((Z - Q * Z * Q) * ρ₀)‖ ≤ 2 * w := by
  have hw : 0 ≤ w := (norm_nonneg _).trans hwQP
  have h1 : (Z - Q * Z * Q) * ρ₀ = (1 - Q) * Z * ρ₀ + Q * Z * (1 - Q) * ρ₀ := by noncomm_ring
  have h2 : tr ((1 - Q) * Z * ρ₀) = tr ((P * (1 - Q) * Z) * ρ₀) := by
    calc tr ((1 - Q) * Z * ρ₀) = tr (((1 - Q) * Z * ρ₀) * P) := by
          rw [mul_assoc ((1 - Q) * Z) ρ₀ P, hρP]
      _ = tr (P * ((1 - Q) * Z * ρ₀)) := un_tr_mul_comm _ _
      _ = tr ((P * (1 - Q) * Z) * ρ₀) := by simp only [mul_assoc]
  have h3 : tr (Q * Z * (1 - Q) * ρ₀) = tr ((Q * Z * ((1 - Q) * P)) * ρ₀) := by
    calc tr (Q * Z * (1 - Q) * ρ₀) = tr (Q * Z * (1 - Q) * (P * ρ₀)) := by rw [hPρ]
      _ = tr ((Q * Z * ((1 - Q) * P)) * ρ₀) := by simp only [mul_assoc]
  have b1 : ‖P * (1 - Q) * Z‖ ≤ w :=
    calc ‖P * (1 - Q) * Z‖ ≤ ‖P * (1 - Q)‖ * ‖Z‖ := norm_mul_le _ _
      _ ≤ w * 1 := mul_le_mul hwPQ hZ (norm_nonneg _) hw
      _ = w := mul_one w
  have b2 : ‖Q * Z * ((1 - Q) * P)‖ ≤ w :=
    calc ‖Q * Z * ((1 - Q) * P)‖ ≤ ‖Q‖ * ‖Z‖ * ‖(1 - Q) * P‖ := norm_mul₃_le
      _ ≤ 1 * 1 * w := by gcongr
      _ = w := by ring
  rw [h1, un_tr_add, h2, h3]
  calc ‖tr ((P * (1 - Q) * Z) * ρ₀) + tr ((Q * Z * ((1 - Q) * P)) * ρ₀)‖
      ≤ ‖tr ((P * (1 - Q) * Z) * ρ₀)‖ + ‖tr ((Q * Z * ((1 - Q) * P)) * ρ₀)‖ := norm_add_le _ _
    _ ≤ ‖P * (1 - Q) * Z‖ + ‖Q * Z * ((1 - Q) * P)‖ :=
        add_le_add (un_norm_tr_mul_le _ _ hρ₀) (un_norm_tr_mul_le _ _ hρ₀)
    _ ≤ w + w := add_le_add b1 b2
    _ = 2 * w := by ring

/-- The abstract core: compress at both ends and bound the drift of the compressed observable. -/
theorem un_core (D ρ₀ P Q U W : E →L[ℂ] E) (w c : ℝ) (hρ₀ : IsDensity ρ₀)
    (hρP : ρ₀ * P = ρ₀) (hPρ : P * ρ₀ = ρ₀) (hQ : ‖Q‖ ≤ 1) (hwQP : ‖(1 - Q) * P‖ ≤ w)
    (hwPQ : ‖P * (1 - Q)‖ ≤ w) (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 1) (hQU : Q * U = U * Q)
    (hQW : Q * W = W * Q) (hD : ‖D‖ ≤ 1) (hdrift : ‖W * (Q * D * Q) * U - Q * D * Q‖ ≤ c) :
    ‖tr (D * (U * ρ₀ * W - ρ₀))‖ ≤ 4 * w + c := by
  have hZ : ‖W * D * U‖ ≤ 1 :=
    calc ‖W * D * U‖ ≤ ‖W‖ * ‖D‖ * ‖U‖ := norm_mul₃_le
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hQZQ : Q * (W * D * U) * Q = W * (Q * D * Q) * U := by
    have e : Q * (W * D * U) * Q - W * (Q * D * Q) * U =
        (Q * W - W * Q) * D * U * Q + W * Q * D * (U * Q - Q * U) := by noncomm_ring
    rw [hQW, hQU, sub_self, sub_self, zero_mul, zero_mul, zero_mul, mul_zero, add_zero] at e
    exact sub_eq_zero.mp e
  have htr : tr (D * (U * ρ₀ * W - ρ₀)) = tr ((W * D * U - D) * ρ₀) := by
    rw [mul_sub, un_tr_sub, sub_mul, un_tr_sub]
    congr 1
    calc tr (D * (U * ρ₀ * W)) = tr ((D * U * ρ₀) * W) := by simp only [mul_assoc]
      _ = tr (W * (D * U * ρ₀)) := un_tr_mul_comm _ _
      _ = tr (W * D * U * ρ₀) := by simp only [mul_assoc]
  have hsplit : (W * D * U - D) * ρ₀ = ((W * D * U - Q * (W * D * U) * Q) * ρ₀ +
      (W * (Q * D * Q) * U - Q * D * Q) * ρ₀) - (D - Q * D * Q) * ρ₀ := by
    rw [hQZQ]; noncomm_ring
  have c1 := un_compress (W * D * U) ρ₀ P Q w hρ₀ hρP hPρ hQ hwQP hwPQ hZ
  have c2 := un_compress D ρ₀ P Q w hρ₀ hρP hPρ hQ hwQP hwPQ hD
  have c3 : ‖tr ((W * (Q * D * Q) * U - Q * D * Q) * ρ₀)‖ ≤ c :=
    (un_norm_tr_mul_le _ _ hρ₀).trans hdrift
  rw [htr, hsplit, un_tr_sub, un_tr_add]
  calc _ ≤ ‖tr ((W * D * U - Q * (W * D * U) * Q) * ρ₀) +
        tr ((W * (Q * D * Q) * U - Q * D * Q) * ρ₀)‖ + ‖tr ((D - Q * D * Q) * ρ₀)‖ :=
        norm_sub_le _ _
    _ ≤ (‖tr ((W * D * U - Q * (W * D * U) * Q) * ρ₀)‖ +
        ‖tr ((W * (Q * D * Q) * U - Q * D * Q) * ρ₀)‖) + ‖tr ((D - Q * D * Q) * ρ₀)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (2 * w + c) + 2 * w := by gcongr
    _ = 4 * w + c := by ring

/-! ### The commutator estimate -/

omit [FiniteDimensional ℂ E] in
/-- `‖[H, Q D Q]‖ ≤ 2 ‖V‖ ‖(1 - P_h) Q‖` when `Q` commutes with `H = H₀ + V`, `D` commutes with
`H₀`, and `[D, V] P_h = 0`. -/
theorem un_comm_bound (H₀ V D Q Ph : E →L[ℂ] E) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * Ph = 0) (hHQ : (H₀ + V) * Q = Q * (H₀ + V)) (hQ : ‖Q‖ ≤ 1) :
    ‖(H₀ + V) * (Q * D * Q) - (Q * D * Q) * (H₀ + V)‖ ≤ 2 * ‖V‖ * ‖(1 - Ph) * Q‖ := by
  have hK : (H₀ + V) * D - D * (H₀ + V) = V * D - D * V := by
    rw [add_mul, mul_add, hDH₀]; abel
  have hKP : (V * D - D * V) * Ph = 0 := by
    rw [show V * D - D * V = -(D * V - V * D) by abel, neg_mul, hDV, neg_zero]
  have e : (H₀ + V) * (Q * D * Q) - (Q * D * Q) * (H₀ + V) =
      Q * ((H₀ + V) * D - D * (H₀ + V)) * Q + ((H₀ + V) * Q - Q * (H₀ + V)) * D * Q +
        Q * D * ((H₀ + V) * Q - Q * (H₀ + V)) := by noncomm_ring
  rw [hHQ, sub_self, zero_mul, zero_mul, mul_zero, add_zero, add_zero, hK] at e
  have e2 : Q * (V * D - D * V) * Q = Q * (V * D - D * V) * ((1 - Ph) * Q) := by
    have : Q * (V * D - D * V) * ((1 - Ph) * Q) =
        Q * (V * D - D * V) * Q - Q * ((V * D - D * V) * Ph) * Q := by noncomm_ring
    rw [this, hKP, mul_zero, zero_mul, sub_zero]
  rw [e, e2]
  have hVD : ‖V * D - D * V‖ ≤ 2 * ‖V‖ :=
    calc ‖V * D - D * V‖ ≤ ‖V * D‖ + ‖D * V‖ := norm_sub_le _ _
      _ ≤ ‖V‖ * ‖D‖ + ‖D‖ * ‖V‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖V‖ * 1 + 1 * ‖V‖ := by gcongr
      _ = 2 * ‖V‖ := by ring
  calc ‖Q * (V * D - D * V) * ((1 - Ph) * Q)‖
      ≤ ‖Q‖ * ‖V * D - D * V‖ * ‖(1 - Ph) * Q‖ := norm_mul₃_le
    _ ≤ 1 * (2 * ‖V‖) * ‖(1 - Ph) * Q‖ := by gcongr
    _ = 2 * ‖V‖ * ‖(1 - Ph) * Q‖ := by ring

/-! ### Theorem 1.2(c) from the window bounds -/

theorem thm_1_2_c_abstract_of (H₀ V D : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hVn : ‖V‖ ≤ ε * n)
    (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hD : ‖D‖ ≤ 1) (hDH₀ : D * H₀ = H₀ * D)
    (hDV : (D * V - V * D) * specProj H₀ (16 * lam * n) = 0) (ρ₀ : E →L[ℂ] E) (hρ₀ : IsDensity ρ₀)
    (hsupp : specProj H₀ (lam / 2 * n) * ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀) (t : ℝ)
    (ht : |t| ≤ Real.exp (eta lam B * n / 2))
    (hwin₁ : ‖(1 - specProj (H₀ + V) (3 * lam / 2 * n)) * specProj H₀ (lam / 2 * n)‖ ≤
      Real.exp (-(eta lam B) * n))
    (hwin₂ : ‖(1 - specProj H₀ (16 * lam * n)) * specProj (H₀ + V) (3 * lam / 2 * n)‖ ≤
      Real.exp (-(eta lam B) * n)) :
    ‖tr (D * (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V)) * ρ₀ *
        NormedSpace.exp ((t * Complex.I) • (H₀ + V)) - ρ₀))‖ ≤
      (4 + 2 * ε * n) * Real.exp (-(eta lam B * n / 2)) := by
  have hH : IsSelfAdjoint (H₀ + V) := hH₀.add hV
  -- the low-energy support of `ρ₀`
  have hPP := specProj_idem H₀ (lam / 2 * n)
  have hρP : ρ₀ * specProj H₀ (lam / 2 * n) = ρ₀ := by
    conv_lhs => rw [← hsupp]
    rw [mul_assoc _ (specProj H₀ (lam / 2 * n)), hPP, hsupp]
  have hPρ : specProj H₀ (lam / 2 * n) * ρ₀ = ρ₀ := by
    conv_lhs => rw [← hsupp]
    rw [← mul_assoc, ← mul_assoc, hPP, hsupp]
  -- the adjoint window bound
  have hwin₁' : ‖specProj H₀ (lam / 2 * n) * (1 - specProj (H₀ + V) (3 * lam / 2 * n))‖ ≤
      Real.exp (-(eta lam B) * n) := by
    have hs : specProj H₀ (lam / 2 * n) * (1 - specProj (H₀ + V) (3 * lam / 2 * n)) =
        star ((1 - specProj (H₀ + V) (3 * lam / 2 * n)) * specProj H₀ (lam / 2 * n)) := by
      rw [star_mul, star_sub, star_one, (specProj_selfAdjoint _ _).star_eq,
        (specProj_selfAdjoint _ _).star_eq]
    rw [hs, norm_star]
    exact hwin₁
  -- the evolution operators
  have hU : ‖NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V))‖ ≤ 1 := by
    have := un_norm_exp_le (H₀ + V) hH (-t)
    rwa [Complex.ofReal_neg, neg_mul] at this
  have hW : ‖NormedSpace.exp ((t * Complex.I) • (H₀ + V))‖ ≤ 1 := un_norm_exp_le (H₀ + V) hH t
  have hQH : Commute (specProj (H₀ + V) (3 * lam / 2 * n)) (H₀ + V) :=
    (specProj_commute hH _).symm
  have hQU := (un_commute_exp hQH (-(t * Complex.I))).eq
  have hQW := (un_commute_exp hQH (t * Complex.I)).eq
  -- the drift of the compressed observable
  have hcomm := un_comm_bound H₀ V D (specProj (H₀ + V) (3 * lam / 2 * n))
    (specProj H₀ (16 * lam * n)) hD hDH₀ hDV (specProj_commute hH _).eq (norm_specProj_le _ _)
  have hdrift := un_conj_sub_le (H₀ + V) (specProj (H₀ + V) (3 * lam / 2 * n) * D *
    specProj (H₀ + V) (3 * lam / 2 * n)) hH t
  have hcore := un_core D ρ₀ (specProj H₀ (lam / 2 * n)) (specProj (H₀ + V) (3 * lam / 2 * n))
    (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V))) (NormedSpace.exp ((t * Complex.I) • (H₀ + V)))
    (Real.exp (-(eta lam B) * n)) _ hρ₀ hρP hPρ (norm_specProj_le _ _) hwin₁ hwin₁' hU hW hQU hQW
    hD hdrift
  refine hcore.trans ?_
  -- the scalar estimate
  set w := Real.exp (-(eta lam B) * n) with hw_def
  set e := Real.exp (-(eta lam B * n / 2)) with he_def
  have hη : 0 < eta lam B := by
    unfold eta
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hηn : 0 ≤ eta lam B * n := mul_nonneg hη.le (Nat.cast_nonneg n)
  have hεn : 0 ≤ ε * n := (norm_nonneg V).trans hVn
  have hw0 : 0 ≤ w := (Real.exp_pos _).le
  have hwe : w ≤ e := by
    rw [hw_def, he_def, Real.exp_le_exp]
    linarith
  have hwt : w * |t| ≤ e := by
    calc w * |t| ≤ w * Real.exp (eta lam B * n / 2) := mul_le_mul_of_nonneg_left ht hw0
      _ = e := by
        rw [hw_def, he_def, ← Real.exp_add]
        congr 1
        ring
  have hc : ‖(H₀ + V) * (specProj (H₀ + V) (3 * lam / 2 * n) * D *
      specProj (H₀ + V) (3 * lam / 2 * n)) - (specProj (H₀ + V) (3 * lam / 2 * n) * D *
      specProj (H₀ + V) (3 * lam / 2 * n)) * (H₀ + V)‖ ≤ 2 * (ε * n) * w := by
    refine hcomm.trans ?_
    gcongr
  calc 4 * w + ‖(H₀ + V) * (specProj (H₀ + V) (3 * lam / 2 * n) * D *
        specProj (H₀ + V) (3 * lam / 2 * n)) - (specProj (H₀ + V) (3 * lam / 2 * n) * D *
        specProj (H₀ + V) (3 * lam / 2 * n)) * (H₀ + V)‖ * |t|
      ≤ 4 * w + 2 * (ε * n) * w * |t| := by gcongr
    _ = 4 * w + 2 * (ε * n) * (w * |t|) := by ring
    _ ≤ 4 * e + 2 * (ε * n) * e := by gcongr
    _ = (4 + 2 * ε * n) * e := by ring

end PassiveMemory
