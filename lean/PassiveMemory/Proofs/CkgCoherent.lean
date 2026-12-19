-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgCohLeaves
public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Proofs.CssAssembly
public import PassiveMemory.Proofs.QubitStorage
public import PassiveMemory.Proofs.QubitBand
public import PassiveMemory.Proofs.FilteredBounds
public import PassiveMemory.Proofs.Reference
public import PassiveMemory.Proofs.Evolved
public import PassiveMemory.Proofs.Spectral
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Proposition 5.6: the coherent part of the CKG samplers

From the time-domain formula `B_γ = ∫_0^∞ (K(t) - K(-t)) / (β sinh(2πt/β)) dt` we obtain
`‖B_γ‖ ≤ 2 log(2 + β‖H‖)`, and, for a decoded observable `D` of a contraction,
`‖[D, B_γ ⊗ I] (Q_{5λ/2} ⊗ I)‖ ≤ C_β n³ e^{-η n}`.

For the commutator, the integrand is bounded pointwise by
`min(8‖H‖t, 2p + 2l t) / (β sinh(2πt/β))`: the first bound is crude, the second splits
`K = K_W + (K - K_W)` with the cut-off width `W = 2‖H‖ + 2(1 + η) n/β`, uses the commutator bound for
`K_W(τ)` (Lemma 5.1(c) integrated twice against the filter and once over `[-W, W]`) and
`‖K - K_W‖ ≤ e^{-η n}`. The scalar integral is then at most a constant times `n³ e^{-η n}`.
-/

public section

namespace PassiveMemory

open MeasureTheory NormedSpace ContinuousLinearMap
open scoped InnerProductSpace
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-! ### Elementary operator facts -/

omit [CompleteSpace G] in
/-- `‖[D, Y] Q‖ ≤ 2 ‖Y‖` for contractions `D` and `Q`. -/
theorem p6_comm_crude {D Q Y : G →L[ℂ] G} (hD : ‖D‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    ‖(D * Y - Y * D) * Q‖ ≤ 2 * ‖Y‖ := by
  calc ‖(D * Y - Y * D) * Q‖ ≤ ‖D * Y - Y * D‖ * ‖Q‖ := norm_mul_le _ _
    _ ≤ ‖D * Y - Y * D‖ := mul_le_of_le_one_right (norm_nonneg _) hQ
    _ ≤ ‖D * Y‖ + ‖Y * D‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * ‖Y‖ + ‖Y‖ * ‖D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 2 * ‖Y‖ := by nlinarith [norm_nonneg Y, norm_nonneg D]

theorem p6_comm_sub (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G) (X Y : E →L[ℂ] E) :
    (D * φ (X - Y) - φ (X - Y) * D) * Q =
      (D * φ X - φ X * D) * Q - (D * φ Y - φ Y * D) * Q := by
  rw [map_sub]
  noncomm_ring

theorem p6_comm_add (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G) (X Y : E →L[ℂ] E) :
    (D * φ (X + Y) - φ (X + Y) * D) * Q =
      (D * φ X - φ X * D) * Q + (D * φ Y - φ Y * D) * Q := by
  rw [map_add]
  noncomm_ring

theorem p6_heis_sub (H K K' : E →L[ℂ] E) (t : ℝ) :
    heis H (K - K') t = heis H K t - heis H K' t := by
  unfold heis
  rw [mul_sub, sub_mul]

/-- The shifted Heisenberg evolution is continuous in time. -/
theorem p6_heis_cont {H : E →L[ℂ] E} (S : E →L[ℂ] E) (τ : ℝ) :
    Continuous fun s : ℝ => heis H S (s + τ) := by
  have hU : Continuous fun u : ℝ => exp (u • (Complex.I • H)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_exp_smul_const' (Complex.I • H) u).continuousAt
  simp_rw [heis_eq]
  exact ((hU.comp (continuous_id.add continuous_const)).mul continuous_const).mul
    (hU.comp (continuous_id.add continuous_const).neg)

theorem p6_sinh_inv_nonneg {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    0 ≤ (β * Real.sinh (2 * Real.pi * t / β))⁻¹ :=
  inv_nonneg.mpr (mul_nonneg hβ.le (Real.sinh_pos_iff.mpr (by positivity)).le)

/-! ### Pointwise bounds on the integrand -/

/-- The integrand of the time-domain formula has norm at most
`min(2, 4‖H‖t) / (β sinh(2πt/β))` when `‖K‖ ≤ 1`. -/
theorem p6_norm_F {H K : E →L[ℂ] E} (hH : IsSelfAdjoint H) (hK1 : ‖K‖ ≤ 1) {β : ℝ} (hβ : 0 < β)
    (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    ‖(((β * Real.sinh (2 * Real.pi * t / β))⁻¹ : ℝ) : ℂ) • (heis H K t - heis H K (-t))‖ ≤
      (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * ‖H‖ * t) := by
  have ht0 : 0 < t := ht
  have hc := p6_sinh_inv_nonneg hβ ht0
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  obtain ⟨h1, h2⟩ := d56_heis_diff H K hH t
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hc
  · linarith
  · rw [abs_of_pos ht0] at h2
    nlinarith [mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ 4 * ‖H‖ * t)]

/-- Splitting `K = K_W + (K - K_W)` in a commutator bound. -/
theorem p6_comm_heis (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖)
    {D Q : G →L[ℂ] G} (hD : ‖D‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) {H K KW : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {e₁ P : ℝ} (hcut : ‖K - KW‖ ≤ e₁) (τ : ℝ)
    (hKW : ‖(D * φ (heis H KW τ) - φ (heis H KW τ) * D) * Q‖ ≤ P) :
    ‖(D * φ (heis H K τ) - φ (heis H K τ) * D) * Q‖ ≤ P + 2 * e₁ := by
  have hsplit : heis H K τ = heis H KW τ + heis H (K - KW) τ := by
    rw [p6_heis_sub]
    abel
  rw [hsplit, p6_comm_add]
  refine (norm_add_le _ _).trans (add_le_add hKW ?_)
  calc _ ≤ 2 * ‖φ (heis H (K - KW) τ)‖ := p6_comm_crude hD hQ
    _ ≤ 2 * ‖heis H (K - KW) τ‖ := mul_le_mul_of_nonneg_left (hφ _) (by norm_num)
    _ = 2 * ‖K - KW‖ := by rw [norm_heis_eq hH]
    _ ≤ 2 * e₁ := mul_le_mul_of_nonneg_left hcut (by norm_num)

/-- The commutator of the integrand of the time-domain formula: at most
`min(8‖H‖t, 2p + 2l t) / (β sinh(2πt/β))`, given `‖[D, φ(K(τ))] Q‖ ≤ p + l|τ|` for all `τ`. -/
theorem p6_pointwise (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖)
    {D Q : G →L[ℂ] G} (hD : ‖D‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) {H K : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (hK1 : ‖K‖ ≤ 1) {p l : ℝ}
    (hK : ∀ τ, ‖(D * φ (heis H K τ) - φ (heis H K τ) * D) * Q‖ ≤ p + l * |τ|)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    ‖(D * φ ((((β * Real.sinh (2 * Real.pi * t / β))⁻¹ : ℝ) : ℂ) •
            (heis H K t - heis H K (-t))) -
          φ ((((β * Real.sinh (2 * Real.pi * t / β))⁻¹ : ℝ) : ℂ) •
            (heis H K t - heis H K (-t))) * D) * Q‖ ≤
      (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (8 * ‖H‖ * t) (2 * p + 2 * l * t) := by
  have ht0 : 0 < t := ht
  have hc := p6_sinh_inv_nonneg hβ ht0
  rw [map_smul, h3_comm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hc
  · obtain ⟨-, h2⟩ := d56_heis_diff H K hH t
    rw [abs_of_pos ht0] at h2
    calc _ ≤ 2 * ‖φ (heis H K t - heis H K (-t))‖ := p6_comm_crude hD hQ
      _ ≤ 2 * ‖heis H K t - heis H K (-t)‖ := mul_le_mul_of_nonneg_left (hφ _) (by norm_num)
      _ ≤ 2 * (4 * ‖H‖ * ‖K‖ * t) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 8 * ‖H‖ * t := by
        nlinarith [mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ 8 * ‖H‖ * t)]
  · rw [p6_comm_sub]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hK t
    have h2 := hK (-t)
    rw [abs_neg, abs_of_pos ht0] at h2
    rw [abs_of_pos ht0] at h1
    linarith

/-! ### The commutator of the cut-off operator `K_W(τ)` on the reference space -/

/-- `‖[D, K_W(τ) ⊗ I] (Q_{5λ/2} ⊗ I)‖ ≤ 2 W β e^{-η n} (16 + 8 ε n (|τ| + β))`. -/
theorem p6_KW_comm {ι : Type*} [Fintype ι] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (A : ι → E →L[ℂ] E) (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) (hAb : ∀ a, HasBandwidth H₀ (A a) B)
    (hAdb : ∀ a, HasBandwidth H₀ (star (A a)) B)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    [CompleteSpace R] (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDA : ∀ a, (D * (A a).rTensor R - (A a).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDAd : ∀ a, (D * (star (A a)).rTensor R - (star (A a)).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1)
    (W : ℝ) (hW : 0 ≤ W) (τ : ℝ) :
    ‖(D * referenceLift (E := E) R
            (heis (H₀ + V) (ckgK β (Set.indicator (Set.Icc (-W) W) γ) (H₀ + V) A) τ) -
          referenceLift (E := E) R
            (heis (H₀ + V) (ckgK β (Set.indicator (Set.Icc (-W) W) γ) (H₀ + V) A) τ) * D) *
        (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
      2 * W * β * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * (|τ| + β)) := by
  have hH : IsSelfAdjoint (H₀ + V) := hH₀.add hV
  have hε0 : 0 ≤ ε := h3_eps_nonneg V hn hVn
  have he0 : 0 < Real.exp (-(eta lam B) * n) := Real.exp_pos _
  have hpair : ∀ a (s u : ℝ),
      ‖(D * (star (heis (H₀ + V) (A a) (s + τ)) * heis (H₀ + V) (A a) (u + τ)).rTensor R -
            (star (heis (H₀ + V) (A a) (s + τ)) * heis (H₀ + V) (A a) (u + τ)).rTensor R * D) *
          (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
        ‖A a‖ ^ 2 * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * |τ|) +
          4 * ‖A a‖ ^ 2 * ε * n * Real.exp (-(eta lam B) * n) * (|s| + |u|) := by
    intro a s u
    refine (d56_pair_comm H₀ V (A a) hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband (hAb a)
      (hAdb a) ‖A a‖ le_rfl R D hD hDH₀ hDV (hDA a) (hDAd a) (s + τ) (u + τ)).trans ?_
    have h1 : |s + τ| + |u + τ| ≤ |s| + |u| + 2 * |τ| := by
      linarith [abs_add_le s τ, abs_add_le u τ]
    have h2 : 0 ≤ ‖A a‖ ^ 2 * Real.exp (-(eta lam B) * n) * (4 * ε * n) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  refine (d56_window_comm (referenceLift (E := E) R) D _ β hβ γ hγm hγ (H₀ + V) hH A W hW τ
    (fun a => β * (‖A a‖ ^ 2 * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * |τ|) +
      2 * (4 * ‖A a‖ ^ 2 * ε * n * Real.exp (-(eta lam B) * n)) * β))
    (fun a ω => d56_filt_pair (referenceLift (E := E) R) D _ β hβ _ (p6_heis_cont (A a) τ)
      ⟨‖A a‖, fun s => (norm_heis_eq hH _ _).le⟩ _ _ (by positivity) (by positivity)
      (fun s u => hpair a s u) ω)).trans ?_
  have hsum : ∑ a, β * (‖A a‖ ^ 2 * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * |τ|) +
      2 * (4 * ‖A a‖ ^ 2 * ε * n * Real.exp (-(eta lam B) * n)) * β) =
      (∑ a, ‖A a‖ ^ 2) * (β * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * (|τ| + β))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsum]
  have hX : 0 ≤ β * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * (|τ| + β)) := by positivity
  calc 2 * W * ((∑ a, ‖A a‖ ^ 2) *
          (β * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * (|τ| + β))))
      ≤ 2 * W * (1 * (β * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * (|τ| + β)))) := by
        gcongr
    _ = 2 * W * β * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * (|τ| + β)) := by ring

/-! ### The constant and the final arithmetic -/

/-- The constant `C_β` of Proposition 5.6, for `‖H‖ ≤ k n`, `ε ≤ λ/4` and `η = η(λ, B)`. -/
noncomputable def p6_const (k lam η β : ℝ) : ℝ :=
  8 * k * β + (4 * (2 * k + 2 * (1 + η) / β) * β * (16 + 8 * (lam / 4) * β) + 4) * (1 + η) +
    32 * (2 * k + 2 * (1 + η) / β) * β ^ 2 * (lam / 4)

theorem p6_const_nonneg {k lam η β : ℝ} (hk : 0 ≤ k) (hlam : 0 ≤ lam) (hη : 0 ≤ η)
    (hβ : 0 < β) : 0 ≤ p6_const k lam η β := by
  unfold p6_const
  positivity

/-- Bounding the polynomial prefactors by `n³`. -/
theorem p6_final_arith {N h W ε ε₀ β η k w e : ℝ} (hN : 1 ≤ N) (hβ : 0 < β) (hη : 0 ≤ η)
    (hε : 0 ≤ ε) (hεε : ε ≤ ε₀) (he : 0 ≤ e) (hk : 0 ≤ k) (hw : 0 ≤ w) (hh : h ≤ k * N)
    (hW : W ≤ w * N) :
    8 * h * β * e + 2 * (2 * W * β * e * (16 + 8 * ε * N * β) + 2 * e) * (1 + η * N) +
        2 * (16 * W * β * e * ε * N) * β ≤
      (8 * k * β + (4 * w * β * (16 + 8 * ε₀ * β) + 4) * (1 + η) + 32 * w * β ^ 2 * ε₀) *
        N ^ 3 * e := by
  have hN0 : 0 ≤ N := by linarith
  have hN2 : N ≤ N ^ 2 := by nlinarith
  have hN3 : N ^ 2 ≤ N ^ 3 := by nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hN)]
  have hε₀ : 0 ≤ ε₀ := hε.trans hεε
  have t1 : h ≤ k * N ^ 3 := hh.trans (mul_le_mul_of_nonneg_left (hN2.trans hN3) hk)
  have t2a : W * (16 + 8 * ε * N * β) ≤ w * (16 + 8 * ε₀ * β) * N ^ 2 := by
    calc W * (16 + 8 * ε * N * β) ≤ (w * N) * (16 + 8 * ε₀ * N * β) := by gcongr
      _ = 16 * w * N + 8 * w * ε₀ * β * N ^ 2 := by ring
      _ ≤ 16 * w * N ^ 2 + 8 * w * ε₀ * β * N ^ 2 := by gcongr
      _ = w * (16 + 8 * ε₀ * β) * N ^ 2 := by ring
  have t2b : 4 * W * β * (16 + 8 * ε * N * β) + 4 ≤
      (4 * w * β * (16 + 8 * ε₀ * β) + 4) * N ^ 2 := by
    have h1 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left t2a (by positivity : (0 : ℝ) ≤ 4 * β)
    nlinarith
  have t2c : 1 + η * N ≤ (1 + η) * N := by nlinarith
  have t2 : (4 * W * β * (16 + 8 * ε * N * β) + 4) * (1 + η * N) ≤
      (4 * w * β * (16 + 8 * ε₀ * β) + 4) * (1 + η) * N ^ 3 := by
    calc _ ≤ ((4 * w * β * (16 + 8 * ε₀ * β) + 4) * N ^ 2) * ((1 + η) * N) :=
          mul_le_mul t2b t2c (by positivity) (by positivity)
      _ = _ := by ring
  have t3 : W * ε * N ≤ w * ε₀ * N ^ 3 := by
    calc W * ε * N ≤ (w * N) * ε₀ * N := by gcongr
      _ = w * ε₀ * N ^ 2 := by ring
      _ ≤ w * ε₀ * N ^ 3 := by gcongr
  have key : 8 * β * h + (4 * W * β * (16 + 8 * ε * N * β) + 4) * (1 + η * N) +
        32 * β ^ 2 * (W * ε * N) ≤
      8 * β * (k * N ^ 3) + (4 * w * β * (16 + 8 * ε₀ * β) + 4) * (1 + η) * N ^ 3 +
        32 * β ^ 2 * (w * ε₀ * N ^ 3) :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity)) t2)
      (mul_le_mul_of_nonneg_left t3 (by positivity))
  calc _ = e * (8 * β * h + (4 * W * β * (16 + 8 * ε * N * β) + 4) * (1 + η * N) +
        32 * β ^ 2 * (W * ε * N)) := by ring
    _ ≤ e * (8 * β * (k * N ^ 3) + (4 * w * β * (16 + 8 * ε₀ * β) + 4) * (1 + η) * N ^ 3 +
        32 * β ^ 2 * (w * ε₀ * N ^ 3)) := mul_le_mul_of_nonneg_left key he
    _ = _ := by ring

/-! ### The commutator of the coherent term -/

/-- The cut-off error `‖K - K_W‖ ≤ e^{-η n}` for `W = 2‖H‖ + 2(1 + η) n/β`. -/
theorem p6_cut {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E)
    (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) (η : ℝ) (hη : 0 ≤ η) (n : ℕ) (hN : (1 : ℝ) ≤ n) (W : ℝ)
    (hW : W = 2 * ‖H‖ + 2 * (1 + η) * n / β) :
    ‖ckgK β γ H A - ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A‖ ≤ Real.exp (-η * n) := by
  have hW2 : 2 * ‖H‖ ≤ W := by
    rw [hW]
    have : 0 ≤ 2 * (1 + η) * n / β := by positivity
    linarith
  refine (d56_cutoff β hβ γ hγm hγ H hH A hA W hW2
    fun a ω hω => d56_oft_tail β hβ H (A a) hH ω hω).trans (Real.exp_le_exp.mpr ?_)
  have hβne : β ≠ 0 := hβ.ne'
  have hsub : W - 2 * ‖H‖ = 2 * (1 + η) * n / β := by rw [hW]; ring
  have hsq : β ^ 2 * (W - 2 * ‖H‖) ^ 2 / 2 = 2 * (1 + η) ^ 2 * (n : ℝ) ^ 2 := by
    rw [hsub]
    field_simp
  rw [hsq]
  have h1 : η * n ≤ (1 + η) ^ 2 * n :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg η]) (by linarith)
  have h2 : (1 + η) ^ 2 * (n : ℝ) ≤ (1 + η) ^ 2 * n ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have h3 := mul_nonneg (sq_nonneg (1 + η)) (sq_nonneg (n : ℝ))
  nlinarith

/-- The commutator bound for the coherent term on the reference space. -/
theorem p6_comm_B {ι : Type*} [Fintype ι] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (A : ι → E →L[ℂ] E) (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) (hAb : ∀ a, HasBandwidth H₀ (A a) B)
    (hAdb : ∀ a, HasBandwidth H₀ (star (A a)) B)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    [CompleteSpace R] (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDA : ∀ a, (D * (A a).rTensor R - (A a).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDAd : ∀ a, (D * (star (A a)).rTensor R - (star (A a)).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ) (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1)
    (k : ℝ) (hk0 : 0 ≤ k) (hk : ‖H₀ + V‖ ≤ k * n) :
    ‖(D * referenceLift (E := E) R (ckgCoherent β γ (H₀ + V) A) -
          referenceLift (E := E) R (ckgCoherent β γ (H₀ + V) A) * D) *
        (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
      p6_const k lam (eta lam B) β * (n : ℝ) ^ 3 * Real.exp (-(eta lam B) * n) := by
  have hH : IsSelfAdjoint (H₀ + V) := hH₀.add hV
  have hε0 : 0 ≤ ε := h3_eps_nonneg V hn hVn
  have hη : 0 ≤ eta lam B := by
    unfold eta
    have := Real.log_pos one_lt_two
    positivity
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he0 : 0 < Real.exp (-(eta lam B) * n) := Real.exp_pos _
  have hφ : ∀ X : E →L[ℂ] E, ‖referenceLift (E := E) R X‖ ≤ ‖X‖ := fun X => norm_rTensor_le R X
  have hQ : ‖(specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤ 1 :=
    (norm_rTensor_le R _).trans (norm_specProj_le _ _)
  have hK1 := d56_K_norm β hβ γ hγm hγ (H₀ + V) hH A hA
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 2 * ‖H₀ + V‖ + 2 * (1 + eta lam B) * n / β := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hcut := p6_cut β hβ γ hγm hγ (H₀ + V) hH A hA (eta lam B) hη n hN W hW
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 * W * β * Real.exp (-(eta lam B) * n) * (16 + 8 * ε * n * β) +
      2 * Real.exp (-(eta lam B) * n) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 16 * W * β * Real.exp (-(eta lam B) * n) * ε * n := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hKτ : ∀ τ : ℝ, ‖(D * referenceLift (E := E) R (heis (H₀ + V) (ckgK β γ (H₀ + V) A) τ) -
        referenceLift (E := E) R (heis (H₀ + V) (ckgK β γ (H₀ + V) A) τ) * D) *
        (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤ p + l * |τ| := fun τ =>
    (p6_comm_heis _ hφ hD hQ hH hcut τ (p6_KW_comm H₀ V hH₀ hV n hn B lam ε hB hlam hBn hVn hε
      hband A hA hAb hAdb R D hD hDH₀ hDV hDA hDAd β hβ γ hγm hγ W hW0 τ)).trans
      (le_of_eq (by rw [hp, hl]; ring))
  have hB' : ckgCoherent β γ (H₀ + V) A = _ :=
    d56_coherent_time (H₀ + V) β hβ (d56_heis_expand (H₀ + V) hH).1
      (d56_heis_expand (H₀ + V) hH).2 (ckgK β γ (H₀ + V) A)
  obtain ⟨hgi, hgle⟩ := d56_cut_bound β (eta lam B * n) (8 * ‖H₀ + V‖) (2 * p) (2 * l) hβ
    (by positivity) (by positivity) (by positivity) (by positivity)
  rw [hB']
  refine (d56_comm_integral (referenceLift (E := E) R) D _ _ _ hgi
    fun t ht => p6_pointwise _ hφ hD hQ hH hK1 hKτ hβ t ht).trans (hgle.trans ?_)
  have hx : Real.exp (-(eta lam B * n)) = Real.exp (-(eta lam B) * n) := by rw [neg_mul]
  have hw0 : 0 ≤ 2 * k + 2 * (1 + eta lam B) / β := by positivity
  have hWw : W ≤ (2 * k + 2 * (1 + eta lam B) / β) * n := by
    calc W = 2 * ‖H₀ + V‖ + 2 * (1 + eta lam B) / β * n := by rw [hW]; ring
      _ ≤ 2 * (k * n) + 2 * (1 + eta lam B) / β * n := by linarith
      _ = _ := by ring
  rw [hx, hp, hl]
  unfold p6_const
  exact p6_final_arith hN hβ hη hε0 hε he0.le hk0 hw0 hk hWw

/-! ### Proposition 5.6 -/

/-- A single operator on at most `r_*` qubits has `H₀`-bandwidth `max(1, r_* Δ)`. -/
theorem p6_band_one {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ rs : ℕ) (hinc : C.IncidenceLe Δ)
    (T : Qubits n →L[ℂ] Qubits n) (St : Finset (Fin n)) (hT : SupportedOn T St)
    (hSt : St.card ≤ rs) : HasBandwidth (checkHam C) T (max 1 ((rs : ℝ) * Δ)) := by
  have h := tq_band C Δ rs hinc (fun _ : Unit => T) (fun _ => St) (fun _ => ⟨hT, hSt⟩)
  simpa using h

/-- **Proposition 5.6** (CKG coherent part from the energy-basis formula) on `n` qubits: there is an
absolute constant `C`, and for fixed `Δ, r, r_A, s, d₀, β > 0` a constant `C_β`, such that in the
setting of Proposition 5.5, for every measurable weight `γ : ℝ → [0, 1]`, the coherent term `B_γ` of
[CKG25, Lemma II.1] satisfies `‖B_γ‖ ≤ C log(2 + β ‖H‖)` and, for every decoded observable `D` of a
contraction, `‖[D, B_γ] Q_{5λ/2}‖ ≤ C_β n³ e^{-η n}`. -/
theorem prop_5_6_proof : ∃ Cc : ℝ, 0 ≤ Cc ∧
    ∀ (Δ r rA : ℕ) (s d₀ β : ℝ), 0 < s → 0 < d₀ → 0 < β → ∃ Cβ : ℝ, 0 ≤ Cβ ∧
    ∀ (n mX mZ : ℕ) (C : CSSCode n mX mZ) (E : C.MinWeightReps),
      C.IncidenceLe Δ → C.Sound s → C.DistAtLeast (d₀ * n) →
      10 * (((max r rA : ℕ) : ℝ) * Δ / s + (max r rA : ℕ)) / d₀ < n →
      max 1 (((max r rA : ℕ) : ℝ) * Δ) ≤ s * d₀ / 80 * n →
    ∀ (κ : Type) [Fintype κ] (v : κ → Qubits n →L[ℂ] Qubits n) (Sv : κ → Finset (Fin n)),
      (∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ r) → IsSelfAdjoint (∑ j, v j) →
    ∀ ε : ℝ, ‖∑ j, v j‖ ≤ ε * n → ε ≤ s * d₀ / 80 / 4 →
    ∀ (ι : Type) [Fintype ι] (A : ι → Qubits n →L[ℂ] Qubits n), IsJumpFamily A →
      (∀ a, ∃ Sa : Finset (Fin n), SupportedOn (A a) Sa ∧ Sa.card ≤ rA) →
    ∀ γ : ℝ → ℝ, Measurable γ → (∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) →
      ‖ckgCoherent β γ (checkHam C + ∑ j, v j) A‖ ≤
          Cc * Real.log (2 + β * ‖checkHam C + ∑ j, v j‖) ∧
      ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
        (Ao : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)), ‖Ao‖ ≤ 1 →
          ‖(ampl (C.decChanDual E) R Ao *
                (ckgCoherent β γ (checkHam C + ∑ j, v j) A).rTensor R -
              (ckgCoherent β γ (checkHam C + ∑ j, v j) A).rTensor R *
                ampl (C.decChanDual E) R Ao) *
              (specProj (checkHam C + ∑ j, v j) (5 * (s * d₀ / 80) / 2 * n)).rTensor R‖ ≤
            Cβ * (n : ℝ) ^ 3 *
              Real.exp (-(eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) * n) := by
  refine ⟨2, by norm_num, fun Δ r rA s d₀ β hs hd₀ hβ => ?_⟩
  have hlam : 0 < s * d₀ / 80 := by positivity
  have hBw : 0 < max 1 (((max r rA : ℕ) : ℝ) * Δ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hη : 0 ≤ eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) := by
    unfold eta
    have := Real.log_pos one_lt_two
    positivity
  have hk0 : 0 ≤ (Δ : ℝ) + s * d₀ / 80 / 4 := by positivity
  refine ⟨p6_const ((Δ : ℝ) + s * d₀ / 80 / 4) (s * d₀ / 80)
    (eta (s * d₀ / 80) (max 1 (((max r rA : ℕ) : ℝ) * Δ))) β,
    p6_const_nonneg hk0 hlam.le hη hβ, ?_⟩
  intro n mX mZ C E hinc hsound hdist hn hBn κ _ v Sv hv hVsa ε hVn hε ι _ A hA hAloc γ hγm hγ
  have hn1 : 1 ≤ n := tq_one_le hs hd₀ hn
  have hH₀ := qb_checkHam_selfAdjoint C
  have hH : IsSelfAdjoint (checkHam C + ∑ j, v j) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) hH₀ hVsa
  have hA2 : ∑ a, ‖A a‖ ^ 2 ≤ 1 := hA.2
  refine ⟨?_, ?_⟩
  · have hK1 := d56_K_norm β hβ γ hγm hγ _ hH A hA2
    have hB' : ckgCoherent β γ (checkHam C + ∑ j, v j) A = _ :=
      d56_coherent_time _ β hβ (d56_heis_expand _ hH).1 (d56_heis_expand _ hH).2
        (ckgK β γ (checkHam C + ∑ j, v j) A)
    obtain ⟨hint, hle⟩ := d56_log_bound β ‖checkHam C + ∑ j, v j‖ hβ (norm_nonneg _)
    rw [hB']
    exact (norm_integral_le_of_norm_le hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => p6_norm_F hH hK1 hβ t ht)).trans hle
  · intro R _ _ _ Ao hAo
    have : CompleteSpace R := FiniteDimensional.complete ℂ R
    have hvr : ∀ j, SupportedOn (v j) (Sv j) ∧ (Sv j).card ≤ max r rA :=
      fun j => ⟨(hv j).1, (hv j).2.trans (le_max_left _ _)⟩
    obtain ⟨hD1, hDH₀, hDT⟩ :=
      css_decoded_props C E Δ (max r rA) hinc s d₀ hs hd₀ hsound hdist hn R Ao hAo
    have hDV := css_decoded_comm_sum C E Δ (max r rA) hinc s d₀ hs hd₀ hsound hdist hn R Ao hAo
      v Sv hvr
    obtain ⟨σ, hσ⟩ := hA.1
    have hAb : ∀ a, HasBandwidth (checkHam C) (A a) (max 1 (((max r rA : ℕ) : ℝ) * Δ)) :=
      fun a => by
        obtain ⟨Sa, hSa, hcard⟩ := hAloc a
        exact p6_band_one C Δ (max r rA) hinc (A a) Sa hSa (hcard.trans (le_max_right _ _))
    have hAdb : ∀ a, HasBandwidth (checkHam C) (star (A a))
        (max 1 (((max r rA : ℕ) : ℝ) * Δ)) := fun a => by
      rw [← hσ a]
      exact hAb (σ a)
    have hDA : ∀ a, (ampl (C.decChanDual E) R Ao * (A a).rTensor R -
        (A a).rTensor R * ampl (C.decChanDual E) R Ao) *
        (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 := fun a => by
      obtain ⟨Sa, hSa, hcard⟩ := hAloc a
      exact hDT (A a) Sa hSa (hcard.trans (le_max_right _ _))
    have hDAd : ∀ a, (ampl (C.decChanDual E) R Ao * (star (A a)).rTensor R -
        (star (A a)).rTensor R * ampl (C.decChanDual E) R Ao) *
        (specProj (checkHam C) (16 * (s * d₀ / 80) * n)).rTensor R = 0 := fun a => by
      rw [← hσ a]
      exact hDA (σ a)
    have hk : ‖checkHam C + ∑ j, v j‖ ≤ ((Δ : ℝ) + s * d₀ / 80 / 4) * n :=
      (d56_ham_norm C Δ hinc _ ε hVn).trans (by gcongr)
    have hband := tq_band C Δ (max r rA) hinc v Sv hvr
    exact p6_comm_B (checkHam C) (∑ j, v j) hH₀ hVsa n hn1 _ (s * d₀ / 80) ε hBw hlam hBn hVn hε
      hband A hA2 hAb hAdb R (ampl (C.decChanDual E) R Ao) hD1 hDH₀ hDV hDA hDAd β hβ γ hγm hγ
      _ hk0 hk

end PassiveMemory
