-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Proofs.CkgCoh_heis_expand
public import PassiveMemory.Proofs.CkgCoh_coherent_time
public import PassiveMemory.Proofs.CkgCoh_heis_diff
public import PassiveMemory.Proofs.CkgCoh_log_bound
public import PassiveMemory.Proofs.CkgCoh_comm_integral
public import PassiveMemory.Proofs.CkgCoh_oft_tail
public import PassiveMemory.Proofs.CkgCoh_pair_comm
public import PassiveMemory.Proofs.CkgCoh_ham_norm
public import PassiveMemory.Proofs.CkgCoh_K_norm
public import PassiveMemory.Proofs.CkgCoh_cut_bound
public import PassiveMemory.Proofs.CkgAlt_window_comm
public import PassiveMemory.Proofs.CkgAlt_cutoff
public import PassiveMemory.Proofs.CkgAlt_filt_pair
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Evolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The coherent part of the CKG samplers: the leaf statements

The proof of Proposition 5.6 (`‖B_γ‖ ≤ C log(2 + β‖H‖)` and `‖[D, B_γ] Q_{5λ/2}‖ ≤ C_β n³ e^{-η n}`)
is assembled from the statements below. Notation: `K = Σ_a ∫ γ(ω) Â^a(ω)† Â^a(ω) dω` (`ckgK`),
`K(t) = e^{itH} K e^{-itH}` (`heis H K t`), `f` the Gaussian filter (`ckgFilter`), `‖f‖₁ = ∫ |f|`,
`K_W` the operator `K` with `γ` restricted to `[-W, W]`, and `Ψ(X) = [D, φ(X)] Q` for an operator
`D`, a projection-like `Q` and a star algebra homomorphism `φ` (in the application `φ(X) = X ⊗ I`).

* `d56_K_norm`: `‖K‖ ≤ 1`.
* `d56_heis_expand`, `d56_coherent_time`: the time-domain formula
  `B_γ = ∫_0^∞ (K(t) - K(-t)) / (β sinh(2π t/β)) dt`.
* `d56_heis_diff`: `‖K(t) - K(-t)‖ ≤ min(2‖K‖, 4‖H‖‖K‖|t|)`.
* `d56_log_bound`, `d56_cut_bound`: the two scalar `sinh`-kernel integrals.
* `d56_comm_integral`: a commutator bound passes through the time integral.
* `d56_oft_tail`, `d56_cutoff`: the frequency cut-off `‖K - K_W‖ ≤ exp(-β²(W - 2‖H‖)²/2)`.
* `d56_pair_comm`, `d56_filt_pair`, `d56_window_comm`: the commutator bound for `K_W(t)`.
* `d56_ham_norm`: `‖H₀ + V‖ ≤ (Δ + ε) n`.
-/

public section

namespace PassiveMemory

open MeasureTheory
open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- `‖K‖ ≤ 1` (first step of the proof of Proposition 5.6). Each `∫ γ Â†Â` is a positive operator with
`⟨v, (∫ γ Â†Â) v⟩ = ∫ γ ‖Â v‖² ≤ ∫ ‖Â v‖² = ∫ f(t)² ‖A(t) v‖² dt ≤ ‖A‖² ‖v‖²`, by `0 ≤ γ ≤ 1` and
Plancherel (`lemma_5_3_a_api` with `F = heis H A`, bounded by `‖A‖` via `norm_heis_eq`, and
`gaussFilter_sq_integral`). Summing, `0 ≤ K` and `⟨v, K v⟩ ≤ Σ_a ‖A^a‖² ‖v‖² ≤ ‖v‖²`; a positive
operator has norm `sup ⟨v, K v⟩ / ‖v‖²`. -/
theorem d56_K_norm {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E)
    (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) : ‖ckgK β γ H A‖ ≤ 1 :=
  d56_K_norm_pf β hβ γ hγm hγ H hH A hA

/-- Spectral expansion of the Heisenberg evolution. In finite dimensions a self-adjoint `H` has a
finite spectrum, `eigProj H x = 0` off the spectrum, `Σ_x eigProj H x = 1`, and for every function
`g`, `cfc g H = Σ_x g(x) eigProj H x` (`cfc_congr` on the finite spectrum, `cfc_sum`, `cfc_smul`).
With `e^{±itH} = cfc (x ↦ e^{±itx}) H` this gives
`e^{itH} K e^{-itH} = Σ_{x, y} e^{i(x - y)t} 1{H = x} K 1{H = y}`. -/
theorem d56_heis_expand (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    (Function.support (eigProj H)).Finite ∧
      ∀ (K : E →L[ℂ] E) (t : ℝ), heis H K t = ∑ᶠ (x : ℝ) (y : ℝ),
        Complex.exp ((((x - y) * t : ℝ) : ℂ) * Complex.I) • (eigProj H x * K * eigProj H y) :=
  d56_heis_expand_pf H hH

/-- The time-domain form of the energy-basis coherent term (the time-integral formula of Section 5.3):
`(i/2) Σ_{x,y} tanh(β(x - y)/4) 1{H = x} K 1{H = y} = ∫_0^∞ (K(t) - K(-t)) / (β sinh(2πt/β)) dt`.
By the expansion (hypothesis `hexp`, a finite sum by `hfin`), `K(t) - K(-t)` has entries
`2i sin((x - y)t) 1{H = x} K 1{H = y}`; the integral passes through the finite sum, and the substitution
`u = 2πt/β` turns each scalar integral into `sinhKernel_integral` at `u = β(x - y)/(2π)`:
`(2i/β)(β/(2π))(π/2) tanh(β(x - y)/4) = (i/2) tanh(β(x - y)/4)`. Integrability of each scalar term
is `sinhKernel_integrable`. -/
theorem d56_coherent_time (H : E →L[ℂ] E) (β : ℝ) (hβ : 0 < β)
    (hfin : (Function.support (eigProj H)).Finite)
    (hexp : ∀ (K : E →L[ℂ] E) (t : ℝ), heis H K t = ∑ᶠ (x : ℝ) (y : ℝ),
      Complex.exp ((((x - y) * t : ℝ) : ℂ) * Complex.I) • (eigProj H x * K * eigProj H y))
    (K : E →L[ℂ] E) :
    (Complex.I / 2) • ∑ᶠ (x : ℝ) (y : ℝ),
        (Real.tanh (β * (x - y) / 4) : ℂ) • (eigProj H x * K * eigProj H y) =
      ∫ t in Set.Ioi (0 : ℝ), (((β * Real.sinh (2 * Real.pi * t / β))⁻¹ : ℝ) : ℂ) •
        (heis H K t - heis H K (-t)) :=
  d56_coherent_time_pf H β hβ hfin hexp K

/-- `‖K(t) - K(-t)‖ ≤ 2‖K‖` (both terms have norm `‖K‖`, `norm_heis_eq`) and
`‖K(t) - K(-t)‖ ≤ 4‖H‖‖K‖|t|`: `‖K(t) - K‖ = ‖[K, e^{itH}]‖ ≤ ‖[K, H]‖ |t| ≤ 2‖H‖‖K‖|t|`
(`duhamel_on_cut` with `Q = 1`), and the same for `-t`. -/
theorem d56_heis_diff (H K : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) :
    ‖heis H K t - heis H K (-t)‖ ≤ 2 * ‖K‖ ∧
      ‖heis H K t - heis H K (-t)‖ ≤ 4 * ‖H‖ * ‖K‖ * |t| :=
  d56_heis_diff_pf H K hH t

/-- The scalar bound behind `‖B_γ‖ ≤ 2 log(2 + β h)` (split at `t = β/(1 + βh)`). With
`x = 2πt/β` the integral is `(1/(2π)) ∫_0^∞ min(2, (2βh/π) x) / sinh x dx`. On `(0, 2π/(1 + βh))` use
`x ≤ sinh x` (`sinhKernel_self_le_sinh`): at most `2βh/(π(1 + βh)) ≤ 2/π`. On the rest use
`sinhKernel_tail`: at most `(1/π) log(1 + (1 + βh)/π) ≤ (1/π) log(2 + βh)`. Finally
`2/π ≤ (2/(π log 2)) log(2 + βh)`. Integrability: bounded near `0`, `sinhKernel_tail_integrable`. -/
theorem d56_log_bound (β h : ℝ) (hβ : 0 < β) (hh : 0 ≤ h) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min 2 (4 * h * t) ≤
        2 * Real.log (2 + β * h) :=
  d56_log_bound_pf β h hβ hh

/-- The scalar bound for the commutator (split at `t₀ = β e^{-x}`, `x = η n`). On `(0, t₀)`
use `min ≤ c t` and `sinh y ≥ y`: at most `c t₀/(2π)`. On `(t₀, ∞)` use `min ≤ a + b t`: the constant
part is `(a/(2π)) ∫_{2π e^{-x}}^∞ 1/sinh ≤ (a/(2π)) log(1 + e^x/π) ≤ a (1 + x)` (`sinhKernel_tail`),
and `∫_0^∞ t / (β sinh(2πt/β)) dt = (β/(4π²)) ∫_0^∞ y / sinh y dy ≤ β` (e.g. by
`g3_self_le_four_exp_mul_sinh`: `y / sinh y ≤ 4 e^{-y/2}`). -/
theorem d56_cut_bound (β x c a b : ℝ) (hβ : 0 < β) (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    IntegrableOn (fun t => (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (β * Real.sinh (2 * Real.pi * t / β))⁻¹ * min (c * t) (a + b * t) ≤
        c * β * Real.exp (-x) + a * (1 + x) + b * β :=
  d56_cut_bound_pf β x c a b hβ hx hc ha hb

/-- A commutator bound passes through the integral over `(0, ∞)`. The map
`X ↦ (D φ(X) - φ(X) D) Q` is a continuous linear map (`φ` is continuous: finite-dimensional domain),
so it commutes with the integral (`ContinuousLinearMap.integral_comp_comm`) when `F` is integrable on
`(0, ∞)`; then `norm_integral_le_of_norm_le`. If `F` is not integrable, the integral is `0` and the
right side is `≥ 0` (`g ≥ 0` on `(0, ∞)`). -/
theorem d56_comm_integral (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G)
    (F : ℝ → E →L[ℂ] E) (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioi 0))
    (hFg : ∀ t ∈ Set.Ioi (0 : ℝ), ‖(D * φ (F t) - φ (F t) * D) * Q‖ ≤ g t) :
    ‖(D * φ (∫ t in Set.Ioi (0 : ℝ), F t) - φ (∫ t in Set.Ioi (0 : ℝ), F t) * D) * Q‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), g t :=
  d56_comm_integral_pf φ D Q F g hg hFg

/-- The two-sided frequency tail (proof of Proposition 5.6): for `|ω| > 2‖H‖`,
`‖Â(ω)‖ ≤ ‖A‖ ‖f‖₁ (2π)^{-1/2} exp(-(β²/4)(|ω| - 2‖H‖)²)`. For `ω < -2‖H‖` apply `lemma_5_3_c_api`
with `n = 1`, `b = ‖H‖` (then `specProj H ‖H‖ = 1`) and `E_min = -‖H‖`. For `ω > 2‖H‖` use
`oft β H A ω = oft β (-H) A (-ω)` (substitute `t ↦ -t`; `f` is even and
`heis (-H) A t = heis H A (-t)`) and apply the first case to `-H`. -/
theorem d56_oft_tail (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ω : ℝ)
    (hω : 2 * ‖H‖ < |ω|) :
    ‖oft β H A ω‖ ≤ ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(β ^ 2 / 4 * (|ω| - 2 * ‖H‖) ^ 2)) :=
  d56_oft_tail_pf β hβ H A hH ω hω

/-- The frequency cut-off (proof of Proposition 5.6): `‖K - K_W‖ ≤ exp(-β²(W - 2‖H‖)²/2)`.
`K - K_W = Σ_a ∫_{|ω| > W} γ Â^a†Â^a` (both integrands integrable: `lemma_5_3_a_api` and bounded
measurable weights). By `htail`, `‖Â^a(ω)‖² ≤ ‖A^a‖² (‖f‖₁²/(2π)) e^{-(β²/2)(|ω| - 2‖H‖)²}` with
`‖f‖₁² = √(2π) β` (`gaussFilter_integral`, `f > 0`). With `∫_{a}^∞ e^{-β²v²/2} dv ≤
(√(π/2)/β) e^{-β²a²/2}` (`(a + u)² ≥ a² + u²`, `integral_gaussian_Ioi`) both tails give
`‖A^a‖² e^{-β²(W - 2‖H‖)²/2}`; sum with `Σ_a ‖A^a‖² ≤ 1`. -/
theorem d56_cutoff {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E)
    (hA : ∑ a, ‖A a‖ ^ 2 ≤ 1) (W : ℝ) (hW : 2 * ‖H‖ ≤ W)
    (htail : ∀ a ω, 2 * ‖H‖ < |ω| → ‖oft β H (A a) ω‖ ≤ ‖A a‖ * (∫ t : ℝ, |ckgFilter β t|) *
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(β ^ 2 / 4 * (|ω| - 2 * ‖H‖) ^ 2))) :
    ‖ckgK β γ H A - ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A‖ ≤
      Real.exp (-(β ^ 2 * (W - 2 * ‖H‖) ^ 2 / 2)) :=
  d56_cutoff_pf β hβ γ hγm hγ H hH A hA W hW htail

/-- The product commutator on the reference space (Lemma 5.1(c) at `j = 5/2 ≤ 9`, rescaled):
`‖[D, (S(t₁)† S(t₂)) ⊗ I] (Q_{5λ/2} ⊗ I)‖ ≤ c² (16 + 4 ε n (|t₁| + |t₂|)) e^{-η n}` for `‖S‖ ≤ c`.
Use `star (heis H S t) = heis H (star S) t` and apply `lemma_5_1_c_proof` on `E ⊗ R` to
`H₀ ⊗ I`, `V ⊗ I`, `S₁ = c⁻¹ S† ⊗ I`, `S₂ = c⁻¹ S ⊗ I` (the case `c = 0` is trivial), with
`specProj_rTensor`, `HasBandwidth.rTensor`, `norm_rTensor_le`, `ru_rTensor_exp` (so
`(heis H X t) ⊗ I = heis (H ⊗ I) (X ⊗ I) t`); see `prop_5_2_proof` for the same lift. -/
theorem d56_pair_comm (H₀ V S : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hSband : HasBandwidth H₀ S B) (hSdband : HasBandwidth H₀ (star S) B) (c : ℝ) (hS : ‖S‖ ≤ c)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDS : (D * S.rTensor R - S.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDSd : (D * (star S).rTensor R - (star S).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (t₁ t₂ : ℝ) :
    ‖(D * (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂).rTensor R -
          (star (heis (H₀ + V) S t₁) * heis (H₀ + V) S t₂).rTensor R * D) *
        (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
      c ^ 2 * (16 + 4 * ε * n * (|t₁| + |t₂|)) * Real.exp (-(eta lam B) * n) :=
  d56_pair_comm_pf H₀ V S hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hSband hSdband c hS R D hD
    hDH₀ hDV hDS hDSd t₁ t₂

/-- The commutator of one filtered product (paper: "expanding both Fourier integrals"):
`Ŷ(ω)† Ŷ(ω) = (2π)^{-1} ∫∫ e^{iω(s - u)} f(s) f(u) F(s)† F(u) ds du` for `Ŷ = filtTransform β F`.
Since `X ↦ (D φ(X) - φ(X) D) Q` is continuous and linear, its value is bounded by
`(2π)^{-1} ∫∫ |f(s) f(u)| (m + l(|s| + |u|)) = (‖f‖₁²/(2π)) (m + 2 l ∫|s||f|/‖f‖₁)
≤ (β/√(2π)) (m + 2 l β) ≤ β (m + 2 l β)` (`gaussFilter_integral`, `gaussFilter_abs_moment_le`). -/
theorem d56_filt_pair (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G)) (D Q : G →L[ℂ] G) (β : ℝ)
    (hβ : 0 < β) (F : ℝ → E →L[ℂ] E) (hFc : Continuous F) (hFb : ∃ M : ℝ, ∀ s, ‖F s‖ ≤ M)
    (m l : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hpair : ∀ s u : ℝ,
      ‖(D * φ (star (F s) * F u) - φ (star (F s) * F u) * D) * Q‖ ≤ m + l * (|s| + |u|))
    (ω : ℝ) :
    ‖(D * φ (star (filtTransform β F ω) * filtTransform β F ω) -
          φ (star (filtTransform β F ω) * filtTransform β F ω) * D) * Q‖ ≤
      β * (m + 2 * l * β) :=
  d56_filt_pair_pf φ D Q β hβ F hFc hFb m l hm hl hpair ω

/-- The commutator of the evolved cut-off operator `K_W(t)`: `e^{itH} (·) e^{-itH}` is a continuous
linear map, so `K_W(t) = Σ_a ∫ γ_W(ω) e^{itH} Â^a(ω)† Â^a(ω) e^{-itH} dω`, and
`e^{itH} Â(ω)† Â(ω) e^{-itH} = Ŷ(ω)† Ŷ(ω)` with `Ŷ(ω) = e^{itH} Â(ω) e^{-itH} =
filtTransform β (s ↦ heis H A (s + t)) ω` (`heis H (heis H A s) t = heis H A (s + t)`). The commutator
map passes through the sum and the `ω`-integral; with `0 ≤ γ_W ≤ 1` supported in `[-W, W]` and
hypothesis `hc` the bound is `Σ_a 2W c_a`. (`ω ↦ Â(ω)` is continuous, so the integrand is
integrable on `[-W, W]`.) -/
theorem d56_window_comm {ι : Type*} [Fintype ι] (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G))
    (D Q : G →L[ℂ] G) (β : ℝ) (hβ : 0 < β) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (A : ι → E →L[ℂ] E)
    (W : ℝ) (hW : 0 ≤ W) (t : ℝ) (c : ι → ℝ)
    (hc : ∀ a ω,
      ‖(D * φ (star (filtTransform β (fun s => heis H (A a) (s + t)) ω) *
            filtTransform β (fun s => heis H (A a) (s + t)) ω) -
          φ (star (filtTransform β (fun s => heis H (A a) (s + t)) ω) *
            filtTransform β (fun s => heis H (A a) (s + t)) ω) * D) * Q‖ ≤ c a) :
    ‖(D * φ (heis H (ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A) t) -
          φ (heis H (ckgK β (Set.indicator (Set.Icc (-W) W) γ) H A) t) * D) * Q‖ ≤
      2 * W * ∑ a, c a :=
  d56_window_comm_pf φ D Q β hβ γ hγm hγ H hH A W hW t c hc

/-- `‖H₀ + V‖ ≤ (Δ + ε) n`: by `app_b_check_bounds_proof`, `0 ≤ ⟨x, H₀ x⟩ ≤ Δ n ‖x‖²` for the
self-adjoint `H₀ = checkHam C` (`qb_checkHam_selfAdjoint`), so `‖H₀‖ ≤ Δ n` (the norm of a positive
operator is the supremum of its numerical range); then the triangle inequality. -/
theorem d56_ham_norm {n mX mZ : ℕ} (C : CSSCode n mX mZ) (Δ : ℕ) (hinc : C.IncidenceLe Δ)
    (V : Qubits n →L[ℂ] Qubits n) (ε : ℝ) (hV : ‖V‖ ≤ ε * n) :
    ‖checkHam C + V‖ ≤ (Δ + ε) * n :=
  d56_ham_norm_pf C Δ hinc V ε hV

end PassiveMemory
