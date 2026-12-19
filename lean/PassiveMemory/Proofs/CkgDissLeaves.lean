-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.CkgApi
public import PassiveMemory.Proofs.CkgDiss_oft_regular
public import PassiveMemory.Proofs.CkgDiss_ampl_eq
public import PassiveMemory.Proofs.CkgDiss_cs
public import PassiveMemory.Proofs.CkgDiss_plancherel_quad
public import PassiveMemory.Proofs.CkgDiss_filt_rTensor
public import PassiveMemory.Proofs.CkgDiss_comm_lift
public import PassiveMemory.Proofs.CkgDiss_second_pointwise
public import PassiveMemory.Proofs.CkgDiss_int_bound
public import PassiveMemory.Proofs.CkgDiss_split
public import PassiveMemory.Defs.Operators
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The dissipative part of the CKG samplers: analytic steps

The steps of the proof of Proposition 5.5, each stated on its own with explicit hypotheses:

* `d55_oft_regular`: the operator Fourier transform `Â(ω)` is continuous in `ω`, bounded by
  `‖A‖ ‖f‖₁ (2π)^{-1/2}`, and `γ(ω) ‖Â(ω)‖` is integrable;
* `d55_ampl_eq`: the ampliation `(Φ_γ† ⊗ id_R)(D)` as one integral of operators on `E ⊗ R`;
* `d55_split`: integrability of the pieces, and the splittings used for the norm bound and (in
  commutator form) for the window bound, for an abstract space `G` and a star homomorphism `φ`;
* `d55_cs`: operator Cauchy–Schwarz for `Σ_a ∫ γ X_a† Z Y_a`;
* `d55_plancherel_quad`: the quadratic form `∫ γ ‖F̂(ω) v‖²` through Plancherel;
* `d55_filt_rTensor`: the filtered transform commutes with `· ⊗ I` and with commutators;
* `d55_comm_lift`: Lemma 5.1(b) on `E ⊗ R`, rescaled by `‖A‖`;
* `d55_second_pointwise`: the pointwise bound on the second term `[D, Â†] Â Q_{5λ/2}`;
* `d55_int_bound`: integrating a pointwise bound of the form `k₁ g + k₂ g^{1/2}`.
-/

public section

namespace PassiveMemory

open scoped TensorProduct InnerProductSpace
open MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

/-- Regularity of the operator Fourier transform.
Proof. (1) Continuity: `continuous_of_dominated` for `ω ↦ ∫ e^{-iωt} f(t) A(t) dt`, with the
integrable bound `‖A‖ f(t)` (`norm_heis_eq`, `gaussFilter_integrable`). (2) The bound:
`norm_integral_le_integral_norm`, `‖e^{-iωt}‖ = 1`, `‖A(t)‖ = ‖A‖`. (3) Integrability: Corollary 5.4
(`cor_5_4_api`) with `n = 1`, `b = ε = ‖H‖` and `p = 1`, where `specProj H ‖H‖ = 1` because the
spectrum of `H` lies in `[-‖H‖, ‖H‖]` (`cfc_congr`, `cfc_const_one`) and
`-‖H‖ ‖v‖² ≤ Re ⟨v, H v⟩`. -/
theorem d55_oft_regular (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (γ : ℝ → ℝ) (hγ : γ = gammaG β ∨ γ = gammaM β) :
    Continuous (oft β H A) ∧
      (∀ ω, ‖oft β H A ω‖ ≤
        ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹) ∧
      Integrable (fun ω => γ ω * ‖oft β H A ω‖) :=
  d55_oft_regular_pf β hβ H A hH γ hγ

/-- The ampliated adjoint dissipator as one integral over `E ⊗ R` (with `Ĵ = Â^a(ω) ⊗ I`):
`(Φ_γ† ⊗ id_R)(D) = Σ_a ∫ γ (Ĵ† D Ĵ - ½ ((Â†Â ⊗ I) D + D (Â†Â ⊗ I)))`.
Proof. `ampl_sum_left`; for each `a`, `ContinuousLinearMap.integral_apply` (by `hint`) turns
`(∫ F) X` into `∫ F(ω) X`; then `h3_ampl_eq`, `h3_amplF_integral` (its hypothesis follows from
`hint` by applying the continuous evaluation at `X`), `h3_amplF_smul`, `h3_amplF_sub`,
`h3_amplF_add`, `h3_amplF_sandwich` (with `adjoint (star J) = J`), `h3_amplF_left`,
`h3_amplF_right` (Proofs/FilteredBounds). Note: `Integrable` does not elaborate directly for
functions with values in the operators of `E ⊗ R`; obtain any such integrability by
instantiating a lemma stated for an abstract space `G` (as `h3_comp_integral` is used there). -/
theorem d55_ampl_eq {ι : Type*} [Fintype ι] (β : ℝ) (γ : ℝ → ℝ) (H : E →L[ℂ] E)
    (A : ι → E →L[ℂ] E)
    (hint : ∀ a, Integrable (fun ω => (γ ω : ℂ) •
      LinearMap.toContinuousLinearMap (lindbladTermDual (oft β H (A a) ω))))
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    ampl (ckgDissipatorDual β γ H A) R D =
      ∑ a, ∫ ω, (γ ω : ℂ) • ((star (oft β H (A a) ω)).rTensor R * D *
          (oft β H (A a) ω).rTensor R -
        (1 / 2 : ℂ) • ((star (oft β H (A a) ω) * oft β H (A a) ω).rTensor R * D +
          D * (star (oft β H (A a) ω) * oft β H (A a) ω).rTensor R)) :=
  d55_ampl_eq_pf β γ H A hint R D

/-- Integrability and the two splittings of `Σ_a ∫ γ (φ(J)† D φ(J) - ½ {φ(J†J), D})`, for a
continuous star homomorphism `φ` (used with `φ = referenceLift R`, `φ(X) = X ⊗ I`).
Proof. Each integrand is continuous in `ω` (`hcont`, `hφ`, `hγc`, `continuous_star`) and has norm
at most `const · γ(ω) ‖J_a(ω)‖` (`hbd`, `hφn`, `norm_star`), which is integrable (`hmass`); so
`Integrable.mono'`. For the superoperator integrand, `toContinuousLinearMap (lindbladTermDual J)`
equals a combination of `ContinuousLinearMap.mul` maps (continuous in `J`), of norm `≤ 2 ‖J‖²`.
The identities: `integral_sub`, `integral_smul`, the exchanges of `· * D`, `D * ·`, `· * P`
with the integral (`ContinuousLinearMap.integral_comp_comm` for `mul ℂ _` and its flip),
`Finset.sum_sub_distrib`, and pointwise
`J†DJ - ½J†JD - ½DJ†J = ½ J†[D, J] - ½ [D, J†] J` (`map_mul`, `noncomm_ring`). -/
theorem d55_split {ι : Type*} [Fintype ι] (φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hφ : Continuous φ) (hφn : ∀ X, ‖φ X‖ ≤ ‖X‖) (γ : ℝ → ℝ) (hγc : Continuous γ)
    (hγ0 : ∀ ω, 0 ≤ γ ω) (J : ι → ℝ → E →L[ℂ] E) (c : ι → ℝ) (hcont : ∀ a, Continuous (J a))
    (hbd : ∀ a ω, ‖J a ω‖ ≤ c a) (hmass : ∀ a, Integrable (fun ω => γ ω * ‖J a ω‖))
    (D P : G →L[ℂ] G) :
    (∀ a, Integrable (fun ω => (γ ω : ℂ) •
      LinearMap.toContinuousLinearMap (lindbladTermDual (J a ω)))) ∧
    (∀ a (Z : G →L[ℂ] G),
      Integrable (fun ω => (γ ω : ℂ) • (φ (star (J a ω)) * Z * φ (J a ω)))) ∧
    (∀ a, Integrable (fun ω => (γ ω : ℂ) • (φ (star (J a ω)) *
      ((D * φ (J a ω) - φ (J a ω) * D) * P)))) ∧
    (∀ a, Integrable (fun ω => (γ ω : ℂ) • ((D * φ (star (J a ω)) - φ (star (J a ω)) * D) *
      (φ (J a ω) * P)))) ∧
    ∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * D * φ (J a ω) -
        (1 / 2 : ℂ) • (φ (star (J a ω) * J a ω) * D + D * φ (star (J a ω) * J a ω))) =
      (∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * D * φ (J a ω))) -
        (1 / 2 : ℂ) • ((∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * φ (J a ω))) * D +
          D * ∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * φ (J a ω))) ∧
    (∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) * D * φ (J a ω) -
        (1 / 2 : ℂ) • (φ (star (J a ω) * J a ω) * D + D * φ (star (J a ω) * J a ω)))) * P =
      (1 / 2 : ℂ) • (∑ a, ∫ ω, (γ ω : ℂ) • (φ (star (J a ω)) *
          ((D * φ (J a ω) - φ (J a ω) * D) * P))) -
        (1 / 2 : ℂ) • (∑ a, ∫ ω, (γ ω : ℂ) • ((D * φ (star (J a ω)) - φ (star (J a ω)) * D) *
          (φ (J a ω) * P))) :=
  d55_split_pf φ hφ hφn γ hγc hγ0 J c hcont hbd hmass D P

/-- Operator Cauchy–Schwarz: `‖Σ_a ∫ γ X_a† Z Y_a‖ ≤ ‖Z‖ √(c_X c_Y)` when the quadratic forms
`Σ_a ∫ γ ‖X_a u‖²` and `Σ_a ∫ γ ‖Y_a v‖²` are at most `c_X ‖u‖²` and `c_Y ‖v‖²`.
Proof. Bound `|⟨u, M v⟩|` for `M` the left side: `⟨u, ∫ F⟩ = ∫ ⟨u, F⟩` (`integral_inner`),
`⟨u, X† Z Y v⟩ = ⟨X u, Z Y v⟩` (`adjoint_inner_left`), so
`|⟨u, M v⟩| ≤ ‖Z‖ Σ_a ∫ γ ‖X_a u‖ ‖Y_a v‖ ≤ ‖Z‖ (Σ∫ γ‖X_a u‖²)^{1/2} (Σ∫ γ‖Y_a v‖²)^{1/2}`
(pointwise `xy ≤ (s x² + y²/s)/2`, integrate, optimise `s`; or `integral_mul_le_Lp_mul_Lq` and the
finite Cauchy–Schwarz `inner_mul_le_norm_mul_norm`); conclude with
`ContinuousLinearMap.opNorm_le_bound` and `u = M v`. -/
theorem d55_cs {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (hγ : ∀ ω, 0 ≤ γ ω)
    (X Xd Y : ι → ℝ → G →L[ℂ] G) (hXd : ∀ a ω, Xd a ω = star (X a ω)) (Z : G →L[ℂ] G)
    (cX cY : ℝ) (hcX : 0 ≤ cX) (hcY : 0 ≤ cY)
    (hXi : ∀ a u, Integrable (fun ω => γ ω * ‖X a ω u‖ ^ 2))
    (hYi : ∀ a v, Integrable (fun ω => γ ω * ‖Y a ω v‖ ^ 2))
    (hX : ∀ u, ∑ a, ∫ ω, γ ω * ‖X a ω u‖ ^ 2 ≤ cX * ‖u‖ ^ 2)
    (hY : ∀ v, ∑ a, ∫ ω, γ ω * ‖Y a ω v‖ ^ 2 ≤ cY * ‖v‖ ^ 2)
    (hXY : ∀ a, Integrable (fun ω => (γ ω : ℂ) • (Xd a ω * Z * Y a ω))) :
    ‖∑ a, ∫ ω, (γ ω : ℂ) • (Xd a ω * Z * Y a ω)‖ ≤ ‖Z‖ * Real.sqrt (cX * cY) :=
  d55_cs_pf γ hγ X Xd Y hXd Z cX cY hcX hcY hXi hYi hX hY hXY

/-- The Plancherel quadratic form: for `F` continuous and bounded with `‖F(t)‖ ≤ c₀ + c₁ |t|`,
and a measurable weight `0 ≤ γ ≤ 1`, `∫ γ ‖F̂(ω) v‖² ≤ (c₀ + c₁ β/2)² ‖v‖²`.
Proof. Lemma 5.3(a) (`lemma_5_3_a_api`) gives integrability of `F̂†F̂` and
`∫ F̂†F̂ = ∫ f² F†F`; pair with `v` (`integral_inner`, `adjoint_inner_right`):
`∫ ‖F̂ v‖² = ∫ f(t)² ‖F(t) v‖² dt ≤ ‖v‖² ∫ f² (c₀ + c₁|t|)²`. Expand and use `∫ f² = 1`
(`gaussFilter_sq_integral`), `∫ f² t² = β²/4` (`gaussFilter_second_moment`) and
`∫ f² |t| ≤ β/2` (from `|t| ≤ t²/β + β/4`). Finally `γ ≤ 1` (`integral_mono`, `Integrable.mono`
with `γ` measurable). -/
theorem d55_plancherel_quad (β : ℝ) (hβ : 0 < β) (F : ℝ → G →L[ℂ] G) (hF : Continuous F)
    (M c₀ c₁ : ℝ) (hM : ∀ t, ‖F t‖ ≤ M) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hlin : ∀ t, ‖F t‖ ≤ c₀ + c₁ * |t|) (γ : ℝ → ℝ) (hγm : Measurable γ)
    (hγ : ∀ ω, 0 ≤ γ ω ∧ γ ω ≤ 1) (v : G) :
    Integrable (fun ω => γ ω * ‖filtTransform β F ω v‖ ^ 2) ∧
      ∫ ω, γ ω * ‖filtTransform β F ω v‖ ^ 2 ≤ (c₀ + c₁ * β / 2) ^ 2 * ‖v‖ ^ 2 :=
  d55_plancherel_quad_pf β hβ F hF M c₀ c₁ hM hc₀ hc₁ hlin γ hγm hγ v

/-- The filtered transform of `t ↦ A(t) ⊗ I` and of `t ↦ [D, A(t) ⊗ I] P` on `E ⊗ R`.
Proof. `t ↦ A(t)` is continuous (`NormedSpace.exp` is continuous) with `‖A(t)‖ = ‖A‖`
(`norm_heis_eq`); `· ⊗ I` is the continuous star homomorphism `referenceLift` with
`‖X ⊗ I‖ ≤ ‖X‖` (`norm_rTensor_le`). The integrand `e^{-iωt} f(t) • A(t)` is integrable (bound
`‖A‖ f(t)`, `gaussFilter_integrable`), so the continuous linear maps `X ↦ X ⊗ I` and
`X ↦ [D, X ⊗ I] P` commute with the integral (`ContinuousLinearMap.integral_comp_comm`) and with
the scalar `(2π)^{-1/2}`. -/
theorem d55_filt_rTensor (β : ℝ) (hβ : 0 < β) (H A : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D P : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) :
    Continuous (fun t : ℝ => (heis H A t).rTensor R) ∧
      (∀ t : ℝ, ‖(heis H A t).rTensor R‖ ≤ ‖A‖) ∧
      ∀ ω : ℝ, filtTransform β (fun t => (heis H A t).rTensor R) ω = (oft β H A ω).rTensor R ∧
        filtTransform β (fun t => (D * (heis H A t).rTensor R - (heis H A t).rTensor R * D) * P) ω =
          (D * (oft β H A ω).rTensor R - (oft β H A ω).rTensor R * D) * P :=
  d55_filt_rTensor_pf β hβ H A hH R D P

/-- Lemma 5.1(b) on `E ⊗ R` for a jump operator of any norm.
Proof. Trivial for `A = 0`. Otherwise apply `lemma_5_1_b_proof` on `E ⊗ R` to
`S = (A/‖A‖) ⊗ I`, `H₀ ⊗ I`, `V ⊗ I` exactly as in `h3_window` (Proofs/FilteredBounds):
`specProj_rTensor`, `HasBandwidth.rTensor` (bandwidth is invariant under scalar multiples),
`norm_rTensor_le` for `‖V ⊗ I‖ ≤ ε n`, `h3_heis_map` with `referenceLift` for
`heis (H ⊗ I) (S ⊗ I) t = heis H S t ⊗ I`; then multiply by `‖A‖`. -/
theorem d55_comm_lift (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hAband : HasBandwidth H₀ A B)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDA : (D * A.rTensor R - A.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (t j : ℝ) (hj₀ : 0 ≤ j) (hj : j ≤ 12) :
    ‖(D * (heis (H₀ + V) A t).rTensor R - (heis (H₀ + V) A t).rTensor R * D) *
        (specProj (H₀ + V) (j * lam * n)).rTensor R‖ ≤
      ‖A‖ * ((6 + 4 * ε * n * |t|) * Real.exp (-(eta lam B) * n)) :=
  d55_comm_lift_pf H₀ V A hH₀ hV n hn B lam ε hB hlam hBn hVn hε hband hAband R D hD hDH₀ hDV hDA t
    j hj₀ hj

/-- The pointwise bound on the second term, with `c = ‖A‖ ‖f‖₁ (2π)^{-1/2}`, `J = Â(ω)`,
`Q = Q_{5λ/2}`, `Q' = Q_{11λ/2}`:
`‖[D, Ĵ†] Ĵ Q̂‖ ≤ c (6 + 4εnβ) e^{-ηn} ‖J Q‖ + 2c √(2c) e^{-ηn/2} ‖J Q‖^{1/2}`.
Proof. Insert `I = Q̂' + (I - Q̂')`. First piece: `‖[D, Ĵ†] Q̂'‖ ≤ c (6 + 4εnβ) e^{-ηn}` by
Lemma 5.3(b) (`lemma_5_3_b_api`, second part, `j = 11/2`) and `‖Ĵ Q̂‖ ≤ ‖J Q‖`
(`norm_rTensor_le`, `rTensor_mul`). Second piece: `‖[D, Ĵ†]‖ ≤ 2c` (`hJ`, `norm_star`,
`ev_comm_norm`) and `‖(I - Q') J Q‖ ≤ min (2c e^{-ηn}, ‖J Q‖)` (Lemma 5.3(b), first part,
`j = 5/2`, and `norm_one_sub_specProj_le`), with `min (x, y) ≤ √(x y)`. -/
theorem d55_second_pointwise (H₀ V A : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (n : ℕ) (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam) (hBn : B ≤ lam * n)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B) (hβ : 0 < β)
    (hAband : HasBandwidth H₀ A B) (hAdband : HasBandwidth H₀ (star A) B)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (D : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R)) (hD : ‖D‖ ≤ 1)
    (hDH₀ : D * H₀.rTensor R = H₀.rTensor R * D)
    (hDV : (D * V.rTensor R - V.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDA : (D * A.rTensor R - A.rTensor R * D) * (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hDAd : (D * (star A).rTensor R - (star A).rTensor R * D) *
      (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (c : ℝ) (hc : c = ‖A‖ * (∫ t : ℝ, |ckgFilter β t|) * (Real.sqrt (2 * Real.pi))⁻¹)
    (ω : ℝ) (hJ : ‖oft β (H₀ + V) A ω‖ ≤ c) :
    ‖(D * (star (oft β (H₀ + V) A ω)).rTensor R -
          (star (oft β (H₀ + V) A ω)).rTensor R * D) *
        ((oft β (H₀ + V) A ω).rTensor R * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R)‖ ≤
      c * (6 + 4 * ε * n * β) * Real.exp (-(eta lam B) * n) *
          ‖oft β (H₀ + V) A ω * specProj (H₀ + V) (5 * lam / 2 * n)‖ ^ (1 : ℝ) +
        2 * c * Real.sqrt (2 * c) * Real.exp (-(eta lam B) * n / 2) *
          ‖oft β (H₀ + V) A ω * specProj (H₀ + V) (5 * lam / 2 * n)‖ ^ (1 / 2 : ℝ) :=
  d55_second_pointwise_pf H₀ V A hH₀ hV n hn B lam ε β hB hlam hBn hVn hε hband hβ hAband hAdband R
    D hD hDH₀ hDV hDA hDAd c hc ω hJ

omit [FiniteDimensional ℂ G] [CompleteSpace G] in
/-- Integrating a pointwise bound `‖Y_a(ω)‖ ≤ k₁ g_a(ω) + k₂ g_a(ω)^{1/2}` against `γ ≥ 0`.
Proof. `norm_sum_le`, `norm_integral_le_integral_norm`, `‖(γ : ℂ) • Y‖ = γ ‖Y‖`, then
`integral_mono` against the integrable bound `k₁ (γ g) + k₂ (γ g^{1/2})`, `integral_add`,
`integral_const_mul`, and `hm₁`, `hm₂` with `k₁, k₂ ≥ 0`. -/
theorem d55_int_bound {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (hγ0 : ∀ ω, 0 ≤ γ ω)
    (Y : ι → ℝ → G →L[ℂ] G) (g : ι → ℝ → ℝ) (k₁ k₂ m₁ m₂ : ι → ℝ)
    (hY : ∀ a, Integrable (fun ω => (γ ω : ℂ) • Y a ω))
    (hg₁ : ∀ a, Integrable (fun ω => γ ω * g a ω ^ (1 : ℝ)))
    (hg₂ : ∀ a, Integrable (fun ω => γ ω * g a ω ^ (1 / 2 : ℝ)))
    (hk₁ : ∀ a, 0 ≤ k₁ a) (hk₂ : ∀ a, 0 ≤ k₂ a)
    (hpt : ∀ a ω, ‖Y a ω‖ ≤ k₁ a * g a ω ^ (1 : ℝ) + k₂ a * g a ω ^ (1 / 2 : ℝ))
    (hm₁ : ∀ a, ∫ ω, γ ω * g a ω ^ (1 : ℝ) ≤ m₁ a)
    (hm₂ : ∀ a, ∫ ω, γ ω * g a ω ^ (1 / 2 : ℝ) ≤ m₂ a) :
    ‖∑ a, ∫ ω, (γ ω : ℂ) • Y a ω‖ ≤ ∑ a, (k₁ a * m₁ a + k₂ a * m₂ a) :=
  d55_int_bound_pf γ hγ0 Y g k₁ k₂ m₁ m₂ hY hg₁ hg₂ hk₁ hk₂ hpt hm₁ hm₂

end PassiveMemory
