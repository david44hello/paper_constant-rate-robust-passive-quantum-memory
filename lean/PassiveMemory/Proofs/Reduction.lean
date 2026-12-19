-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import PassiveMemory.Defs.Operators
public import PassiveMemory.Defs.Lindblad
public import PassiveMemory.Defs.Evolution
public import PassiveMemory.Defs.Channels
public import PassiveMemory.Defs.Filtered
public import PassiveMemory.Proofs.ReductionLocal
public import PassiveMemory.Proofs.ReductionUnitary
public import PassiveMemory.Proofs.ReductionFiltered

/-!
# Storage in diamond norm for an abstract decoder

The four storage bounds in diamond norm, for any decoder channel whose Heisenberg picture has norm at
most one on contractions, commutes with the unperturbed Hamiltonian and has vanishing commutators with
the perturbation and the jump operators on the low-energy subspace.
-/

public section

namespace PassiveMemory

open scoped InnerProductSpace
open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- Storage under local Markovian dynamics for any decoder channel with the decoder properties. -/
theorem sec_7_reduction_local_api {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hK₀ : 0 < K₀) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    {ι : Type*} [Fintype ι] (γ : ℝ → ℝ) (T S : ℝ → ι → E →L[ℂ] E)
    (htrace : ∀ s, ∑ μ, star (S s μ) * T s μ = 0)
    (hrate : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      |γ s| ≤ K₀ * (n : ℝ) ^ α₀ ∧ ∑ μ, ‖T s μ‖ * ‖S s μ‖ ≤ K₀ * (n : ℝ) ^ α₀)
    (hstat : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      lindbladLocal (γ s) (H₀ + V) (T s) (S s) (gibbsState β (H₀ + V)) = 0)
    (Φ : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → IntervalIntegrable
      (fun s => lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X =
      ∫ s in (0 : ℝ)..t, lindbladLocal (γ s) (H₀ + V) (T s) (S s) (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0 ∧
        ∀ s μ, (ampl Decd R A * (T s μ).rTensor R - (T s μ).rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hsize : (1 + Real.sqrt 3) * (2 * K₀ * (n : ℝ) ^ α₀ * (1 + lam / 4 * n)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) :=
  sec_7_reduction_local_proof H₀ V hH₀ hV n hn B lam ε β K₀ α₀ hB hlam hK₀ hVn hε hband hdim hβ γ T
    S htrace hrate hstat Φ hΦ hint hgen Dec Decd hDec hDecd hP hsize K 𝓕 h𝓕 hsupp t ht₀ ht

/-- Storage under Heisenberg-filtered generators for any decoder channel with the decoder properties. -/
theorem sec_7_reduction_filtered_api {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β K₀ α₀ : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hBn : B ≤ lam * n) (hK₀ : 0 < K₀) (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4)
    (hband : HasBandwidth H₀ V B) (hdim : Module.finrank ℂ E ≤ 2 ^ n)
    (hβ : 2 * Real.log 2 / lam ≤ β)
    (Φ L Ld : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hΦgibbs : ∀ t, 0 ≤ t → Φ t (gibbsState β (H₀ + V)) = gibbsState β (H₀ + V))
    (hdual : ∀ s, IsTraceDual (L s) (Ld s))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L s (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L s (Φ s X))
    (𝒮 : Set (E →L[ℂ] E)) (h𝒮 : ∀ S ∈ 𝒮, ‖S‖ ≤ 1 ∧ HasBandwidth H₀ S B)
    (hclass : ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s →
      Ld s 1 = 0 ∧ InFilteredClass (H₀ + V) 𝒮 (Ld s) (K₀ * (n : ℝ) ^ α₀))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0 ∧
        ∀ S ∈ 𝒮, (ampl Decd R A * S.rTensor R - S.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (hsize : (1 + Real.sqrt 3) * ((16 + 8 * (lam / 4) * n) * (K₀ * (n : ℝ) ^ α₀)) ≤
      Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) :=
  sec_7_reduction_filtered_proof H₀ V hH₀ hV n hn B lam ε β K₀ α₀ hB hlam hBn hK₀ hVn hε hband hdim hβ
    Φ L Ld hΦ hΦgibbs hdual hint hgen 𝒮 h𝒮 hclass Dec Decd hDec hDecd hP hsize K 𝓕 h𝓕 hsupp t ht₀ ht

/-- Storage under a Gibbs sampler with the two sampler bounds, for any decoder channel that commutes with the check Hamiltonian. -/
theorem sec_7_reduction_sampler_api {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε β : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (hdim : Module.finrank ℂ E ≤ 2 ^ n) (hβ : 2 * Real.log 2 / lam ≤ β)
    (L Ld Φd : SuperOp E E) (Bγ : E →L[ℂ] E) (κc b a₅ a₆ : ℝ) (hκc : 0 < κc) (hb : 0 ≤ b)
    (ha₅ : 0 ≤ a₅) (ha₆ : 0 ≤ a₆)
    (hdual : IsTraceDual L Ld)
    (hLd : ∀ X : E →L[ℂ] E, Ld X = (κc : ℂ) • (Complex.I • (Bγ * X - X * Bγ) + Φd X))
    (hstat : L (gibbsState β (H₀ + V)) = 0)
    (Φ : ℝ → SuperOp E E) (hΦ : ∀ t, 0 ≤ t → IsChannel (Φ t))
    (hint : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t →
      IntervalIntegrable (fun s => L (Φ s X)) MeasureTheory.volume 0 t)
    (hgen : ∀ (X : E →L[ℂ] E) (t : ℝ), 0 ≤ t → Φ t X - X = ∫ s in (0 : ℝ)..t, L (Φ s X))
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hBγ : ‖Bγ‖ ≤ b)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧
        ‖ampl Φd R (ampl Decd R A)‖ ≤ 2 ∧
        ‖ampl Φd R (ampl Decd R A) * (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤
          a₅ * Real.exp (-(eta lam B) * n / 2) ∧
        ‖(ampl Decd R A * Bγ.rTensor R - Bγ.rTensor R * ampl Decd R A) *
            (specProj (H₀ + V) (5 * lam / 2 * n)).rTensor R‖ ≤ a₆ * Real.exp (-(eta lam B) * n))
    (hsize : (1 + Real.sqrt 3) * (κc * (2 + 2 * b + a₅ + a₆)) ≤ Real.exp (kappa0 lam B * n / 4))
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht : t ≤ Real.exp (kappa0 lam B / 8 * n)) :
    DiamondLe (Dec ∘ₗ Φ t ∘ₗ 𝓕 - Dec ∘ₗ 𝓕) (Real.exp (-(kappa0 lam B / 8) * n)) :=
  sec_7_reduction_sampler_proof H₀ V hH₀ hV n hn B lam ε β hB hlam hVn hε hband hdim hβ L Ld Φd Bγ
    κc b a₅ a₆ hκc hb ha₅ ha₆ hdual hLd hstat Φ hΦ hint hgen Dec Decd hDec hDecd hBγ hP hsize K 𝓕 h𝓕
    hsupp t ht₀ ht

/-- Unitary storage for any decoder channel with the decoder properties. -/
theorem sec_7_reduction_unitary_api {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] (H₀ V : E →L[ℂ] E) (hH₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (n : ℕ) (hn : 1 ≤ n) (B lam ε : ℝ) (hB : 0 < B) (hlam : 0 < lam)
    (hVn : ‖V‖ ≤ ε * n) (hε : ε ≤ lam / 4) (hband : HasBandwidth H₀ V B)
    (Dec : SuperOp E G) (Decd : SuperOp G E) (hDec : IsChannel Dec) (hDecd : IsTraceDual Dec Decd)
    (hP : ∀ (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
      (A : (G ⊗[ℂ] R) →L[ℂ] (G ⊗[ℂ] R)), ‖A‖ ≤ 1 →
        ‖ampl Decd R A‖ ≤ 1 ∧ ampl Decd R A * H₀.rTensor R = H₀.rTensor R * ampl Decd R A ∧
        (ampl Decd R A * V.rTensor R - V.rTensor R * ampl Decd R A) *
          (specProj H₀ (16 * lam * n)).rTensor R = 0)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [CompleteSpace K] (𝓕 : SuperOp K E) (h𝓕 : IsChannel 𝓕)
    (hsupp : ∀ τ : K →L[ℂ] K, specProj H₀ (lam / 2 * n) * 𝓕 τ * specProj H₀ (lam / 2 * n) = 𝓕 τ)
    (t : ℝ) (ht : |t| ≤ Real.exp (eta lam B * n / 2)) :
    DiamondLe
      (Dec ∘ₗ sandwich (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V)))
          (NormedSpace.exp ((-(t * Complex.I)) • (H₀ + V))) ∘ₗ 𝓕 - Dec ∘ₗ 𝓕)
      ((4 + 2 * ε * n) * Real.exp (-(eta lam B * n / 2))) :=
  sec_7_reduction_unitary_proof H₀ V hH₀ hV n hn B lam ε hB hlam hVn hε hband Dec Decd hDec hDecd hP
    K 𝓕 h𝓕 hsupp t ht

end PassiveMemory
