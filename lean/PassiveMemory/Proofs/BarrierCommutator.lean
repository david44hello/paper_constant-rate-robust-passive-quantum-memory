-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Proofs.StabSectors
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Local commutator invariance under a Pauli energy barrier

Let `𝒟_reach†` be the Heisenberg picture of the reachability decoder of a Pauli stabilizer code at
a level `E_*`, and let `T` be an operator supported on at most `r` qubits. If the barrier exceeds
`E_*` and `h n + r Δ ≤ E_*`, then `[D, T ⊗ I] (P_h ⊗ I) = 0` for `D = (𝒟_reach† ⊗ id_R)(A)` and
every operator `A` on the system and a reference space `R`.

The proof has three parts.

* The ampliation reduces the statement to the system alone: the block form of `Φ ⊗ id_R` shows that
  `[Φ(Y), T] P = 0` for every `Y` implies `[(Φ ⊗ id_R)(X), T ⊗ I] (P ⊗ I) = 0` for every `X`.
* Path facts. Energies along a path stay at most `E_*`. Two reachable strings with the same syndrome
  differ by a reachable string of zero syndrome (walk back along the second path from the first
  string). A reachable string can be extended by a string supported on a small set of qubits, one
  qubit at a time, as long as all intermediate energies stay at most `E_*`.
* The block form of `𝒟_reach†(Y)`: on the sector `j` it is `Π_j E_j Π₀ Y Π₀ E_j† Π_j` for
  reachable `j` and `Tr(τ₀ Y) Π_j` otherwise. A Pauli string `F` supported on at most `r` qubits
  maps the sector `j` (with `|j| ≤ h n`) to the sector `j' = j + syn F`; `j` is reachable exactly
  when `j'` is, and in the reachable case `F E_j Π₀ = ω E_{j'} Π₀` by the barrier, which gives the
  commutation block by block. A general `T` is a linear combination of such Pauli strings.
-/

@[expose] public section

namespace PassiveMemory

open scoped TensorProduct
open ContinuousLinearMap

/-! ### Reduction from the ampliation to the system -/

section Ampl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [FiniteDimensional ℂ R]

omit [FiniteDimensional ℂ E] [CompleteSpace E] [FiniteDimensional ℂ R] in
/-- `(G ⊗ I) ∘ (e ↦ e ⊗ r) = (e ↦ e ⊗ r) ∘ G`. -/
theorem h11_rTensor_comp_tmulRight (G : E →L[ℂ] E) (r : R) :
    G.rTensor R ∘L tmulRight E r = tmulRight E r ∘L G := by
  ext e
  rfl

/-- `(I ⊗ ⟨r|) ∘ (G ⊗ I) = G ∘ (I ⊗ ⟨r|)`. -/
theorem h11_adjoint_tmulRight_comp_rTensor (G : E →L[ℂ] E) (r : R) :
    adjoint (tmulRight E r) ∘L G.rTensor R = G ∘L adjoint (tmulRight E r) := by
  have : CompleteSpace R := FiniteDimensional.complete ℂ R
  have h := congrArg adjoint (h11_rTensor_comp_tmulRight (adjoint G) r)
  rwa [adjoint_comp, adjoint_comp, adjoint_rTensor, adjoint_adjoint] at h

theorem h11_term_mul_rTensor (W G : E →L[ℂ] E) (r s : R) :
    (tmulRight E r ∘L W ∘L adjoint (tmulRight E s)) * G.rTensor R =
      tmulRight E r ∘L (W * G) ∘L adjoint (tmulRight E s) := by
  simp only [mul_def, comp_assoc, h11_adjoint_tmulRight_comp_rTensor]

theorem h11_rTensor_mul_term (W G : E →L[ℂ] E) (r s : R) :
    G.rTensor R * (tmulRight E r ∘L W ∘L adjoint (tmulRight E s)) =
      tmulRight E r ∘L (G * W) ∘L adjoint (tmulRight E s) := by
  simp only [mul_def, ← comp_assoc, h11_rTensor_comp_tmulRight]

/-- If `[Φ(Y), T] P = 0` for every operator `Y`, then `[(Φ ⊗ id_R)(X), T ⊗ I] (P ⊗ I) = 0` for every
operator `X` on `E ⊗ R`. -/
theorem h11_ampl_commutator (Φ : SuperOp E E) (X : (E ⊗[ℂ] R) →L[ℂ] (E ⊗[ℂ] R))
    (T P : E →L[ℂ] E) (h : ∀ Y, (Φ Y * T - T * Φ Y) * P = 0) :
    (ampl Φ R X * T.rTensor R - T.rTensor R * ampl Φ R X) * P.rTensor R = 0 := by
  unfold ampl
  simp only [sub_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  simp only [h11_term_mul_rTensor, h11_rTensor_mul_term]
  rw [← comp_sub, ← sub_comp, ← sub_mul, h, zero_comp, comp_zero]

end Ampl

/-! ### Paths of single-qubit Pauli steps -/

section Paths

variable {n m : ℕ} (S : StabCode n m)

theorem h11_hw_zero : hw (0 : Fin m → ZMod 2) = 0 := by
  simp [hw]

/-- Every string on a path below `E_*` has energy at most `E_*`. -/
theorem h11_reach_energy {Estar : ℕ} {x z : Fin n → ZMod 2} (h : S.Reach Estar x z) :
    hw (S.syn x z) ≤ Estar := by
  induction h with
  | id => rw [ss_syn_zero, h11_hw_zero]; exact Nat.zero_le _
  | step _ _ hE _ => exact hE

theorem h11_wt_neg (x z : Fin n → ZMod 2) : pauliWt (-x) (-z) = pauliWt x z := by
  simp [pauliWt]

/-- Walking back along a path: if `c + p` is reachable, `c` has zero syndrome and `p` is reachable,
then `c` is reachable. -/
theorem h11_reach_back {Estar : ℕ} {x z : Fin n → ZMod 2} (h : S.Reach Estar x z) :
    ∀ u w : Fin n → ZMod 2, S.syn u w = 0 → S.Reach Estar (u + x) (w + z) →
      S.Reach Estar u w := by
  induction h with
  | id => intro u w _ hr; simpa using hr
  | @step x z x' z' hprev hwt _ ih =>
    intro u w hu hr
    refine ih u w hu (StabCode.Reach.step hr ?_ ?_)
    · have h1 : u + x - (u + x') = -(x' - x) := by abel
      have h2 : w + z - (w + z') = -(z' - z) := by abel
      rw [h1, h2, h11_wt_neg]
      exact hwt
    · rw [ss_syn_add, hu, zero_add]
      exact h11_reach_energy S hprev

/-- Two reachable strings with the same syndrome differ by a reachable string. -/
theorem h11_reach_unique {Estar : ℕ} {a₁ a₂ b₁ b₂ : Fin n → ZMod 2} (ha : S.Reach Estar a₁ a₂)
    (hb : S.Reach Estar b₁ b₂) (hs : S.syn a₁ a₂ = S.syn b₁ b₂) :
    S.Reach Estar (a₁ + b₁) (a₂ + b₂) := by
  refine h11_reach_back S hb _ _ ?_ ?_
  · rw [ss_syn_add, hs, qb_add_self]
  · have e₁ : a₁ + b₁ + b₁ = a₁ := by rw [add_assoc, qb_add_self, add_zero]
    have e₂ : a₂ + b₂ + b₂ = a₂ := by rw [add_assoc, qb_add_self, add_zero]
    rw [e₁, e₂]
    exact ha

theorem h11_wt_insert (x xF z zF : Fin n → ZMod 2) (i : Fin n) (V : Finset (Fin n)) :
    pauliWt (x + (insert i V).piecewise xF 0 - (x + V.piecewise xF 0))
      (z + (insert i V).piecewise zF 0 - (z + V.piecewise zF 0)) ≤ 1 := by
  unfold pauliWt
  refine (Finset.card_le_card ?_).trans (Finset.card_singleton i).le
  intro k hk
  rw [Finset.mem_singleton]
  by_contra hne
  rw [Finset.mem_filter] at hk
  simp [Finset.piecewise_insert_of_ne V xF 0 hne, Finset.piecewise_insert_of_ne V zF 0 hne] at hk

/-- Extension of a reachable string, one qubit at a time, by the restrictions of `(xF, zF)` to the
subsets of `Sq`, provided all intermediate energies are at most `E_*`. -/
theorem h11_extend {Estar : ℕ} {x z : Fin n → ZMod 2} (xF zF : Fin n → ZMod 2)
    (Sq : Finset (Fin n)) (hxz : S.Reach Estar x z)
    (hE : ∀ V ⊆ Sq, hw (S.syn (x + V.piecewise xF 0) (z + V.piecewise zF 0)) ≤ Estar) :
    ∀ V ⊆ Sq, S.Reach Estar (x + V.piecewise xF 0) (z + V.piecewise zF 0) := by
  intro V
  induction V using Finset.induction_on with
  | empty => intro _; simpa using hxz
  | @insert i V _ ih =>
    intro hV
    exact StabCode.Reach.step (ih ((Finset.subset_insert i V).trans hV))
      (h11_wt_insert _ _ _ _ i V) (hE _ hV)

theorem h11_wt_le_card {xG zG : Fin n → ZMod 2} {Sq : Finset (Fin n)}
    (h : ∀ i, i ∉ Sq → xG i = 0 ∧ zG i = 0) : pauliWt xG zG ≤ Sq.card := by
  unfold pauliWt
  apply Finset.card_le_card
  intro i hi
  by_contra hn
  rw [Finset.mem_filter] at hi
  obtain ⟨h1, h2⟩ := h i hn
  rcases hi.2 with h3 | h3
  · exact h3 h1
  · exact h3 h2

/-- A string supported on at most `r` qubits raises the energy of a pattern by at most `r Δ`. -/
theorem h11_energy (Δ r : ℕ) (hinc : S.IncidenceLe Δ) {Estar : ℕ} (j : Fin m → ZMod 2)
    (hj : hw j + r * Δ ≤ Estar) {Sq : Finset (Fin n)} (hSq : Sq.card ≤ r)
    {xG zG : Fin n → ZMod 2} (hG : ∀ i, i ∉ Sq → xG i = 0 ∧ zG i = 0) :
    hw (j + S.syn xG zG) ≤ Estar := by
  have h2 := ss_hw_syn_le S Δ hinc xG zG
  have h4 : pauliWt xG zG * Δ ≤ r * Δ := Nat.mul_le_mul_right Δ ((h11_wt_le_card hG).trans hSq)
  calc hw (j + S.syn xG zG) ≤ hw j + hw (S.syn xG zG) := ss_hw_add_le j (S.syn xG zG)
    _ ≤ hw j + r * Δ := Nat.add_le_add_left (h2.trans h4) _
    _ ≤ Estar := hj

theorem h11_piecewise_supp {Sq : Finset (Fin n)} (xF : Fin n → ZMod 2) (V : Finset (Fin n))
    (hV : V ⊆ Sq) :
    ∀ i, i ∉ Sq → V.piecewise xF 0 i = 0 := by
  intro i hi
  rw [Finset.piecewise_eq_of_notMem _ _ _ (fun h => hi (hV h))]
  rfl

theorem h11_piecewise_full {Sq : Finset (Fin n)} {xF : Fin n → ZMod 2}
    (hF : ∀ i, i ∉ Sq → xF i = 0) : Sq.piecewise xF 0 = xF := by
  funext i
  by_cases hi : i ∈ Sq
  · exact Finset.piecewise_eq_of_mem _ _ _ hi
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, hF i hi]
    rfl

/-- Extension of a reachable string `(x, z)` by a string `(xF, zF)` supported on at most `r` qubits,
when the syndrome of `(x, z)` is `j + syn(xH, zH)` for a string `(xH, zH)` supported on the same
qubits and `|j| + r Δ ≤ E_*`. -/
theorem h11_reach_add (Δ r : ℕ) (hinc : S.IncidenceLe Δ) {Estar : ℕ} {x z : Fin n → ZMod 2}
    (hxz : S.Reach Estar x z) (j : Fin m → ZMod 2) (hj : hw j + r * Δ ≤ Estar)
    {Sq : Finset (Fin n)} (hSq : Sq.card ≤ r) {xF zF xH zH : Fin n → ZMod 2}
    (hF : ∀ i, i ∉ Sq → xF i = 0 ∧ zF i = 0) (hH : ∀ i, i ∉ Sq → xH i = 0 ∧ zH i = 0)
    (hsyn : S.syn x z = j + S.syn xH zH) :
    S.Reach Estar (x + xF) (z + zF) := by
  have hE : ∀ V ⊆ Sq, hw (S.syn (x + V.piecewise xF 0) (z + V.piecewise zF 0)) ≤ Estar := by
    intro V hV
    rw [ss_syn_add, hsyn, add_assoc, ← ss_syn_add]
    refine h11_energy S Δ r hinc j hj hSq (fun i hi => ⟨?_, ?_⟩)
    · rw [Pi.add_apply, (hH i hi).1, h11_piecewise_supp xF V hV i hi,
        add_zero]
    · rw [Pi.add_apply, (hH i hi).2, h11_piecewise_supp zF V hV i hi,
        add_zero]
  have h := h11_extend S xF zF Sq hxz hE Sq (Finset.Subset.refl Sq)
  rwa [h11_piecewise_full (fun k hk => (hF k hk).1),
    h11_piecewise_full (fun k hk => (hF k hk).2)] at h

/-- From a reachable sector `j` with `|j| + r Δ ≤ E_*`, the sector `j + syn F` is reachable, through
the representative of `j` followed by `F`. -/
theorem h11_reach_fwd (Δ r : ℕ) (hinc : S.IncidenceLe Δ) {Estar : ℕ} (Rp : S.ReachReps Estar)
    (j : Fin m → ZMod 2) (hjr : S.Reachable Estar j) (hj : hw j + r * Δ ≤ Estar)
    {Sq : Finset (Fin n)} (hSq : Sq.card ≤ r) {xF zF : Fin n → ZMod 2}
    (hF : ∀ i, i ∉ Sq → xF i = 0 ∧ zF i = 0) :
    S.Reach Estar ((Rp.rep j).1 + xF) ((Rp.rep j).2 + zF) := by
  refine h11_reach_add S Δ r hinc (Rp.rep_reach j hjr) j hj hSq hF
    (xH := 0) (zH := 0) (fun _ _ => ⟨rfl, rfl⟩) ?_
  rw [ss_syn_zero, add_zero, Rp.rep_syn j hjr]

/-- If `j + syn F` is reachable and `|j| + r Δ ≤ E_*`, then `j` is reachable. -/
theorem h11_reach_bwd (Δ r : ℕ) (hinc : S.IncidenceLe Δ) {Estar : ℕ} (Rp : S.ReachReps Estar)
    (j : Fin m → ZMod 2) (hj : hw j + r * Δ ≤ Estar)
    {Sq : Finset (Fin n)} (hSq : Sq.card ≤ r) {xF zF : Fin n → ZMod 2}
    (hF : ∀ i, i ∉ Sq → xF i = 0 ∧ zF i = 0) (hr : S.Reachable Estar (j + S.syn xF zF)) :
    S.Reachable Estar j := by
  have hs := Rp.rep_syn _ hr
  refine ⟨_, _, h11_reach_add S Δ r hinc (Rp.rep_reach _ hr) j hj hSq hF hF hs, ?_⟩
  rw [ss_syn_add, hs, add_assoc, qb_add_self, add_zero]

end Paths

/-! ### The blocks of the Heisenberg decoder -/

section Blocks

variable {n m : ℕ} (S : StabCode n m)

local notation "Op" => Qubits n →L[ℂ] Qubits n

open Classical in
/-- The block of `𝒟_reach†(Y)` on the sector `k`. -/
noncomputable def h11_blk (Estar : ℕ) (Rp : S.ReachReps Estar) (τ₀ Y : Op)
    (k : Fin m → ZMod 2) : Op :=
  if S.Reachable Estar k then
    (S.sector k * pauli (Rp.rep k).1 (Rp.rep k).2 * S.sector 0) * Y *
      star (S.sector k * pauli (Rp.rep k).1 (Rp.rep k).2 * S.sector 0)
  else tr (τ₀ * Y) • S.sector k

theorem h11_dual_eq_sum (Estar : ℕ) (Rp : S.ReachReps Estar) (τ₀ Y : Op) :
    S.reachDecDual Estar Rp τ₀ Y = ∑ k, h11_blk S Estar Rp τ₀ Y k := by
  unfold StabCode.reachDecDual h11_blk
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rfl
  · rfl

theorem h11_star_mul_sector (K : Op) (j : Fin m → ZMod 2) :
    star K * S.sector j = star (S.sector j * K) := by
  rw [star_mul, (ss_sector_selfAdjoint S j).star_eq]

theorem h11_blk_mul_sector_ne (Estar : ℕ) (Rp : S.ReachReps Estar) (τ₀ Y : Op)
    {j k : Fin m → ZMod 2} (hkj : k ≠ j) : h11_blk S Estar Rp τ₀ Y k * S.sector j = 0 := by
  unfold h11_blk
  split_ifs
  · rw [mul_assoc, h11_star_mul_sector, ← mul_assoc (S.sector j), ← mul_assoc (S.sector j),
      ss_sector_orth S j k (Ne.symm hkj), zero_mul, zero_mul, star_zero, mul_zero]
  · rw [smul_mul_assoc, ss_sector_orth S k j hkj, ← mul_zero (0 : Op), ← smul_mul_assoc,
      mul_zero, mul_zero]

theorem h11_blk_mul_sector_self (Estar : ℕ) (Rp : S.ReachReps Estar) (τ₀ Y : Op)
    (j : Fin m → ZMod 2) : h11_blk S Estar Rp τ₀ Y j * S.sector j = h11_blk S Estar Rp τ₀ Y j := by
  unfold h11_blk
  split_ifs
  · rw [mul_assoc _ (star _), h11_star_mul_sector, ← mul_assoc (S.sector j),
      ← mul_assoc (S.sector j), ss_sector_idem]
  · rw [smul_mul_assoc, ss_sector_idem]

/-- `𝒟_reach†(Y) Π_j` is the block of `𝒟_reach†(Y)` on the sector `j`. -/
theorem h11_dual_mul_sector (Estar : ℕ) (Rp : S.ReachReps Estar) (τ₀ Y : Op)
    (j : Fin m → ZMod 2) :
    S.reachDecDual Estar Rp τ₀ Y * S.sector j = h11_blk S Estar Rp τ₀ Y j := by
  rw [h11_dual_eq_sum, Finset.sum_mul, Finset.sum_eq_single j]
  · exact h11_blk_mul_sector_self S Estar Rp τ₀ Y j
  · intro k _ hkj
    exact h11_blk_mul_sector_ne S Estar Rp τ₀ Y hkj
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- For a representative of the syndrome `k`, `Π_k E Π₀ = E Π₀`. -/
theorem h11_K_eq (k : Fin m → ZMod 2) (x z : Fin n → ZMod 2) (hs : S.syn x z = k) :
    S.sector k * pauli x z * S.sector 0 = pauli x z * S.sector 0 := by
  have h := ss_pauli_sector S x z 0
  rw [zero_add, hs] at h
  rw [mul_assoc, h, ← mul_assoc, ss_sector_idem]

theorem h11_triple (a₁ a₂ f₁ f₂ b₁ b₂ : Fin n → ZMod 2) :
    ∃ s : ℂ, star (pauli a₁ a₂) * pauli f₁ f₂ * pauli b₁ b₂ =
      s • pauli (a₁ + f₁ + b₁) (a₂ + f₂ + b₂) := by
  rw [dec_star, dec_mul, zero_add, add_zero, smul_mul_assoc, smul_mul_assoc, dec_mul,
    smul_mul_assoc, dec_mul, smul_smul, smul_smul]
  exact ⟨_, rfl⟩

/-- A Pauli string of zero syndrome in the stabilizer group acts on the code space by a scalar,
from either side. -/
theorem h11_stab_scalar {x z : Fin n → ZMod 2} (hs : S.syn x z = 0) (hst : S.InStab x z) :
    ∃ c : ℂ, pauli x z * S.sector 0 = c • S.sector 0 ∧ S.sector 0 * pauli x z = c • S.sector 0 := by
  obtain ⟨c, hc⟩ := ss_instab_scalar S x z hst
  refine ⟨c, hc, ?_⟩
  have h := ss_pauli_sector S x z 0
  rw [hs, add_zero] at h
  rw [← h, hc]

/-- The commutation of two blocks: if `F K = ω K'` and `K'† F = ω K†`, then
`K' Y K'† F = F K Y K†`. -/
theorem h11_block_comm {K K' F : Op} (Y : Op) (ω : ℂ) (h1 : F * K = ω • K')
    (h2 : star K' * F = ω • star K) : K' * Y * star K' * F = F * (K * Y * star K) := by
  rw [mul_assoc, h2, mul_smul_comm, ← mul_assoc, ← mul_assoc, h1, smul_mul_assoc,
    smul_mul_assoc]

/-- The barrier step: if `a` and `b + F` are reachable with the same syndrome, then
`E_a Π₀ Y (E_a Π₀)† F = F E_b Π₀ Y (E_b Π₀)†`. -/
theorem h11_core {Estar : ℕ} (hbar : S.BarrierGt Estar) (Y : Op)
    {a₁ a₂ b₁ b₂ xF zF : Fin n → ZMod 2} (ha : S.Reach Estar a₁ a₂)
    (hbf : S.Reach Estar (b₁ + xF) (b₂ + zF))
    (hs : S.syn a₁ a₂ = S.syn (b₁ + xF) (b₂ + zF)) :
    pauli a₁ a₂ * S.sector 0 * Y * star (pauli a₁ a₂ * S.sector 0) * pauli xF zF =
      pauli xF zF * (pauli b₁ b₂ * S.sector 0 * Y * star (pauli b₁ b₂ * S.sector 0)) := by
  have hu := h11_reach_unique S ha hbf hs
  have hsu : S.syn (a₁ + (b₁ + xF)) (a₂ + (b₂ + zF)) = 0 := by
    rw [ss_syn_add, hs, qb_add_self]
  obtain ⟨c, hc1, hc2⟩ := h11_stab_scalar S hsu (hbar _ _ hu hsu)
  obtain ⟨s, hs3⟩ := h11_triple a₁ a₂ xF zF b₁ b₂
  have e₁ : a₁ + xF + b₁ = a₁ + (b₁ + xF) := by abel
  have e₂ : a₂ + zF + b₂ = a₂ + (b₂ + zF) := by abel
  rw [e₁, e₂] at hs3
  have hV1 : star (pauli a₁ a₂) * pauli xF zF * pauli b₁ b₂ * S.sector 0 =
      (s * c) • S.sector 0 := by
    rw [hs3, smul_mul_assoc, hc1, smul_smul]
  have hV2 : S.sector 0 * (star (pauli a₁ a₂) * pauli xF zF * pauli b₁ b₂) =
      (s * c) • S.sector 0 := by
    rw [hs3, mul_smul_comm, hc2, smul_smul]
  have hua : pauli a₁ a₂ * star (pauli a₁ a₂) = 1 :=
    Unitary.mul_star_self_of_mem (dec_unitary a₁ a₂)
  have hub : pauli b₁ b₂ * star (pauli b₁ b₂) = 1 :=
    Unitary.mul_star_self_of_mem (dec_unitary b₁ b₂)
  refine h11_block_comm Y (s * c) ?_ ?_
  · calc pauli xF zF * (pauli b₁ b₂ * S.sector 0)
        = pauli a₁ a₂ * (star (pauli a₁ a₂) * pauli xF zF * pauli b₁ b₂ * S.sector 0) := by
          simp only [← mul_assoc, hua, one_mul]
      _ = (s * c) • (pauli a₁ a₂ * S.sector 0) := by rw [hV1, mul_smul_comm]
  · rw [star_mul, star_mul, (ss_sector_selfAdjoint S 0).star_eq]
    calc S.sector 0 * star (pauli a₁ a₂) * pauli xF zF
        = S.sector 0 * (star (pauli a₁ a₂) * pauli xF zF * pauli b₁ b₂) *
            star (pauli b₁ b₂) := by
          simp only [mul_assoc, hub, mul_one]
      _ = (s * c) • (S.sector 0 * star (pauli b₁ b₂)) := by rw [hV2, smul_mul_assoc]

/-- The block commutation for a reachable sector `j` with `|j| + r Δ ≤ E_*`. -/
theorem h11_blk_comm_reach (Δ r : ℕ) (hinc : S.IncidenceLe Δ) {Estar : ℕ}
    (hbar : S.BarrierGt Estar) (Rp : S.ReachReps Estar) (τ₀ Y : Op) (j : Fin m → ZMod 2)
    (hjr : S.Reachable Estar j) (hj : hw j + r * Δ ≤ Estar) {Sq : Finset (Fin n)}
    (hSq : Sq.card ≤ r) {xF zF : Fin n → ZMod 2} (hF : ∀ i, i ∉ Sq → xF i = 0 ∧ zF i = 0)
    (hj'r : S.Reachable Estar (j + S.syn xF zF)) :
    h11_blk S Estar Rp τ₀ Y (j + S.syn xF zF) * pauli xF zF =
      pauli xF zF * h11_blk S Estar Rp τ₀ Y j := by
  have hsa := Rp.rep_syn _ hj'r
  have hsb := Rp.rep_syn j hjr
  unfold h11_blk
  rw [ite_eq_left hj'r, ite_eq_left hjr, h11_K_eq S _ _ _ hsa, h11_K_eq S _ _ _ hsb]
  refine h11_core S hbar Y (Rp.rep_reach _ hj'r) (h11_reach_fwd S Δ r hinc Rp j hjr hj hSq hF) ?_
  rw [hsa, ss_syn_add, hsb]

/-- The block commutation for an unreachable sector. -/
theorem h11_blk_comm_unreach {Estar : ℕ} (Rp : S.ReachReps Estar) (τ₀ Y : Op)
    (j : Fin m → ZMod 2) (xF zF : Fin n → ZMod 2) (hjr : ¬ S.Reachable Estar j)
    (hj'r : ¬ S.Reachable Estar (j + S.syn xF zF)) :
    h11_blk S Estar Rp τ₀ Y (j + S.syn xF zF) * pauli xF zF =
      pauli xF zF * h11_blk S Estar Rp τ₀ Y j := by
  unfold h11_blk
  rw [ite_eq_right hj'r, ite_eq_right hjr, smul_mul_assoc, mul_smul_comm, ss_pauli_sector]

end Blocks

/-! ### The commutator on the low-energy sectors -/

section Commutator

variable {n m : ℕ} (S : StabCode n m)

local notation "Op" => Qubits n →L[ℂ] Qubits n

/-- `[𝒟_reach†(Y), F] Π_j = 0` for a Pauli string `F` supported on at most `r` qubits and a sector
`j` with `|j| + r Δ ≤ E_*`. -/
theorem h11_sector_comm (Δ r : ℕ) (hinc : S.IncidenceLe Δ) {Estar : ℕ}
    (hbar : S.BarrierGt Estar) (Rp : S.ReachReps Estar) (τ₀ Y : Op) (j : Fin m → ZMod 2)
    (hj : hw j + r * Δ ≤ Estar) {Sq : Finset (Fin n)} (hSq : Sq.card ≤ r)
    {xF zF : Fin n → ZMod 2} (hF : ∀ i, i ∉ Sq → xF i = 0 ∧ zF i = 0) :
    (S.reachDecDual Estar Rp τ₀ Y * pauli xF zF - pauli xF zF * S.reachDecDual Estar Rp τ₀ Y) *
      S.sector j = 0 := by
  have h1 : S.reachDecDual Estar Rp τ₀ Y * pauli xF zF * S.sector j =
      h11_blk S Estar Rp τ₀ Y (j + S.syn xF zF) * pauli xF zF := by
    rw [mul_assoc, ss_pauli_sector, ← mul_assoc, h11_dual_mul_sector]
  have h2 : pauli xF zF * S.reachDecDual Estar Rp τ₀ Y * S.sector j =
      pauli xF zF * h11_blk S Estar Rp τ₀ Y j := by
    rw [mul_assoc, h11_dual_mul_sector]
  rw [sub_mul, h1, h2, sub_eq_zero]
  by_cases hjr : S.Reachable Estar j
  · have hj'r : S.Reachable Estar (j + S.syn xF zF) :=
      ⟨_, _, h11_reach_fwd S Δ r hinc Rp j hjr hj hSq hF, by rw [ss_syn_add, Rp.rep_syn j hjr]⟩
    exact h11_blk_comm_reach S Δ r hinc hbar Rp τ₀ Y j hjr hj hSq hF hj'r
  · have hj'r : ¬ S.Reachable Estar (j + S.syn xF zF) :=
      fun h => hjr (h11_reach_bwd S Δ r hinc Rp j hj hSq hF h)
    exact h11_blk_comm_unreach S Rp τ₀ Y j xF zF hjr hj'r

/-- `[𝒟_reach†(Y), F] P_h = 0` for a Pauli string `F` supported on at most `r` qubits. -/
theorem h11_pauli_comm (Δ r : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ) {Estar : ℕ}
    (hlow : b / 2 * n + (r : ℝ) * Δ ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ Y : Op) {Sq : Finset (Fin n)} (hSq : Sq.card ≤ r)
    {xF zF : Fin n → ZMod 2} (hF : ∀ i, i ∉ Sq → xF i = 0 ∧ zF i = 0) :
    (S.reachDecDual Estar Rp τ₀ Y * pauli xF zF - pauli xF zF * S.reachDecDual Estar Rp τ₀ Y) *
      specProj S.ham (b / 2 * n) = 0 := by
  rw [ss_specProj, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · have hj' : hw j + r * Δ ≤ Estar := by
      have hr : ((hw j + r * Δ : ℕ) : ℝ) ≤ Estar := by
        push_cast
        linarith
      exact_mod_cast hr
    exact h11_sector_comm S Δ r hinc hbar Rp τ₀ Y j hj' hSq hF
  · exact mul_zero _

/-- `[𝒟_reach†(Y), T] P_h = 0` for every operator `T` supported on at most `r` qubits. -/
theorem h11_sys_comm (Δ r : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ) {Estar : ℕ}
    (hlow : b / 2 * n + (r : ℝ) * Δ ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ : Op) {Sq : Finset (Fin n)} (hSq : Sq.card ≤ r)
    (T : Op) (hT : SupportedOn T Sq) (Y : Op) :
    (S.reachDecDual Estar Rp τ₀ Y * T - T * S.reachDecDual Estar Rp τ₀ Y) *
      specProj S.ham (b / 2 * n) = 0 := by
  obtain ⟨c, hc, hsupp⟩ := dec_supported_expansion hT
  rw [← hc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h : c p = 0
  · have h0 : c p • pauli p.1 p.2 = 0 := by
      rw [h]
      exact zero_smul ℂ (pauli p.1 p.2)
    rw [h0, mul_zero, zero_mul, sub_self, zero_mul]
  · have hh := h11_pauli_comm S Δ r hinc b hlow hbar Rp τ₀ Y hSq (hsupp p h)
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, hh]
    exact smul_zero (c p)

end Commutator

/-- Local commutator invariance under a linear Pauli energy barrier:
`[D_reach, T ⊗ I] (P_h ⊗ I) = 0` for `D_reach = (𝒟_reach† ⊗ id_R)(A)` and `P_h = 1{H₀ ≤ h n}`. -/
theorem lemma_7_2_proof {n m : ℕ} (S : StabCode n m) (Δ r : ℕ) (hinc : S.IncidenceLe Δ) (b : ℝ)
    (Estar : ℕ) (hlow : b / 2 * n + (r : ℝ) * Δ ≤ Estar) (hbar : S.BarrierGt Estar)
    (Rp : S.ReachReps Estar) (τ₀ : Qubits n →L[ℂ] Qubits n)
    (R : Type) [NormedAddCommGroup R] [InnerProductSpace ℂ R] [FiniteDimensional ℂ R]
    (A : (Qubits n ⊗[ℂ] R) →L[ℂ] (Qubits n ⊗[ℂ] R)) (Sq : Finset (Fin n)) (hSq : Sq.card ≤ r)
    (T : Qubits n →L[ℂ] Qubits n) (hT : SupportedOn T Sq) :
    (ampl (S.reachDecDual Estar Rp τ₀) R A * T.rTensor R -
        T.rTensor R * ampl (S.reachDecDual Estar Rp τ₀) R A) *
      (specProj S.ham (b / 2 * n)).rTensor R = 0 :=
  h11_ampl_commutator _ A T _ fun Y => h11_sys_comm S Δ r hinc b hlow hbar Rp τ₀ hSq T hT Y

end PassiveMemory
