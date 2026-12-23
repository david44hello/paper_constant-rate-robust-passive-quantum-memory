-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PassiveMemory.Defs
public import PassiveMemory.DefsLibrary
public import PassiveMemory.Proofs.Spectral
public import PassiveMemory.Proofs.DecoderPauli
public import PassiveMemory.Proofs.DecoderSector
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Sector projectors of a Pauli stabilizer code

The algebra of the check operators, the sector projectors `Π_j` and the spectral projections of the
check Hamiltonian of a Pauli stabilizer code.

The sector projector `Π_j` is the ordered product of the factors `p_a = (1 + (-1)^{j_a} C_a)/2`. All
factors commute, each is a Hermitian idempotent, the two factors of one check are orthogonal and sum
to the identity, and `C_a p_a = (-1)^{j_a} p_a`. The general facts about ordered products of
commuting factors are proved first, by induction on the number of factors.
-/

public section

namespace PassiveMemory

open Matrix

section Products

variable {M : Type*}

/-- Two ordered products of factors that commute across combine factor by factor. -/
theorem h8_ofFn_mul [Monoid M] : ∀ {k : ℕ} (f g : Fin k → M), (∀ a b, Commute (f a) (g b)) →
    (List.ofFn f).prod * (List.ofFn g).prod = (List.ofFn fun a => f a * g a).prod
  | 0, _, _, _ => by simp
  | k + 1, f, g, hc => by
    have hy : Commute (List.ofFn fun i : Fin k => f i.succ).prod (g 0) :=
      (Commute.list_prod_right _ (g 0) fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact (hc _ _).symm).symm
    have ih := h8_ofFn_mul (fun i : Fin k => f i.succ) (fun i => g i.succ) fun a b => hc _ _
    simp only [List.ofFn_succ, List.prod_cons, mul_assoc]
    rw [← mul_assoc (List.ofFn fun i : Fin k => f i.succ).prod, hy.eq, mul_assoc, ih]

/-- An idempotent factor that commutes with all factors is absorbed by the product. -/
theorem h8_ofFn_absorb [Monoid M] : ∀ {k : ℕ} (f : Fin k → M) (a : Fin k),
    (∀ b, Commute (f a) (f b)) → f a * f a = f a → f a * (List.ofFn f).prod = (List.ofFn f).prod
  | 0, _, a, _, _ => a.elim0
  | k + 1, f, a, hc, hi => by
    rw [List.ofFn_succ, List.prod_cons]
    cases a using Fin.cases with
    | zero => rw [← mul_assoc, hi]
    | succ b =>
      have ih := h8_ofFn_absorb (fun i : Fin k => f i.succ) b (fun c => hc c.succ) hi
      rw [← mul_assoc, (hc 0).eq, mul_assoc, ih]

/-- An element that moves every factor of `f` to the factor of `g` moves the products. -/
theorem h8_ofFn_intertwine [Monoid M] (P : M) : ∀ {k : ℕ} (f g : Fin k → M),
    (∀ a, P * f a = g a * P) → P * (List.ofFn f).prod = (List.ofFn g).prod * P
  | 0, _, _, _ => by simp
  | k + 1, f, g, h => by
    have ih := h8_ofFn_intertwine P (fun i : Fin k => f i.succ) (fun i => g i.succ) fun a => h _
    simp only [List.ofFn_succ, List.prod_cons, mul_assoc]
    rw [← ih, ← mul_assoc P, h 0, mul_assoc]

/-- The ordered product of commuting Hermitian factors is Hermitian. -/
theorem h8_ofFn_selfAdjoint [Monoid M] [StarMul M] : ∀ {k : ℕ} (f : Fin k → M),
    (∀ a, IsSelfAdjoint (f a)) → (∀ a b, Commute (f a) (f b)) → IsSelfAdjoint (List.ofFn f).prod
  | 0, _, _, _ => by
    rw [List.ofFn_zero, List.prod_nil]
    exact IsSelfAdjoint.one _
  | k + 1, f, hs, hc => by
    have ih := h8_ofFn_selfAdjoint (fun i : Fin k => f i.succ) (fun a => hs _) fun a b => hc _ _
    have hy : Commute (f 0) (List.ofFn fun i : Fin k => f i.succ).prod :=
      Commute.list_prod_right _ (f 0) fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact hc _ _
    rw [List.ofFn_succ, List.prod_cons]
    change star (f 0 * _) = _
    rw [star_mul, ih.star_eq, (hs 0).star_eq, hy.eq]

/-- If the factors of every slot sum to one, the products over all choices sum to one. -/
theorem h8_sum_ofFn [Semiring M] {β : Type*} [Fintype β] : ∀ {k : ℕ} (F : Fin k → β → M),
    (∀ a, ∑ s, F a s = 1) → ∑ j : Fin k → β, (List.ofFn fun a => F a (j a)).prod = 1
  | 0, _, _ => by simp
  | k + 1, F, hF => by
    have ih : ∑ j : Fin k → β, (List.ofFn fun i : Fin k => F i.succ (j i)).prod = 1 :=
      h8_sum_ofFn (fun i : Fin k => F i.succ) fun a => hF _
    calc ∑ j : Fin (k + 1) → β, (List.ofFn fun a => F a (j a)).prod
        = ∑ p : β × (Fin k → β),
            (List.ofFn fun a => F a (Fin.cons (α := fun _ => β) p.1 p.2 a)).prod :=
          (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ fun _ => rfl).symm
      _ = ∑ s, ∑ j : Fin k → β, F 0 s * (List.ofFn fun i : Fin k => F i.succ (j i)).prod := by
          rw [Fintype.sum_prod_type]
          simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
      _ = 1 := by simp only [← Finset.mul_sum, ih, mul_one, hF]

end Products

section HalfProjectors

variable {M : Type*} [Ring M] [Algebra ℂ M] {C : M}

theorem h8_P_idem (hC : C * C = 1) :
    ((1 / 2 : ℂ) • (1 + C)) * ((1 / 2 : ℂ) • (1 + C)) = (1 / 2 : ℂ) • (1 + C) := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hC]
  module

theorem h8_Q_idem (hC : C * C = 1) :
    ((1 / 2 : ℂ) • (1 - C)) * ((1 / 2 : ℂ) • (1 - C)) = (1 / 2 : ℂ) • (1 - C) := by
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hC]
  module

theorem h8_PQ (hC : C * C = 1) : ((1 / 2 : ℂ) • (1 + C)) * ((1 / 2 : ℂ) • (1 - C)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hC]
  module

theorem h8_QP (hC : C * C = 1) : ((1 / 2 : ℂ) • (1 - C)) * ((1 / 2 : ℂ) • (1 + C)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hC]
  module

theorem h8_CP (hC : C * C = 1) : C * ((1 / 2 : ℂ) • (1 + C)) = (1 / 2 : ℂ) • (1 + C) := by
  simp only [mul_smul_comm, mul_add, mul_one, hC]
  module

theorem h8_CQ (hC : C * C = 1) : C * ((1 / 2 : ℂ) • (1 - C)) = -((1 / 2 : ℂ) • (1 - C)) := by
  simp only [mul_smul_comm, mul_sub, mul_one, hC]
  module

theorem h8_PQ_sum : (1 / 2 : ℂ) • (1 + C) + (1 / 2 : ℂ) • (1 - C) = 1 := by
  module

theorem h8_comm_aff {X Y : M} (h : Commute X Y) (c d : ℂ) : Commute X (c • (1 + d • Y)) :=
  ((Commute.one_right X).add_right (h.smul_right d)).smul_right c

theorem h8_comm_aff2 {X Y : M} (h : Commute X Y) (c d e f : ℂ) :
    Commute (c • (1 + d • X)) (e • (1 + f • Y)) :=
  ((Commute.one_left _).add_left ((h8_comm_aff h e f).smul_left d)).smul_left c

end HalfProjectors

theorem h8_sign_zero : dec_sign 0 = 1 := by simp [dec_sign]

theorem h8_sign_one : dec_sign 1 = -1 := by simp [dec_sign]

theorem h8_sign_sq (s : ZMod 2) : dec_sign s * dec_sign s = 1 := by
  rcases qb_zmod2_cases s with rfl | rfl
  · rw [h8_sign_zero, mul_one]
  · rw [h8_sign_one]; norm_num

theorem h8_univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

theorem h8_hw_eq_zero {k : ℕ} (j : Fin k → ZMod 2) : hw j = 0 ↔ j = 0 := by
  rw [hw, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]
  simp

variable {n m : ℕ} (S : StabCode n m)

/-- The checks are Hermitian. -/
theorem ss_check_selfAdjoint (a : Fin m) : IsSelfAdjoint (S.check a) :=
  S.herm a

/-- The checks square to the identity. -/
theorem ss_check_sq (a : Fin m) : S.check a * S.check a = 1 :=
  S.sq a

/-- The checks commute. -/
theorem ss_check_comm (a b : Fin m) : Commute (S.check a) (S.check b) :=
  S.comm a b

/-- The syndrome is additive. -/
theorem ss_syn_add (x z x' z' : Fin n → ZMod 2) :
    S.syn (x + x') (z + z') = S.syn x z + S.syn x' z' := by
  funext a
  simp only [StabCode.syn, Pi.add_apply, dotProduct_add]
  ring

/-- The identity has zero syndrome. -/
theorem ss_syn_zero : S.syn (0 : Fin n → ZMod 2) 0 = 0 := by
  funext a
  simp [StabCode.syn]

/-- A Pauli string commutes or anticommutes with a check, according to its syndrome. -/
theorem ss_pauli_check (x z : Fin n → ZMod 2) (a : Fin m) :
    pauli x z * S.check a = (if S.syn x z a = 0 then (1 : ℂ) else -1) • (S.check a * pauli x z) := by
  change pauli x z * (S.ph a • pauli (S.cx a) (S.cz a)) =
    dec_sign (S.cz a ⬝ᵥ x + S.cx a ⬝ᵥ z) • ((S.ph a • pauli (S.cx a) (S.cz a)) * pauli x z)
  rw [mul_smul_comm, smul_mul_assoc, dec_mul, dec_mul, add_comm (S.cx a) x, add_comm (S.cz a) z,
    smul_smul, smul_smul, smul_smul]
  congr 1
  rw [dec_sign_add, dotProduct_comm z]
  linear_combination (-(S.ph a * dec_sign (S.cx a ⬝ᵥ z))) * h8_sign_sq (S.cz a ⬝ᵥ x)

/-- The product of two Pauli strings is a nonzero multiple of the Pauli string of the sum. -/
theorem ss_pauli_mul (x z x' z' : Fin n → ZMod 2) :
    ∃ c : ℂ, c ≠ 0 ∧ pauli x z * pauli x' z' = c • pauli (x + x') (z + z') :=
  ⟨dec_sign (z ⬝ᵥ x'), dec_sign_ne_zero _, dec_mul x z x' z'⟩

/-- The factor `(1 + (-1)^s C_a)/2` of a sector projector. -/
@[expose] noncomputable def h8_pr (a : Fin m) (s : ZMod 2) : Qubits n →L[ℂ] Qubits n :=
  (1 / 2 : ℂ) • (1 + dec_sign s • S.check a)

theorem h8_sector_eq (j : Fin m → ZMod 2) :
    S.sector j = (List.ofFn fun a => h8_pr S a (j a)).prod := rfl

theorem h8_pr_zero (a : Fin m) : h8_pr S a 0 = (1 / 2 : ℂ) • (1 + S.check a) := by
  rw [h8_pr, h8_sign_zero, one_smul]

theorem h8_pr_one (a : Fin m) : h8_pr S a 1 = (1 / 2 : ℂ) • (1 - S.check a) := by
  rw [h8_pr, h8_sign_one]
  module

theorem h8_pr_selfAdjoint (a : Fin m) (s : ZMod 2) : IsSelfAdjoint (h8_pr S a s) := by
  have h2 : IsSelfAdjoint (1 / 2 : ℂ) := by simp [IsSelfAdjoint]
  have hs : IsSelfAdjoint (dec_sign s) := by
    rcases qb_zmod2_cases s with rfl | rfl
    · rw [h8_sign_zero]; exact IsSelfAdjoint.one _
    · rw [h8_sign_one]; exact (IsSelfAdjoint.one _).neg
  have h1 : IsSelfAdjoint (dec_sign s • S.check a) := hs.smul (ss_check_selfAdjoint S a)
  have h3 : IsSelfAdjoint (1 + dec_sign s • S.check a) :=
    IsSelfAdjoint.add (R := Qubits n →L[ℂ] Qubits n) (IsSelfAdjoint.one _) h1
  exact h2.smul h3

theorem h8_pr_comm (a b : Fin m) (s t : ZMod 2) : Commute (h8_pr S a s) (h8_pr S b t) :=
  h8_comm_aff2 (ss_check_comm S a b) _ _ _ _

theorem h8_check_pr (a : Fin m) (s : ZMod 2) :
    S.check a * h8_pr S a s = dec_sign s • h8_pr S a s := by
  rcases qb_zmod2_cases s with rfl | rfl
  · rw [h8_pr_zero, h8_CP (ss_check_sq S a), h8_sign_zero, one_smul]
  · rw [h8_pr_one, h8_CQ (ss_check_sq S a), h8_sign_one]
    module

theorem h8_pr_idem (a : Fin m) (s : ZMod 2) : h8_pr S a s * h8_pr S a s = h8_pr S a s := by
  rcases qb_zmod2_cases s with rfl | rfl
  · rw [h8_pr_zero, h8_P_idem (ss_check_sq S a)]
  · rw [h8_pr_one, h8_Q_idem (ss_check_sq S a)]

theorem h8_pr_orth (a : Fin m) (s t : ZMod 2) (h : s ≠ t) : h8_pr S a s * h8_pr S a t = 0 := by
  rcases qb_zmod2_cases s with rfl | rfl <;> rcases qb_zmod2_cases t with rfl | rfl
  · exact absurd rfl h
  · rw [h8_pr_zero, h8_pr_one, h8_PQ (ss_check_sq S a)]
  · rw [h8_pr_zero, h8_pr_one, h8_QP (ss_check_sq S a)]
  · exact absurd rfl h

theorem h8_pr_sum (a : Fin m) : ∑ s : ZMod 2, h8_pr S a s = 1 := by
  rw [h8_univ_zmod2, Finset.sum_pair (by decide), h8_pr_zero, h8_pr_one, h8_PQ_sum]

theorem h8_pauli_pr (x z : Fin n → ZMod 2) (a : Fin m) (s : ZMod 2) :
    pauli x z * h8_pr S a s = h8_pr S a (s + S.syn x z a) * pauli x z := by
  have hc : pauli x z * S.check a = dec_sign (S.syn x z a) • (S.check a * pauli x z) :=
    ss_pauli_check S x z a
  rw [h8_pr, h8_pr, dec_sign_add]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hc, smul_smul]

/-- The sector projectors are Hermitian. -/
theorem ss_sector_selfAdjoint (j : Fin m → ZMod 2) : IsSelfAdjoint (S.sector j) := by
  rw [h8_sector_eq]
  exact h8_ofFn_selfAdjoint _ (fun a => h8_pr_selfAdjoint S a _) fun a b => h8_pr_comm S a b _ _

/-- The sector projectors are idempotent. -/
theorem ss_sector_idem (j : Fin m → ZMod 2) : S.sector j * S.sector j = S.sector j := by
  rw [h8_sector_eq, h8_ofFn_mul _ _ fun a b => h8_pr_comm S a b _ _]
  simp only [h8_pr_idem]

/-- Distinct sectors are orthogonal. -/
theorem ss_sector_orth (j k : Fin m → ZMod 2) (hjk : j ≠ k) : S.sector j * S.sector k = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hjk
  rw [h8_sector_eq, h8_sector_eq, h8_ofFn_mul _ _ fun a b => h8_pr_comm S a b _ _]
  exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨a, h8_pr_orth S a _ _ ha⟩)

/-- The sector projectors sum to the identity. -/
theorem ss_sector_sum : ∑ j : Fin m → ZMod 2, S.sector j = 1 :=
  h8_sum_ofFn (fun a s => h8_pr S a s) fun a => h8_pr_sum S a

/-- A check acts on a sector by its sign. -/
theorem ss_check_sector (a : Fin m) (j : Fin m → ZMod 2) :
    S.check a * S.sector j = (if j a = 0 then (1 : ℂ) else -1) • S.sector j := by
  change S.check a * S.sector j = dec_sign (j a) • S.sector j
  have hab : h8_pr S a (j a) * S.sector j = S.sector j :=
    h8_ofFn_absorb (fun b => h8_pr S b (j b)) a (fun b => h8_pr_comm S a b _ _) (h8_pr_idem S a _)
  calc S.check a * S.sector j = S.check a * (h8_pr S a (j a) * S.sector j) := by rw [hab]
    _ = (S.check a * h8_pr S a (j a)) * S.sector j := (mul_assoc _ _ _).symm
    _ = dec_sign (j a) • (h8_pr S a (j a) * S.sector j) := by rw [h8_check_pr, smul_mul_assoc]
    _ = dec_sign (j a) • S.sector j := by rw [hab]

/-- A Pauli string moves the sector `j` to the sector `j + syndrome`. -/
theorem ss_pauli_sector (x z : Fin n → ZMod 2) (j : Fin m → ZMod 2) :
    pauli x z * S.sector j = S.sector (j + S.syn x z) * pauli x z :=
  h8_ofFn_intertwine (pauli x z) (fun a => h8_pr S a (j a))
    (fun a => h8_pr S a ((j + S.syn x z) a)) fun a => h8_pauli_pr S x z a (j a)

/-- The check Hamiltonian is Hermitian. -/
theorem ss_ham_selfAdjoint : IsSelfAdjoint S.ham :=
  isSelfAdjoint_sum (R := Qubits n →L[ℂ] Qubits n) _ fun a _ =>
    qb_term_selfAdjoint _ (ss_check_selfAdjoint S a)

theorem h8_ham_term (a : Fin m) (j : Fin m → ZMod 2) :
    (1 / 2 : ℂ) • (1 - S.check a) * S.sector j = (if j a = 0 then (0 : ℂ) else 1) • S.sector j := by
  rw [smul_mul_assoc, sub_mul, one_mul, ss_check_sector]
  rcases qb_zmod2_cases (j a) with h | h
  · rw [ite_eq_left h, ite_eq_left h, one_smul, sub_self, smul_zero]
    exact (zero_smul ℂ _).symm
  · rw [h, ite_eq_right (by decide), ite_eq_right (by decide)]
    module

/-- The check Hamiltonian is the energy `|j|` on the sector `j`. -/
theorem ss_ham_sector (j : Fin m → ZMod 2) : S.ham * S.sector j = (hw j : ℂ) • S.sector j := by
  rw [StabCode.ham, Finset.sum_mul]
  simp only [h8_ham_term, ← Finset.sum_smul]
  congr 1
  simp only [hw, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ne_eq, ite_not]

/-- A spectral projection of the check Hamiltonian keeps or kills a sector. -/
theorem ss_specProj_sector (t : ℝ) (j : Fin m → ZMod 2) :
    specProj S.ham t * S.sector j = if (hw j : ℝ) ≤ t then S.sector j else 0 := by
  ext v : 1
  have he := DFunLike.congr_fun (ss_ham_sector S j) v
  have hh := dec_cut_value (ss_ham_selfAdjoint S)
    (a := (hw j : ℝ)) (v := S.sector j v) (by rw [Complex.ofReal_natCast]; exact he) t
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hh]
  split <;> rfl

/-- A spectral projection of the check Hamiltonian is the sum of the sectors below the level. -/
theorem ss_specProj (t : ℝ) :
    specProj S.ham t = ∑ j : Fin m → ZMod 2, if (hw j : ℝ) ≤ t then S.sector j else 0 := by
  calc specProj S.ham t = specProj S.ham t * ∑ j : Fin m → ZMod 2, S.sector j := by
        rw [ss_sector_sum, mul_one]
    _ = ∑ j : Fin m → ZMod 2, specProj S.ham t * S.sector j := Finset.mul_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun j _ => ss_specProj_sector S t j

/-- The code space projector is the sector of the zero pattern. -/
theorem ss_sector_zero : S.sector 0 = specProj S.ham 0 := by
  rw [ss_specProj S 0]
  have hc : ∀ j : Fin m → ZMod 2,
      (if (hw j : ℝ) ≤ 0 then S.sector j else 0) = if j = 0 then S.sector j else 0 := by
    intro j
    by_cases hj : j = 0
    · rw [ite_eq_left hj, ite_eq_left (by rw [(h8_hw_eq_zero j).mpr hj, Nat.cast_zero])]
    · rw [ite_eq_right hj, ite_eq_right (by rw [Nat.cast_nonpos, h8_hw_eq_zero]; exact hj)]
  rw [Finset.sum_congr rfl fun j _ => hc j, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

theorem h8_code_check (a : Fin m) : S.check a * S.sector 0 = S.sector 0 := by
  rw [ss_check_sector, Pi.zero_apply, ite_eq_left rfl, one_smul]

theorem h8_gen_scalar (a : Fin m) :
    ∃ c : ℂ, pauli (S.cx a) (S.cz a) * S.sector 0 = c • S.sector 0 := by
  refine ⟨S.ph a * dec_sign (S.cz a ⬝ᵥ S.cx a), ?_⟩
  calc pauli (S.cx a) (S.cz a) * S.sector 0
        = pauli (S.cx a) (S.cz a) * (S.check a * S.sector 0) := by rw [h8_code_check]
    _ = (pauli (S.cx a) (S.cz a) * S.check a) * S.sector 0 := (mul_assoc _ _ _).symm
    _ = _ := by
      rw [StabCode.check, mul_smul_comm, dec_mul, qb_add_self, qb_add_self, qb_pauli_zero_zero,
        smul_smul, smul_mul_assoc, one_mul]

theorem h8_pauli_add_eq (x z x' z' : Fin n → ZMod 2) :
    pauli (x + x') (z + z') = dec_sign (z ⬝ᵥ x') • (pauli x z * pauli x' z') := by
  rw [dec_mul, smul_smul, h8_sign_sq, one_smul]

/-- A Pauli string in the stabilizer group up to a phase acts as a scalar on the code space. -/
theorem ss_instab_scalar (x z : Fin n → ZMod 2) (h : S.InStab x z) :
    ∃ c : ℂ, pauli x z * S.sector 0 = c • S.sector 0 := by
  have key : ∀ p ∈ Submodule.span (ZMod 2) (Set.range fun a => (S.cx a, S.cz a)),
      ∃ c : ℂ, pauli p.1 p.2 * S.sector 0 = c • S.sector 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨a, rfl⟩ := hp
      exact h8_gen_scalar S a
    | zero => exact ⟨1, by rw [Prod.fst_zero, Prod.snd_zero, qb_pauli_zero_zero, one_mul, one_smul]⟩
    | add p q _ _ hp hq =>
      obtain ⟨c1, h1⟩ := hp
      obtain ⟨c2, h2⟩ := hq
      refine ⟨dec_sign (p.2 ⬝ᵥ q.1) * c2 * c1, ?_⟩
      rw [Prod.fst_add, Prod.snd_add, h8_pauli_add_eq, smul_mul_assoc, mul_assoc, h2, mul_smul_comm,
        h1, smul_smul, smul_smul]
    | smul r p _ hp =>
      rcases qb_zmod2_cases r with rfl | rfl
      · exact ⟨1, by rw [zero_smul, Prod.fst_zero, Prod.snd_zero, qb_pauli_zero_zero, one_mul,
          one_smul]⟩
      · rw [one_smul]; exact hp
  exact key (x, z) h

/-- The Hamming weight is subadditive. -/
theorem ss_hw_add_le (j k : Fin m → ZMod 2) : hw (j + k) ≤ hw j + hw k := by
  unfold hw
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  apply hi
  rw [hc.1, hc.2, add_zero]

theorem h8_syn_sum (x z : Fin n → ZMod 2) (a : Fin m) :
    S.syn x z a = ∑ i, (S.cz a i * x i + S.cx a i * z i) := by
  simp only [StabCode.syn, dotProduct, Finset.sum_add_distrib]

theorem h8_syn_support (x z : Fin n → ZMod 2) :
    (Finset.univ.filter fun a => S.syn x z a ≠ 0) ⊆
      (Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0).biUnion
        (fun i => Finset.univ.filter fun a : Fin m => S.cx a i ≠ 0 ∨ S.cz a i ≠ 0) := by
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rw [h8_syn_sum] at ha
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [Finset.mem_biUnion]
  refine ⟨i, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    exact hi (by rw [hc.1, hc.2, mul_zero, mul_zero, add_zero])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    exact hi (by rw [hc.1, hc.2, zero_mul, zero_mul, add_zero])

/-- A Pauli string of weight `w` anticommutes with at most `w Δ` checks. -/
theorem ss_hw_syn_le (Δ : ℕ) (hinc : S.IncidenceLe Δ) (x z : Fin n → ZMod 2) :
    hw (S.syn x z) ≤ pauliWt x z * Δ := by
  calc hw (S.syn x z) = (Finset.univ.filter fun a => S.syn x z a ≠ 0).card := rfl
    _ ≤ ((Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0).biUnion
          (fun i => Finset.univ.filter fun a : Fin m => S.cx a i ≠ 0 ∨ S.cz a i ≠ 0)).card :=
        Finset.card_le_card (h8_syn_support S x z)
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0 ∨ z i ≠ 0),
          (Finset.univ.filter fun a : Fin m => S.cx a i ≠ 0 ∨ S.cz a i ≠ 0).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0 ∨ z i ≠ 0), Δ :=
        Finset.sum_le_sum fun i _ => hinc i
    _ = pauliWt x z * Δ := by rw [Finset.sum_const, smul_eq_mul]; rfl

end PassiveMemory
