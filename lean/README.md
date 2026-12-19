# Lean proofs: passive quantum memories from good quantum locally testable codes

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory).

`PassiveMemory/Paper/Statements.lean` states 78 theorems. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives each claim of the paper its theorem and its status.

Lean 4 proves, with no hypothesis taken from another paper (status PROVED):

- **Theorem 1.1** (local Markovian storage), **Theorem 1.2(a)** (Heisenberg-filtered generators) and **Theorem 1.2(c)** (zero-temperature unitary storage), on `n` qubits, in diamond norm, with the minimum-weight decoder `𝒟` as a channel. Each gives both bounds of the paper: `‖𝒟 ∘ Φ_t ∘ ℰ_enc - id‖_◇` for every encoding isometry `W` onto the code space, and `‖𝒟 ∘ Φ_t ∘ ℱ - 𝒟 ∘ ℱ‖_◇` for every preparation channel `ℱ` with outputs in `ran P_{λ/2}`. The bound is `e^{-cn}` for `0 ≤ t ≤ e^{cn}` (Theorems 1.1 and 1.2(a)), and `(4 + 2εn)e^{-ηn/2}` for `|t| ≤ e^{ηn/2}` (Theorem 1.2(c)). In Theorems 1.1 and 1.2(a) the size `n₀` is part of the theorem. The evolution maps `Φ_t` are channels by hypothesis and satisfy the master equation in integrated form; the exponential of the generator is not constructed. The pre-storage Pauli noise sentence of Theorem 1.1 is its own theorem.
- **Theorem 1.3(ii)** (mixing-time lower bound and separation of the evolved codewords) and **Theorem 1.3(iii)** (exponentially small KMS spectral gap), each as one theorem for the local Markovian dynamics of Theorem 1.1 (`thm_1_3_ii_local`, `thm_1_3_iii_local`) and for the Heisenberg-filtered dynamics of Theorem 1.2(a) (`thm_1_3_ii_filtered`, `thm_1_3_iii_filtered`). In these four theorems the decoder is not a binder of the statement: the proof builds it. The abstract forms `thm_1_3_ii` and `thm_1_3_iii` take the storage bound as their hypothesis.
- **Theorem 1.4**, for Pauli stabilizer codes with a linear Pauli energy barrier and the reachability decoder: local Markovian storage, Heisenberg-filtered storage, unitary storage, and recovery from pre-storage Pauli noise; and its last ("Moreover") sentence, the mixing-time lower bound and the KMS gap bound, for the local class (`thm_1_4_mixing`, `thm_1_4_gap`) and the filtered class (`thm_1_4_mixing_filtered`, `thm_1_4_gap_filtered`). In these four theorems the reachability decoder is not a binder of the statement: the proof builds it, and its representatives exist by choice. With them: Definition 7.1 (the reachability decoder is a channel), Lemma 7.2, property (P1), the level condition (7.2), and the four reductions of Section 7 to the properties (P1)–(P3).
- The results these rest on: Proposition 2.1; Section 2.2 (minimum-weight representatives, the dimension `2^k` of the code space, the decoded observable); Definition 2.2 (the decoder is a channel); both assertions of Lemma 2.3; Lemmas 3.1 and 3.2; Proposition 4.1; Gibbs invariance from `L_t(σ_β) = 0` (Section 4.2); Lemma 4.2 (the one-observable estimate, equations (4.2) and (4.3), and the Hermitianization step); Lemma 5.1; Proposition 5.2; the two bounds of Appendix B. The 25 theorems of the previous release are kept, with the same statements.
- **The Gibbs samplers of Section 5.3**, constructed in `PassiveMemory/Defs/CKG.lean` from the Hamiltonian, the inverse temperature and a jump family: the Gaussian time filter, the operator Fourier transform, the Gaussian and shifted-Metropolis weights, the coherent term `B_γ` and the generator `ℒ_β`. Proved for them: the two weights are measurable with values in `[0, 1]` and the three frequency integrals of the generator converge (`sec_5_3_weight_gaussian`, `sec_5_3_weight_metropolis`, `sec_5_3_integrable`); all three parts of **Lemma 5.3** (`lemma_5_3_a`, `lemma_5_3_b`, `lemma_5_3_c`); **Corollary 5.4** (`cor_5_4`); **Proposition 5.5** (`prop_5_5`); **Proposition 5.6** (`prop_5_6`).

Lean 4 proves, with named hypotheses (status PROVED GIVEN or PROVED FROM CITED):

- **Theorem 1.2(b)** (exact Gibbs samplers) for the constructed generators (`thm_1_2_b_ckg`): PROVED GIVEN [CKG25, Theorem I.1]. The generator is `L = κℒ_β` with `0 < κ ≤ n^{c₀}`, where `ℒ_β` is the Gaussian or the shifted-Metropolis generator built in `Defs/CKG.lean` from a jump family on at most `r_A` qubits each. The only hypothesis taken from another paper is that the constructed generator annihilates the Gibbs state, `ℒ_β(σ_β) = 0`, the content of [CKG25, Theorem I.1]. The bounds of Propositions 5.5 and 5.6 are not hypotheses: they are theorems of this release.
- **Theorem 1.2(b), abstract form** (`thm_1_2_b`): PROVED GIVEN Propositions 5.5 and 5.6 of this paper and [CKG25, Theorem I.1]. The theorem is about an abstract time-independent generator `L` whose adjoint is `κ(i[B_γ, ·] + Φ_γ†)` with `0 < κ ≤ n^{c₀}`. Its hypotheses are `L(σ_β) = 0` (the content of [CKG25, Theorem I.1]) and the bounds of Propositions 5.5 and 5.6: `‖B_γ‖ ≤ C_b log(2 + β(Δ + ε₀)n)`, and for every decoded observable `D`, `‖Φ_γ†(D)‖ ≤ 2`, `‖Φ_γ†(D)Q‖ ≤ C₁(1 + ε₀)²(1 + β)²n²e^{-ηn/2}` and `‖[D, B_γ]Q‖ ≤ C_β n³e^{-ηn}`, with `Q = Q_{5λ/2}`. The sampler part of Theorem 1.4 (`thm_1_4_b`), the sampler reduction of Section 7 (`sec_7_reduction_sampler`), Theorem 1.3(ii) for the samplers (`thm_1_3_ii_sampler`) and the mixing-time part of the last sentence of Theorem 1.4 for the samplers (`thm_1_4_mixing_sampler`) have the same status and the same kind of hypotheses.
- **Theorem 1.3(iii) for the samplers** (`thm_1_3_iii_sampler`) and **the KMS gap part of the last sentence of Theorem 1.4 for the samplers** (`thm_1_4_gap_sampler`): PROVED GIVEN Propositions 5.5 and 5.6 of this paper. The generator is assumed to satisfy KMS detailed balance, and `L(σ_β) = 0` is derived from it; so [CKG25, Theorem I.1] is not a hypothesis. That the two CKG generators satisfy KMS detailed balance is a result of [CKG25] and is not a Lean statement.
- These seven older sampler theorems keep their status, because their statements take the bounds of Propositions 5.5 and 5.6 as hypotheses; for the minimum-weight decoder these bounds are now theorems (`prop_5_5`, `prop_5_6`), and for the reachability decoder of Theorem 1.4 they are not proved. In the four sampler theorems for Theorem 1.3(ii), (iii) and for the last sentence of Theorem 1.4, the decoder stays a binder of the statement, because the assumed bounds are stated for that decoder.
- **Theorem 1.3(i)** (explicit instantiation): PROVED FROM CITED [CHLT26, Theorem 1.2]. The code family of [CHLT26, Theorem 1.2] is an explicit hypothesis: for infinitely many `n`, a binary CSS code with `k ≥ αn`, distance at least `δn`, row and column weights at most `Δ_c`, `m_X, m_Z ≥ c_m n` and the normalized soundness inequality for both check matrices. The theorem concludes that (Q1)–(Q3) hold along this family with uniform constants. The words "explicit, polynomial-time computable" and the second family ([GGJ26, Theorem 4.14]) are CITED.

Not formalized: the syndrome coordinates `U` of Section 2.2; the example of Section 7 (a code with a linear Pauli energy barrier).

What is proved, what is proved given what, what is outside the formalization, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md). Notes for an auditor: [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 78 distinct declarations across 78 mapped rows (3 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
