<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-19-000330](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000330&version=2).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_constant-rate-robust-passive-quantum-memory/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Constant-Rate Passive Quantum Memories

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory).

This folder proves the four main theorems of the paper, on `n` qubits, in diamond norm, with the decoder as a quantum channel. The Hamiltonian is `H = H₀ + V`: the check Hamiltonian `H₀` of a quantum code, and a perturbation `V` with terms on at most `r` qubits and `‖V‖ ≤ ε n`, `ε ≤ ε₀`. The statements are for all large `n`.

- **Theorem 1.1.** A CSS code with bounded qubit incidence, linear soundness (Q3) and linear distance stores its logical qubits with error `e^{-cn}` up to the time `e^{cn}`, under every local Markovian dynamics that keeps the Gibbs state of `H` and has rates at most `K₀ n^α₀`, for every `β ≥ β₀`. The decoder also removes Pauli noise of linear weight before the storage. A second statement starts from the usual soundness of locally testable codes.
- **Theorem 1.2.** The same holds (a) for Heisenberg-filtered generators with first-moment mass at most `K₀ n^α₀` and (b) at a fixed `β` for the Gaussian and the shifted-Metropolis Gibbs samplers of Chen, Kastoryano and Gilyén, multiplied by a factor `0 < κ ≤ n^c₀`. Their jumps act on at most `r_A` qubits each and are closed under adjoints, with `Σ ‖A^a‖² ≤ 1`. (c) At zero temperature the logical qubits are stored under the unitary evolution of `H` with error `(4 + 2εn) e^{-ηn/2}` up to the time `e^{ηn/2}`.
- **Theorem 1.3.** For every family of good locally testable codes: (i) storage with one common exponent on `Θ(n)` logical qubits, (ii) at every fixed `β ≥ β₀` and accuracy below 1/2, mixing times of at least `e^{cn}`, (iii) at every fixed `β ≥ β₀`, a KMS spectral gap of at most `e^{-c''n}` for every `c'' < c`, for time-independent generators with KMS detailed balance. Such families exist by [CHLT26, Theorem 1.2].
- **Theorem 1.4.** The same holds, with the reachability decoder, for every Pauli stabilizer code with bounded qubit incidence and a linear Pauli energy barrier. For the Gibbs samplers, the mixing times and the gap, the code must also have at least one logical qubit, and no check may be `±1`, as in the paper.

**What is assumed.** One result of others, from a preprint of 2026: that good locally testable codes exist, [CHLT26, Theorem 1.2]. It is the hypothesis `CHLT26` of the theorem `main_1_3`, and of no other theorem. There is no custom axiom. Two properties of the Gibbs samplers that the paper uses without proof are proved here: detailed balance, which it cites from [CKG25, Theorem I.1], and that the evolution `e^{tκℒ}` is a quantum channel.

**What is not in Lean.** The words "explicit, polynomial-time computable" in Theorem 1.3, and the second family of codes named in the paper, [GGJ26, Theorem 4.14]. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists the smaller points at its end.

All proofs use only Lean's three standard axioms. The one file with open proofs is `PassiveMemoryChallenge.lean`. It states the twelve compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script checks the hashes in `FROZEN_STATEMENTS_SHA256SUMS`, scans the sources, builds the library and `PassiveMemorySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `PassiveMemoryChallenge`. The comparator checks that file separately.

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
