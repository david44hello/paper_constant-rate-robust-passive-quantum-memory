# Constant-Rate Passive Quantum Memories Survive Thermal Noise and Perturbations Exponentially Long

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v3` (First version: December 17, 2026; This version: December 19, 2026)  
**Preprint:** [Hexagon: 2612.03661](https://hexagonmath.org/2612.03661) · [Zenodo (`v1`): 10.5281/zenodo.25348896](https://doi.org/10.5281/zenodo.25348896) · [Zenodo (`v2`): 10.5281/zenodo.25361983](https://doi.org/10.5281/zenodo.25361983) · [Zenodo (latest version): 10.5281/zenodo.25348895](https://doi.org/10.5281/zenodo.25348895)  
**Lean 4 formalization (`v3`):** https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v3/lean

This repository contains the frozen `v3` manuscript ([`paper/constant_rate_robust_passive_quantum_memory_v3.pdf`](paper/constant_rate_robust_passive_quantum_memory_v3.pdf)), public LaTeX source ([`paper/constant_rate_robust_passive_quantum_memory_v3.tex`](paper/constant_rate_robust_passive_quantum_memory_v3.tex) with [`paper/fig1_phase_diagram.pdf`](paper/fig1_phase_diagram.pdf) and [`paper/fig2_energy_windows.pdf`](paper/fig2_energy_windows.pdf)), and verified Lean 4 formalization companion (`lean/` and `comparator/`) for *Constant-Rate Passive Quantum Memories Survive Thermal Noise and Perturbations Exponentially Long*.

## Summary

We prove that any family of asymptotically good, bounded-degree binary CSS quantum locally testable codes on n qubits is a constant-rate passive quantum memory that survives low-temperature thermal noise and weak static perturbations with no active error correction. Below a positive temperature threshold, suppose we add any few-body perturbation whose global norm is below a constant per-qubit threshold that does not depend on temperature down to zero temperature. When we decode with the fixed minimum-weight decoder (an ideal map, not claimed efficient), we recover bare codewords on all Θ(n) logical qubits to exponentially small diamond-norm error for exponentially long times, and for low-syndrome noisy inputs we get the same stability relative to initial decoding. Our results cover Heisenberg-filtered dynamics, the Gaussian and shifted-Metropolis Chen–Kastoryano–Gilyén (CKG) quantum Gibbs samplers, and zero-temperature unitary evolution, giving unconditional constant-rate memories, exponential mixing-time lower bounds, exponentially small KMS gaps, and an extension to any bounded-degree stabilizer code whose Pauli energy barrier is linear. The proofs use no cluster expansions. To the extent permitted by Mathlib, the main results are verified in Lean.

## Lean 4 Formalization

To the extent permitted by Mathlib, the main results are verified in Lean 4 in [`lean/`](lean/) (78 proved statements, zero custom axioms, checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`), on qubits, in diamond norm, and with the decoder as a channel. Theorem 1.1 (local Markovian storage), Theorem 1.2(a) (Heisenberg-filtered generators), and Theorem 1.2(c) (unitary storage) are proved with no hypothesis taken from another paper. Theorem 1.2(b) (Gibbs samplers) is proved for the Gaussian and shifted-Metropolis generators constructed in Lean from the jump operators, given only [CKG25, Theorem I.1] (the constructed generator annihilates the Gibbs state); Lemma 5.3, Corollary 5.4, and Propositions 5.5 and 5.6 are proved. Theorem 1.3(i) is proved from the code family of [CHLT26, Theorem 1.2]. Theorem 1.3(ii) and (iii) are each proved as one theorem for every class of dynamics: with no hypothesis taken from another paper for the local and filtered classes, and for the Gibbs samplers in an abstract form that takes the bounds of Propositions 5.5 and 5.6 as hypotheses (and, for (ii), [CKG25, Theorem I.1]). Theorem 1.4 (stabilizer codes with a linear Pauli energy barrier), including its last sentence, is proved for the local and filtered classes and for unitary storage; its sampler parts are proved given the bounds of Propositions 5.5 and 5.6 for the reachability decoder, which are not proved, and, except for the KMS gap bound, [CKG25, Theorem I.1]. For master equations, the evolution is taken as a family of quantum channels solving the integrated equation. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope, hypotheses, and verification instructions.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/constant_rate_robust_passive_quantum_memory_v3.pdf` | Frozen `v3` manuscript PDF (24 pages; MD5 `90a3c232a0e9df417035750518081852`) |
| `paper/constant_rate_robust_passive_quantum_memory_v3.tex` | Public LaTeX source for `v3` (MD5 `4a3f302e93022b33ab2dbf7e2b8a618a`) |
| `paper/fig1_phase_diagram.pdf` | Figure 1 PDF included by the `v3` LaTeX source |
| `paper/fig2_energy_windows.pdf` | Figure 2 PDF included by the `v3` LaTeX source |
| `lean/` | Lean 4 formalization companion (`PassiveMemory`, Apache License 2.0) |
| `comparator/` | Independent `lake comparator` challenge harness (Apache License 2.0) |
| `SHA256SUMS` | SHA-256 checksums for all tracked repository files |

Earlier releases remain preserved at tags [`v1`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v1) and [`v2`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v2).

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
