# Constant-Rate Passive Quantum Memories Survive Thermal Noise and Perturbations Exponentially Long

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v4` (First version: December 17, 2026; This version: December 20, 2026; Palomar registry link added and Lean scope wording clarified, mathematics unchanged)  
**Preprint:** [Hexagon: 2612.03661](https://hexagonmath.org/2612.03661) · [Zenodo (`v4`): 10.5281/zenodo.25452022](https://doi.org/10.5281/zenodo.25452022) · [Zenodo (`v1`): 10.5281/zenodo.25348896](https://doi.org/10.5281/zenodo.25348896) · [Zenodo (`v2`): 10.5281/zenodo.25361983](https://doi.org/10.5281/zenodo.25361983) · [Zenodo (latest version): 10.5281/zenodo.25348895](https://doi.org/10.5281/zenodo.25348895)  
**Palomar registry (`v2.01`):** [`PALOMAR-2026-12-19-000330`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000330&version=1) ([`tree/v2.01/lean`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v2.01/lean))  
**Lean 4 formalization (`v3` / `v4`):** https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v3/lean

This repository contains the frozen `v4` manuscript ([`paper/constant_rate_robust_passive_quantum_memory_v4.pdf`](paper/constant_rate_robust_passive_quantum_memory_v4.pdf)), public LaTeX source ([`paper/constant_rate_robust_passive_quantum_memory_v4.tex`](paper/constant_rate_robust_passive_quantum_memory_v4.tex) with [`paper/fig1_phase_diagram.pdf`](paper/fig1_phase_diagram.pdf) and [`paper/fig2_energy_windows.pdf`](paper/fig2_energy_windows.pdf)), and verified Lean 4 formalization companion (`lean/` and `comparator/`) for *Constant-Rate Passive Quantum Memories Survive Thermal Noise and Perturbations Exponentially Long*.

## Summary

We prove that any family of asymptotically good, bounded-degree binary CSS quantum locally testable codes on n qubits is a constant-rate passive quantum memory that survives low-temperature thermal noise and weak static perturbations with no active error correction. Below a positive temperature threshold, suppose we add any few-body perturbation whose global norm is below a constant per-qubit threshold that does not depend on temperature down to zero temperature. When we decode with the fixed minimum-weight decoder (an ideal map, not claimed efficient), we recover bare codewords on all Θ(n) logical qubits to exponentially small diamond-norm error for exponentially long times, and for low-syndrome noisy inputs we get the same stability relative to initial decoding. Our results cover Heisenberg-filtered dynamics, the Gaussian and shifted-Metropolis Chen–Kastoryano–Gilyén (CKG) quantum Gibbs samplers, and zero-temperature unitary evolution, giving unconditional constant-rate memories, exponential mixing-time lower bounds, exponentially small KMS gaps, and an extension to any bounded-degree stabilizer code whose Pauli energy barrier is linear. The proofs use no cluster expansions. Key deductions and supporting results are verified in Lean.

## Lean 4 Formalization

We verify the passive quantum memory theorems and supporting Gibbs-sampler bounds in Lean 4 in [`lean/`](lean/) from explicit hypotheses (78 proved statements, zero custom axioms, checked locally with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`), on qubits, in diamond norm, and with the decoder as a channel. Palomar registered the decoded-observable storage bounds for local and unitary dynamics and their supporting results at [`PALOMAR-2026-12-19-000330`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000330&version=1) (at tag `v2.01`, [`tree/v2.01/lean`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v2.01/lean)); the broader diamond-norm and decoder-as-channel formalization lives in [`lean/`](lean/) (published at `v3` and preserved at `v4`). Specifically: Theorem 1.1 (local Markovian storage), Theorem 1.2(a) (Heisenberg-filtered generators), and Theorem 1.2(c) (unitary storage) are proved with no hypothesis taken from another paper. Theorem 1.2(b) (Gibbs samplers) is proved for the Gaussian and shifted-Metropolis generators constructed in Lean from the jump operators, given only [CKG25, Theorem I.1] (the constructed generator annihilates the Gibbs state); Lemma 5.3, Corollary 5.4, and Propositions 5.5 and 5.6 are proved. Theorem 1.3(i) is proved from the code family of [CHLT26, Theorem 1.2]. Theorem 1.3(ii) and (iii) are each proved as one theorem for every class of dynamics: with no hypothesis taken from another paper for the local and filtered classes, and for the Gibbs samplers taking the minimum-weight decoder bounds of Propositions 5.5 and 5.6 as hypotheses (and, for (ii), [CKG25, Theorem I.1]). Theorem 1.4 (stabilizer codes with a linear Pauli energy barrier), including its last sentence, is proved for the local and filtered classes and for unitary storage; its sampler parts are proved given the corresponding reachability-decoder estimates (which are not proved) and, except for the KMS gap bound, [CKG25, Theorem I.1]. For master equations, the evolution is taken as a family of quantum channels solving the integrated equation. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope, hypotheses, and verification instructions.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/constant_rate_robust_passive_quantum_memory_v4.pdf` | Frozen `v4` manuscript PDF (24 pages; MD5 `d1f5378d89d72ad58b706e58b8f416cf`) |
| `paper/constant_rate_robust_passive_quantum_memory_v4.tex` | Public LaTeX source for `v4` (MD5 `d54397f77bdbd7e977a8baf81bcba2b1`) |
| `paper/fig1_phase_diagram.pdf` | Figure 1 PDF included by the `v4` LaTeX source |
| `paper/fig2_energy_windows.pdf` | Figure 2 PDF included by the `v4` LaTeX source |
| `lean/` | Lean 4 formalization companion (`PassiveMemory`, Apache License 2.0) |
| `comparator/` | Independent `lake comparator` challenge harness (Apache License 2.0) |
| `SHA256SUMS` | SHA-256 checksums for all tracked repository files |

Earlier releases remain preserved at tags [`v1`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v1), [`v2`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v2), [`v2.01`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v2.01), and [`v3`](https://github.com/david44hello/paper_constant-rate-robust-passive-quantum-memory/tree/v3).

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
