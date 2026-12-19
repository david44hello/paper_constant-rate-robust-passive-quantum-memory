# Kernel axiom audit

Lean reported dependencies for 78 distinct declarations in 78 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PassiveMemory.app_b_check_bounds` | 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.app_b_gibbs_lower` | 82 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.cor_5_4` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.def_2_2_decoder_channel` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.def_7_1_reach_decoder` | 79 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_2_3_bandwidth` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_2_3_commutator` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_2_3_commutator_ref` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_1` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2_qubits` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_3_2_reference` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_diamond` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_hermitianization` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_observable` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_4_2_states` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_a` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_b` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_1_c` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_3_a` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_3_b` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_5_3_c` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.lemma_7_2` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_counts` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_sound` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_2_1_sound_rate` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_4_1` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_5_2` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_5_5` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.prop_5_6` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_code_dim` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_decoded_obs` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_decoded_obs_ref` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_2_2_reps_exist` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_4_2_gibbs_invariance` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_5_3_integrable` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_5_3_weight_gaussian` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_5_3_weight_metropolis` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_bandwidth` | 76 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_level` | 78 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_reduction_filtered` | 73 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_reduction_local` | 72 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_reduction_sampler` | 74 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.sec_7_reduction_unitary` | 75 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_abstract` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_n0` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_pauli_noise` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_qubits` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_1_qubits_ref` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_a` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_b` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_b_ckg` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_c` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_c_abstract` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_c_qubits` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_2_c_qubits_ref` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_i` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_ii` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_ii_filtered` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_ii_local` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_ii_sampler` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_iii` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_iii_filtered` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_iii_gap` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_iii_local` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_3_iii_sampler` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_a` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_b` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_c` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_gap` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_gap_filtered` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_gap_sampler` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_mixing` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_mixing_filtered` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_mixing_sampler` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `PassiveMemory.thm_1_4_pauli_noise` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
