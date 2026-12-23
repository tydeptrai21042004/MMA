# From the paper to Lean

`HFLean/MainResults.lean` restates each numbered result under its number in the paper (namespace
`HFLean.Paper`). The last column gives the underlying declarations (namespace `HFLean`) and their files.

## Definitions

| Paper | Lean | File |
|---|---|---|
| Lattice `T_h`, spaces `ℓp(T_h)` and their norms | `Seq`, `InSeq`, `seqNorm` | `Defs/Basic` |
| Spaces `Lp(-π/h, π/h)` | `InFreq`, `freqNorm` | `Defs/Basic` |
| Exponentially weighted space | `weighted` | `Defs/Basic` |
| Ordinary convolution | `conv` | `Defs/Basic` |
| Definition 2.2, the convolution | `star` | `Defs/Basic` |
| Operators `R`, `P_e`, `P_o`, `J`, `J⁻¹` | `reflect`, `evenPart`, `oddPart`, `J`, `Jinv` | `Defs/Basic` |
| Transforms `F`, `T_c`, `T_s`, `H` and inverses | `F`, `Tc`, `Ts`, `H`, `inverseF`, `inverseH` | `Fourier/Transforms` |
| Continuous extensions to `ℓp` | `Extension`, `FExt`, `HExt` | `Fourier/Transforms` |
| Discrete Laplacian | `laplacian` | `Equations/Multipliers` |
| Kernels `K_t`, `J_t`, `G_t` | `K`, `waveJ`, `G` | `Equations/Multipliers` |
| Initial value problems | `WaveIVP`, `HeatIVP` | `Equations/Multipliers` |

## Results

| Paper | `HFLean.Paper` | Proved in |
|---|---|---|
| Section 1, duality | `duality` | `finite_p_dual`, `dual_norm`, `infinity_predual`, `infinity_dual_not_l1` (`Fourier/Duality`) |
| Section 1, inversion formulas | `inversion_formulas` | `inverse_fourier`, `inverse_hartley` (`Fourier/Transforms`) |
| Proposition 2.1 | `proposition_2_1` | `hartley_plancherel` (`Fourier/HausdorffYoung`) |
| Remark 1 | `fourier_remark` | `fourier_from_hartley`, `fourier_plancherel` |
| Theorem 2.3 | `theorem_2_3` | `l1_bound`, `factorization`, `convolution_inversion` (`Convolution/L1`), `l1_sharp` (`Convolution/Algebra`) |
| Formulas (2.6), (2.7) | `formulas_2_6_2_7` | `parity_formula`, `conjugation_formula` (`Convolution/Algebra`) |
| Property 1 | `property_1` | `star_bilinear`, `noncommutative`, `nonassociative`, `left_identity`, `no_two_sided_identity` |
| Remark 2, module structure | `module_structure` | `module_law`, `module_complete`, `module_norm_equiv` |
| Property 2 | `property_2` | `titchmarsh` (`Convolution/Titchmarsh`) |
| Necessity of the weight | `property_2_weight_needed` | `unweighted_zero_divisors` (`Convolution/Titchmarsh`) |
| Algorithm 1 | `algorithm_1` | `algorithm1_correct`, `support_of_star` (`Convolution/Algorithm`) |
| Theorem 3.1 | `theorem_3_1` | `young_trilinear` (`Convolution/Young`) |
| Corollary 3.2 | `corollary_3_2` | `young`, `young_sup` |
| Lemma 3.3 | `lemma_3_3` | `J_norm` |
| Estimate (3.10) | `improved_young_inequality` | `improved_young` |
| Theorem 3.4 | `theorem_3_4` | `sharp_young` |
| Lemma 4.1 | `lemma_4_1` | `hartley_HY`, `fourier_HY`, `inverse_hartley_HY` (`Fourier/HausdorffYoung`) |
| Remark 4 | `sharpness_remark` | `fourier_HY_sharp`, `hartley_HY_sharp_endpoint` |
| Proposition 4.2 | `proposition_4_2` | `extended_factorization` |
| Theorem 4.3 | `theorem_4_3` | `convolution_HY`, `HY_sharp_at_122` |
| Theorem 5.1 | `theorem_5_1` | `wave_exists_unique`, `wave_mixed_bound'` (`Equations/Wave`) |
| Remark 6 | `wave_remark` | `wave_mixed_bound'` |
| Continuous dependence on the data | `wave_stability_uniform` | `wave_continuous_dependence` |
| Theorem 5.2 | `theorem_5_2` | `heat_exists_unique`, `heat_contractivity` (`Equations/Heat`) |
| Heat kernel | `heat_kernel` | `heat_bessel`, `heat_mass_positive` |
| Remark 7 | `heat_remark` | `heat_stability`, `heat_mixed_bound'` |

## How the proofs follow the paper

| Paper | Proof in the paper | In Lean |
|---|---|---|
| Theorem 3.1 | the functions `F`, `G`, `H` on `T_h × T_h`, formulas (3.2)-(3.6), Hölder's inequality for three functions | `young_trilinear`, with `hf_power_sum` (convexity and change of variables) and `holder_three` (`Convolution/Young`) |
| Lemma 3.3 | triangle inequality at `s = 1, ∞`, orthogonality at `s = 2`, Riesz-Thorin between `1, 2` and `2, ∞`, delta sequences for sharpness | `J_triangle`, `J_isometry_two`, `J_bound_finite`, `J_norm` (`Convolution/Young`) |
| Lemma 4.1 | the bound (4.3), the identity (4.4), Riesz-Thorin for `H`, `F` and `H⁻¹`, density | `hartley_one_top`, `hartley_two`, `interpolate_one_two`, `hartley_HY`, `fourier_HY`, `inverse_hartley_HY` (`Fourier/HausdorffYoung`) |
| Proposition 4.2 | finite truncations, (3.7) for the sequences, Hölder's inequality and the bound for `H⁻¹` for the transforms | `extended_factorization` (`Fourier/HausdorffYoung`) |
| Theorem 4.3 | Hölder's inequality (4.7), Lemma 4.1, Proposition 4.2 | `convolution_HY`; the second proof mentioned in Remark 5 is `convolution_HY_of_improved_young` |
| Theorem 5.1 | two integrations by parts in `y`, uniform bounds on compact time intervals, dominated convergence, Young's inequality, Gronwall's inequality | `inverse_decay` (`Equations/Multipliers`), `coefficient_bound`, `l1_dominated`, `kernel_C1` (`Equations/Kernels`), `star_C1Path`, `linear_unique` (`Equations/Evolution`), `wave_exists_unique` (`Equations/Wave`) |
| Theorem 5.2 | the same argument for `G_t`, the Bessel series, mass one | `heat_kernel_norm_derivative`, `heat_bessel`, `heat_mass_positive`, `heat_exists_unique` (`Equations/Heat`) |

The Riesz-Thorin theorem is not in mathlib v4.19.0. It is proved in `Fourier/RieszThorin`
(`riesz_thorin`) from Hadamard's three-lines theorem, for linear operators on simple functions.

Two remarks on details:

* **Plancherel theorem.** The paper cites it for the Hartley transform; here it is proved, by reduction to
  the Fourier transform through `J`.
* **Necessity of the weight.** The two spectra with disjoint supports are explicit smooth functions of
  `cos (h y)`.
