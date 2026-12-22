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
| Remark after Proposition 2.1 | `fourier_remark` | `fourier_from_hartley`, `fourier_plancherel` |
| Theorem 2.3 | `theorem_2_3` | `l1_bound`, `factorization`, `convolution_inversion` (`Convolution/L1`), `l1_sharp` (`Convolution/Algebra`) |
| Formulas (2.6a), (2.6b) | `formulas_2_6` | `parity_formula`, `conjugation_formula` (`Convolution/Algebra`) |
| Property 1 | `property_1` | `star_bilinear`, `noncommutative`, `nonassociative`, `left_identity`, `no_two_sided_identity` |
| Formula (2.6c), module structure | `module_structure` | `module_law`, `module_complete`, `module_norm_equiv` |
| Property 2 | `property_2` | `titchmarsh` (`Convolution/Titchmarsh`) |
| Necessity of the weight | `property_2_weight_needed` | `unweighted_zero_divisors` (`Convolution/Titchmarsh`) |
| Algorithm 1 | `algorithm_1` | `algorithm1_correct`, `support_of_star` (`Convolution/Algorithm`) |
| Theorem 3.1 | `theorem_3_1` | `young_trilinear` (`Convolution/Young`) |
| Corollary 3.2 | `corollary_3_2` | `young`, `young_sup` |
| Lemma 3.3 | `lemma_3_3` | `J_norm` |
| Improved Young inequality | `improved_young_inequality` | `improved_young` |
| Theorem 3.4 | `theorem_3_4` | `sharp_young` |
| Lemma 4.1 | `lemma_4_1` | `hartley_HY`, `fourier_HY`, `inverse_hartley_HY` (`Fourier/HausdorffYoung`) |
| Remark after Lemma 4.1 | `sharpness_remark` | `fourier_HY_sharp`, `hartley_HY_sharp_endpoint` |
| Proposition 4.2 | `proposition_4_2` | `extended_factorization` |
| Theorem 4.3 | `theorem_4_3` | `convolution_HY`, `HY_sharp_at_122`, `convolution_HY_via_transforms` |
| Theorem 5.1 | `theorem_5_1` | `wave_exists_unique`, `wave_mixed_bound'` (`Equations/Wave`) |
| Remark after Theorem 5.1 | `wave_remark` | `wave_mixed_bound'` |
| Continuous dependence on the data | `wave_stability_uniform` | `wave_continuous_dependence` |
| Theorem 5.2 | `theorem_5_2` | `heat_exists_unique`, `heat_contractivity` (`Equations/Heat`) |
| Heat kernel | `heat_kernel` | `heat_bessel`, `heat_mass_positive` |
| Remark after Theorem 5.2 | `heat_remark` | `heat_stability`, `heat_mixed_bound'` |

## Where the proofs differ from the paper

The statements agree with the paper; some proofs take a shorter route in Lean.

* **Lemma 3.3.** The upper bound uses an elementary inequality on each pair `{n, -n}` instead of
  Riesz-Thorin interpolation.
* **Lemma 4.1.** Interpolation is carried out directly with Hadamard's three-lines theorem. The
  Hartley estimates follow from the Fourier estimates and the norm of `J`.
* **Theorem 4.3.** `convolution_HY` uses the improved Young inequality, as noted in the paper.
  `convolution_HY_via_transforms` follows the proof given in the paper.
* **Theorems 5.1 and 5.2.** The kernels are obtained from exponentials of bounded operators on `ℓ¹` and
  then identified through their Fourier transforms. This gives differentiability in time without
  differentiating the integrals.
* **Necessity of the weight.** The two spectra are explicit smooth functions of `cos (h y)`.
