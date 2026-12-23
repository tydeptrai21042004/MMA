# HFLean: the h-Hartley-Fourier convolution in Lean 4

This repository contains the Lean 4 formalization that accompanies the paper

> **Boundedness of the h-Hartley-Fourier Convolution Operator on l_p(T_h) Spaces and Applications**
> Tran Kim Huong, Hanoi University of Science and Technology (HUST), Hanoi, Vietnam

The paper refers to this repository in its declarations, under "Code availability".

The paper studies the convolution `f ⋆ g` on the lattice `T_h = hℤ` that satisfies
`H(f ⋆ g) = (F f)(H g)`, where `F` and `H` are the discrete Fourier and Hartley transforms. It proves
Young-type and Hausdorff-Young-type inequalities, finds the best constant when `p = 1`, and applies the
results to the wave and heat equations on `T_h`.

**Every theorem, proposition, lemma, corollary and property of the paper is proved in this library.** It
contains no `sorry` and uses only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## The results of the paper in Lean

[`HFLean/MainResults.lean`](HFLean/MainResults.lean) states the results in the order of the paper, in the
namespace `HFLean.Paper`.

| Paper | Lean | Proved in |
|---|---|---|
| Proposition 2.1 (Plancherel) | `proposition_2_1` | [`Fourier/HausdorffYoung`](HFLean/Fourier/HausdorffYoung.lean) |
| Definition 2.2 (the convolution) | `star` | [`Defs/Basic`](HFLean/Defs/Basic.lean) |
| Theorem 2.3 (bound on l_1, factorization, inversion) | `theorem_2_3` | [`Convolution/L1`](HFLean/Convolution/L1.lean) |
| Formulas (2.6), (2.7) | `formulas_2_6_2_7` | [`Convolution/Algebra`](HFLean/Convolution/Algebra.lean) |
| Property 1 (algebraic properties) | `property_1` | [`Convolution/Algebra`](HFLean/Convolution/Algebra.lean) |
| Remark 2 (module structure) | `module_structure` | [`Convolution/Algebra`](HFLean/Convolution/Algebra.lean) |
| Property 2 (Titchmarsh-type theorem) | `property_2` | [`Convolution/Titchmarsh`](HFLean/Convolution/Titchmarsh.lean) |
| Algorithm 1 (exactness) | `algorithm_1` | [`Convolution/Algorithm`](HFLean/Convolution/Algorithm.lean) |
| Theorem 3.1 (Young-type theorem) | `theorem_3_1` | [`Convolution/Young`](HFLean/Convolution/Young.lean) |
| Corollary 3.2 (Young-type inequality) | `corollary_3_2` | [`Convolution/Young`](HFLean/Convolution/Young.lean) |
| Lemma 3.3 (norm of J) | `lemma_3_3` | [`Convolution/Young`](HFLean/Convolution/Young.lean) |
| Theorem 3.4 (best constant) | `theorem_3_4` | [`Convolution/Young`](HFLean/Convolution/Young.lean) |
| Lemma 4.1 (Hausdorff-Young for the transforms) | `lemma_4_1` | [`Fourier/HausdorffYoung`](HFLean/Fourier/HausdorffYoung.lean) |
| Proposition 4.2 (inversion formula on l_p × l_q) | `proposition_4_2` | [`Fourier/HausdorffYoung`](HFLean/Fourier/HausdorffYoung.lean) |
| Theorem 4.3 (Hausdorff-Young-type inequality) | `theorem_4_3` | [`Fourier/HausdorffYoung`](HFLean/Fourier/HausdorffYoung.lean) |
| Theorem 5.1 (wave equation) | `theorem_5_1` | [`Equations/Wave`](HFLean/Equations/Wave.lean) |
| Theorem 5.2 (heat equation) | `theorem_5_2` | [`Equations/Heat`](HFLean/Equations/Heat.lean) |

The proofs of Theorem 3.1, Lemma 3.3, Lemma 4.1, Theorem 4.3, Theorem 5.1 and Theorem 5.2 follow the
proofs in the paper; [`docs/paper-to-lean.md`](docs/paper-to-lean.md) describes this correspondence and
lists the definitions and the remarks. For example, Theorem 3.4 reads

```lean
theorem theorem_3_4 (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q) :
    bestConstant h 1 q q (twoPower |2 * recip q - 1|)
```

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), then run

```bash
git clone https://github.com/tydeptrai21042004/MMA.git
cd MMA
lake exe cache get                       # download compiled mathlib files
lake build                               # check all proofs
lake env lean scripts/CheckAxioms.lean   # check the axioms
```

The last command should print

```
357 theorems checked; axioms used: [propext, Quot.sound, Classical.choice]
```

The project uses Lean 4.19.0 and mathlib v4.19.0; all dependency versions are fixed in
[`lake-manifest.json`](lake-manifest.json).

## Structure

```
HFLean/
├── MainResults.lean         the results of the paper, by number
├── Defs/
│   ├── Basic.lean           lattice, norms, exponents, convolutions, the operator J
│   └── Parity.lean          reflection and parity
├── Fourier/
│   ├── Transforms.lean      transforms, inversion formulas, extensions
│   ├── Parseval.lean        Parseval's identity
│   ├── Extension.lean       extensions to l_p, converse Hölder inequality
│   ├── RieszThorin.lean     the Riesz-Thorin interpolation theorem
│   ├── HausdorffYoung.lean  Proposition 2.1 and Section 4
│   └── Duality.lean         dual spaces
├── Convolution/
│   ├── L1.lean              Theorem 2.3
│   ├── OrdinaryYoung.lean   the classical discrete Young inequality
│   ├── Truncation.lean      finitely supported sequences and their density
│   ├── Algebra.lean         Property 1 and the module structure
│   ├── Young.lean           Section 3
│   ├── Algorithm.lean       Algorithm 1
│   └── Titchmarsh.lean      Property 2
└── Equations/
    ├── Multipliers.lean     Laplacian, kernels, initial value problems
    ├── Evolution.lean       linear evolution equations in l_p, uniqueness
    ├── Kernels.lean         integration by parts, regularity in time of the kernels
    ├── Wave.lean            Theorem 5.1
    └── Heat.lean            Theorem 5.2
```

## Conventions

* A function on `T_h` is a map `f : ℤ → ℂ`, with `f n` standing for `f(nh)`. The assumption `0 < h` is explicit.
* Exponents and norms take values in `[0, ∞]`, so `p = ∞` is treated like the other exponents.
* `star` is defined by the four-term series of Definition 2.2. Its absolute convergence is part of each
  boundedness theorem.
* For `1 ≤ p ≤ 2`, the transforms on `l_p` are limits of the transforms of finite truncations, as in
  Section 4.1 of the paper.
* A solution of an initial value problem is a path that is continuously differentiable in the `l_p` norm on
  `[0, T]` (twice for the wave equation), with one-sided derivatives at the endpoints.

## Scope

The following parts of the paper are not formalized:

* the numerical experiments, figures and reported rounding errors;
* the inequalities on `ℝⁿ` quoted in the introduction, which the paper cites from the literature.

The `O(N log N)` cost of Algorithm 1 is proved under the hypothesis that the FFT has this cost.

## Citation

If you use this code, please cite the paper:

```bibtex
@unpublished{TranHFConvolution,
  author = {Tran, Kim Huong},
  title  = {Boundedness of the $h$-{Hartley}-{Fourier} Convolution Operator on
            $l_p(\mathbb{T}_h)$ Spaces and Applications},
  note   = {Manuscript},
  year   = {2026}
}
```

The code itself can be cited with [`CITATION.cff`](CITATION.cff).

## License

The code is released under the [Apache License 2.0](LICENSE).
