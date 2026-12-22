# HFLean

A Lean 4 formalization of the paper

> Tran Kim Huong, *Boundedness of the h-Hartley-Fourier Convolution Operator on l_p(T_h) Spaces and
> Applications*.

The paper studies the convolution on the lattice `T_h = hℤ` that satisfies `H(f ⋆ g) = (F f)(H g)`, where
`F` and `H` are the discrete Fourier and Hartley transforms. It proves Young-type and Hausdorff-Young-type
inequalities, finds the best constant when `p = 1`, and applies the results to the wave and heat equations
on `T_h`.

**Every theorem, proposition, lemma, corollary and property of the paper is proved.** The library
contains no `sorry` and uses only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Where to start

* [`HFLean/MainResults.lean`](HFLean/MainResults.lean) states the results under their numbers in the paper.
* [`HFLean/Defs/Basic.lean`](HFLean/Defs/Basic.lean) contains the basic definitions.
* [`docs/paper-to-lean.md`](docs/paper-to-lean.md) maps the paper to the Lean declarations and lists the
  proofs that differ from the paper.

For example, Theorem 3.4 reads

```lean
theorem theorem_3_4 (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q) :
    bestConstant h 1 q q (twoPower |2 * recip q - 1|)
```

## Building

Install [elan](https://github.com/leanprover/elan), then run in this directory:

```bash
lake exe cache get                       # download compiled mathlib files
lake build                               # check all proofs
lake env lean scripts/CheckAxioms.lean   # check the axioms
```

The project uses Lean 4.19.0 and mathlib v4.19.0; all dependency versions are fixed in
`lake-manifest.json`.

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
│   ├── Extension.lean       extensions to ℓp, converse Hölder inequality
│   ├── Interpolation.lean   Hausdorff-Young for 1 < p < 2
│   ├── HausdorffYoung.lean  Section 4 and Proposition 2.1
│   └── Duality.lean         dual spaces
├── Convolution/
│   ├── L1.lean              Theorem 2.3
│   ├── OrdinaryYoung.lean   the classical discrete Young inequality
│   ├── Algebra.lean         Property 1 and the module structure
│   ├── Young.lean           Section 3
│   ├── Algorithm.lean       Algorithm 1
│   └── Titchmarsh.lean      Property 2
└── Equations/
    ├── Multipliers.lean     Laplacian, kernels, initial value problems
    ├── Evolution.lean       linear evolution equations in ℓp
    ├── Wave.lean            Theorem 5.1
    └── Heat.lean            Theorem 5.2
```

## Conventions

* A function on `T_h` is a map `f : ℤ → ℂ`, with `f n` standing for `f(nh)`. The assumption `0 < h` is explicit.
* Exponents and norms take values in `[0, ∞]`, so `p = ∞` is treated like the other exponents.
* `star` is defined by the four-term series of Definition 2.2. Its absolute convergence is part of each
  boundedness theorem.
* A solution of an initial value problem is a path that is continuously differentiable in the `ℓp` norm on
  `[0, T]`, with one-sided derivatives at the endpoints. Uniqueness is stated on `[0, T]`.

## Scope

The following parts of the paper are not formalized:

* the numerical experiments, figures and reported rounding errors;
* the inequalities on `ℝⁿ` quoted in the introduction, which the paper cites from the literature.

The `O(N log N)` cost of Algorithm 1 is proved under the hypothesis that the FFT has this cost.

## Use of AI

The Lean code was developed with the assistance of AI tools. All proofs are checked by Lean.

## Citation and license

See [`CITATION.cff`](CITATION.cff). The code is released under the [Apache License 2.0](LICENSE).
