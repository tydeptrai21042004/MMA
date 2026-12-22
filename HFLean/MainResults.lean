/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Convolution.Algorithm
import HFLean.Convolution.Titchmarsh
import HFLean.Equations.Heat
import HFLean.Fourier.Duality

/-!
# Main results of the paper

This file restates every numbered result of

> Tran Kim Huong, *Boundedness of the h-Hartley-Fourier Convolution Operator on
> `l_p(T_h)` Spaces and Applications*

under its number in the paper. Each proof only refers to the development in the other files, so
this file and `HFLean.Defs.Basic` are enough to check what has been formalized.

## Reading guide

* `0 < h` is the step of the lattice `T_h = h ℤ`, and `f n` stands for `f(nh)`.
* `InSeq h p f` means `f ∈ ℓp(T_h)`, and `seqNorm h p f` is its norm, in `ℝ≥0∞`.
* `InFreq h p V` and `freqNorm h p V` are the analogues on `[-π/h, π/h]` with measure `dy / 2π`.
* `star h f g` is the Hartley-Fourier convolution and `conv h f g` the ordinary one.
* `F`, `H`, `inverseF`, `inverseH` are the Fourier and Hartley transforms and their inverses.
* `FExt h q f V` means that `V` is the continuous extension of the Fourier transform to `f`,
  with values in `Lq`; `HExt` is the same for the Hartley transform.
* `recip p` is `1/p`, with `1/∞ = 0`, and `twoPower x` is `2 ^ x`.
* `convolutionBound h p q r C` states that `star` maps `ℓp × ℓq` to `ℓr` with constant `C`, the
  defining series being absolutely convergent; `bestConstant` adds that `C` is the least constant.
-/

namespace HFLean.Paper

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

variable (h : ℝ)

/-! ## Section 1: preliminaries -/

/-- For `1 ≤ p < ∞`, every bounded functional on `ℓp` is the pairing with a unique `g ∈ ℓq`. -/
theorem duality (hh : 0 < h) (p q : Exponent) (hp : p < ⊤) (he : conjugate p q)
    (L : Seq → ℂ) (hL : BoundedFunctional h p L) :
    ∃! g, InSeq h q g ∧ ∀ f, InSeq h p f → L f = pairing h f g :=
  finite_p_dual h hh p q hp he L hL

/-- The inversion formulas for the Fourier and Hartley transforms on `ℓ¹`. -/
theorem inversion_formulas (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    inverseF h (F h f) = f ∧ inverseH h (H h f) = f :=
  ⟨inverse_fourier h hh f hf, inverse_hartley h hh f hf⟩

/-! ## Section 2: the convolution operator -/

/-- **Proposition 2.1.** The Hartley transform extends to a unitary map onto `L²`. -/
theorem proposition_2_1 (hh : 0 < h) : Plancherel h (H h) :=
  hartley_plancherel h hh

/-- **Remark after Proposition 2.1.** The Fourier transform in terms of the Hartley transform,
and the Plancherel theorem for the Fourier transform. -/
theorem fourier_remark (hh : 0 < h) :
    (∀ f, InSeq h 1 f → ∀ y,
      F h f y = (1 - Complex.I) / 2 * H h f y + (1 + Complex.I) / 2 * H h f (-y)) ∧
    Plancherel h (F h) :=
  ⟨fun f hf y => fourier_from_hartley h hh f hf y, fourier_plancherel h hh⟩

/-- **Theorem 2.3.** Boundedness on `ℓ¹`, factorization and inversion formula, and optimality of
the constant `2`. -/
theorem theorem_2_3 (hh : 0 < h) :
    (∀ f g, InSeq h 1 f → InSeq h 1 g →
      InSeq h 1 (star h f g) ∧
      seqNorm h 1 (star h f g) ≤ 2 * seqNorm h 1 f * seqNorm h 1 g ∧
      H h (star h f g) = F h f * H h g ∧
      star h f g = inverseH h (F h f * H h g)) ∧
    bestConstant h 1 1 1 2 :=
  ⟨fun f g hf hg => ⟨(l1_bound h hh f g hf hg).2.1, (l1_bound h hh f g hf hg).2.2,
    factorization h hh f g hf hg, convolution_inversion h hh f g hf hg⟩, l1_sharp h hh⟩

/-- **Formulas (2.6a) and (2.6b).** The parity and conjugation formulas. -/
theorem formulas_2_6 (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) :
    star h f g = conv h (evenPart f) g + Complex.I • reflect (conv h (oddPart f) g) ∧
    star h f g = Jinv (conv h f (J g)) :=
  ⟨parity_formula h hh p q r he f g hf hg, conjugation_formula h hh p q r he f g hf hg⟩

/-- **Property 1.** The product is bilinear, neither commutative nor associative, and has the left
identity `h⁻¹ δ₀` but no two-sided identity. Continuity is `theorem_2_3`. -/
theorem property_1 (hh : 0 < h) :
    (∀ f f' g g', InSeq h 1 f → InSeq h 1 f' → InSeq h 1 g → InSeq h 1 g' → ∀ a b : ℂ,
      star h (a • f + b • f') g = a • star h f g + b • star h f' g ∧
      star h f (a • g + b • g') = a • star h f g + b • star h f g') ∧
    (∃ f g, InSeq h 1 f ∧ InSeq h 1 g ∧ star h f g ≠ star h g f) ∧
    (∃ f g k, InSeq h 1 f ∧ InSeq h 1 g ∧ InSeq h 1 k ∧
      star h (star h f g) k ≠ star h f (star h g k)) ∧
    (∀ g, star h (identitySeq h) g = g) ∧
    ¬ ∃ u, InSeq h 1 u ∧ ∀ f, InSeq h 1 f → star h u f = f ∧ star h f u = f :=
  ⟨fun f f' g g' hf hf' hg hg' a b =>
      star_bilinear h hh 1 1 1 (by simp [youngExponents, recip]) f f' g g' hf hf' hg hg' a b,
    noncommutative h hh, nonassociative h hh, left_identity h hh, no_two_sided_identity h hh⟩

/-- **Remark on the module structure.** The module law, the contractive action in the norm
`‖J f‖_q`, and the equivalence of that norm with the usual one. Completeness is
`HFLean.module_complete`. -/
theorem module_structure (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q) (a b f : Seq)
    (ha : InSeq h 1 a) (hb : InSeq h 1 b) (hf : InSeq h q f) :
    star h (conv h a b) f = star h a (star h b f) ∧
    seqNorm h q (J (star h a f)) ≤ seqNorm h 1 a * seqNorm h q (J f) ∧
    seqNorm h q (J f) ≤ A q * seqNorm h q f ∧ seqNorm h q f ≤ A q * seqNorm h q (J f) :=
  ⟨(module_law h hh q hq a b f ha hb hf).1, (module_law h hh q hq a b f ha hb hf).2,
    module_norm_equiv h hh q hq f hf⟩

/-- **Property 2** (Titchmarsh-type theorem). There are no zero divisors in the exponentially
weighted space. -/
theorem property_2 (hh : 0 < h) (f g : Seq) (hf : weighted h f) (hg : weighted h g)
    (hz : star h f g = 0) : f = 0 ∨ g = 0 :=
  titchmarsh h hh f g hf hg hz

/-- The weight in Property 2 cannot be omitted. -/
theorem property_2_weight_needed (hh : 0 < h) :
    ∃ f g, InSeq h 1 f ∧ InSeq h 1 g ∧ f ≠ 0 ∧ g ≠ 0 ∧ star h f g = 0 :=
  unweighted_zero_divisors h hh

/-- **Algorithm 1** returns the exact convolution, whose support lies in `[-2M, 2M]`. -/
theorem algorithm_1 (hh : 0 < h) (M : ℕ) (f g : Seq) (hf : supportedIn M f)
    (hg : supportedIn M g) :
    supportedIn (2 * M) (star h f g) ∧
    ∀ n : ℤ, n.natAbs ≤ 2 * M → algorithm1 h M f g n = star h f g n :=
  ⟨support_of_star h M f g hf hg, algorithm1_correct h hh M f g hf hg⟩

/-! ## Section 3: Young-type inequalities -/

/-- **Theorem 3.1** (Young-type theorem). -/
theorem theorem_3_1 (hh : 0 < h) (p q r : Exponent) (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hp' : p < ⊤) (hq' : q < ⊤) (hr' : r < ⊤) (he : recip p + recip q + recip r = 2)
    (f g k : Seq) (hf : InSeq h p f) (hg : InSeq h q g) (hk : InSeq h r k) :
    Summable (fun n : ℤ => ‖star h f g n * k n‖) ∧
    ENNReal.ofReal ‖pairing h (star h f g) k‖ ≤
      2 * seqNorm h p f * seqNorm h q g * seqNorm h r k :=
  young_trilinear h hh p q r hp hq hr hp' hq' hr' he f g k hf hg hk

/-- **Corollary 3.2** (Young-type inequality), including all endpoint exponents. -/
theorem corollary_3_2 (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r) :
    convolutionBound h p q r 2 :=
  young h hh p q r he

/-- **Lemma 3.3.** The operators `J` and `J⁻¹` have norm exactly `2 ^ |1/s - 1/2|` on `ℓs`. -/
theorem lemma_3_3 (hh : 0 < h) (s : Exponent) (hs : 1 ≤ s) :
    exactOperatorNorm h s J (twoPower |recip s - 1 / 2|) ∧
    exactOperatorNorm h s Jinv (twoPower |recip s - 1 / 2|) :=
  J_norm h hh s hs

/-- **The improved Young-type inequality** that follows Lemma 3.3. -/
theorem improved_young_inequality (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r) :
    convolutionBound h p q r (twoPower |recip r - 1 / 2| * twoPower |recip q - 1 / 2|) :=
  improved_young h hh p q r he

/-- **Theorem 3.4.** For `p = 1` the best constant is `2 ^ |2/q - 1|`. -/
theorem theorem_3_4 (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q) :
    bestConstant h 1 q q (twoPower |2 * recip q - 1|) :=
  sharp_young h hh q hq

/-! ## Section 4: Hausdorff-Young-type inequalities -/

/-- **Lemma 4.1.** The Hausdorff-Young inequalities for the Hartley transform, the Fourier
transform and the inverse Hartley transform. -/
theorem lemma_4_1 (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q) :
    HYBound h (H h) p q (twoPower (recip p - 1 / 2)) ∧
    HYBound h (F h) p q 1 ∧
    ∀ V, InFreq h p V → InSeq h q (inverseH h V) ∧
      seqNorm h q (inverseH h V) ≤ twoPower (recip p - 1 / 2) * freqNorm h p V :=
  ⟨hartley_HY h hh p q hp he, fourier_HY h hh p q hp he, inverse_hartley_HY h hh p q hp he⟩

/-- **Remark after Lemma 4.1.** The Fourier bound is sharp for all `1 ≤ p ≤ 2`, the Hartley bound
for `p = 1` and `p = 2`. -/
theorem sharpness_remark (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q) :
    (∀ C, HYBound h (F h) p q C → 1 ≤ C) ∧
    (p = 1 ∨ p = 2 → ∀ C, HYBound h (H h) p q C → twoPower (recip p - 1 / 2) ≤ C) :=
  ⟨fourier_HY_sharp h hh p q hp he, fun h12 => hartley_HY_sharp_endpoint h hh p q h12 he⟩

/-- **Proposition 4.2.** The inversion formula for the convolution on `ℓp × ℓq`. -/
theorem proposition_4_2 (hh : 0 < h) (p q r p' q' r' : Exponent)
    (hp : range12 p) (hq : range12 q) (hr : range12 r)
    (hpc : conjugate p p') (hqc : conjugate q q') (hrc : conjugate r r')
    (he : recip p' + recip q' = recip r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g)
    (V W : Spectrum) (hV : FExt h p' f V) (hW : HExt h q' g W) :
    InFreq h r (V * W) ∧ InSeq h r' (star h f g) ∧ star h f g = inverseH h (V * W) :=
  extended_factorization h hh p q r p' q' r' hp hq hr hpc hqc hrc he f g hf hg V W hV hW

/-- **Theorem 4.3** (Hausdorff-Young-type inequality), and the optimality of the constant `1`
for `p = 1`, `q = r = 2`. -/
theorem theorem_4_3 (hh : 0 < h) :
    (∀ p q r p' q' r' : Exponent, range12 p → range12 q → range12 r →
      conjugate p p' → conjugate q q' → conjugate r r' → recip p' + recip q' = recip r →
      convolutionBound h p q r' (twoPower (1 - recip p))) ∧
    bestConstant h 1 2 2 1 :=
  ⟨convolution_HY h hh, HY_sharp_at_122 h hh⟩

/-! ## Section 5: applications -/

/-- **Theorem 5.1** (wave equation), for all `1 ≤ p ≤ ∞`. The formula
`u(t) = K_t ⋆ f + J_t ⋆ g` gives the unique `C²` solution on `[0, T]`, and the `ℓp` norm of the
solution is controlled by the `ℓ¹` norms of the kernels. -/
theorem theorem_5_1 (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (T c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h p g) :
    WaveIVP h p T c f g (fun t => star h (K h c t) f + star h (waveJ h c t) g) ∧
    (∀ u, WaveIVP h p T c f g u →
      EqOn u (fun t => star h (K h c t) f + star h (waveJ h c t) g) (Icc 0 T)) ∧
    ∀ t, seqNorm h p (star h (K h c t) f + star h (waveJ h c t) g) ≤
        seqNorm h 1 (K h c t) * seqNorm h p f + seqNorm h 1 (waveJ h c t) * seqNorm h p g ∧
      seqNorm h 1 (K h c t) * seqNorm h p f + seqNorm h 1 (waveJ h c t) * seqNorm h p g < ⊤ :=
  ⟨(wave_exists_unique h hh p hp T c hT hc f g hf hg).1,
    (wave_exists_unique h hh p hp T c hT hc f g hf hg).2,
    fun t => (wave_mixed_bound' h hh c t hc 1 p p (by simp [youngExponents, recip, hp])
      f g hf hg).2⟩

/-- **Remark after Theorem 5.1.** Mixed-norm bounds for the wave equation. The cases of the remark
are special choices of the exponents. -/
theorem wave_remark (hh : 0 < h) (c t : ℝ) (hc : 0 < c) (p q r : Exponent)
    (he : youngExponents p q r) (f g : Seq) (hf : InSeq h q f) (hg : InSeq h q g) :
    seqNorm h r (waveSolution h c f g t) ≤
      seqNorm h p (K h c t) * seqNorm h q f + seqNorm h p (waveJ h c t) * seqNorm h q g ∧
    seqNorm h p (K h c t) * seqNorm h q f + seqNorm h p (waveJ h c t) * seqNorm h q g < ⊤ :=
  (wave_mixed_bound' h hh c t hc p q r he f g hf hg).2

/-- Continuous dependence of the wave solution on the data, uniformly on `[0, T]`. -/
theorem wave_stability_uniform (hh : 0 < h) (T c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (p : Exponent) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f g f' g',
      InSeq h p f → InSeq h p g → InSeq h p f' → InSeq h p g' → ∀ t ∈ Icc (0 : ℝ) T,
        seqNorm h p (waveSolution h c f g t - waveSolution h c f' g' t) ≤
          C * (seqNorm h p (f - f') + seqNorm h p (g - g')) :=
  wave_continuous_dependence h hh T c hT hc p hp

/-- **Theorem 5.2** (heat equation), for all `1 ≤ p ≤ ∞`. The formula `u(t) = G_t ⋆ f` gives the
unique `C¹` solution on `[0, T]`, and the solution operator is a contraction. -/
theorem theorem_5_2 (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (T κ : ℝ) (hT : 0 < T) (hκ : 0 < κ)
    (f : Seq) (hf : InSeq h p f) :
    HeatIVP h p T κ f (fun t => star h (G h κ t) f) ∧
    (∀ u, HeatIVP h p T κ f u → EqOn u (fun t => star h (G h κ t) f) (Icc 0 T)) ∧
    ∀ t, 0 ≤ t → seqNorm h 1 (G h κ t) = 1 ∧ seqNorm h p (star h (G h κ t) f) ≤ seqNorm h p f :=
  ⟨(heat_exists_unique h hh p hp T κ hT hκ f hf).1, (heat_exists_unique h hh p hp T κ hT hκ f hf).2,
    fun t ht => ⟨(heat_mass_positive h hh κ t hκ ht).2.2,
      (heat_contractivity h hh κ t hκ ht p hp f hf).2⟩⟩

/-- **The heat kernel** in terms of modified Bessel functions; it is nonnegative with mass one. -/
theorem heat_kernel (hh : 0 < h) (κ t : ℝ) (hκ : 0 < κ) (ht : 0 ≤ t) :
    (∀ n : ℤ, G h κ t n = ((h⁻¹ * Real.exp (-(2 * κ * t / h ^ 2)) *
      besselI n.natAbs (2 * κ * t / h ^ 2) : ℝ) : ℂ)) ∧
    (∀ n, (G h κ t n).im = 0 ∧ 0 ≤ (G h κ t n).re) ∧
    pairing h (G h κ t) (fun _ => 1) = 1 :=
  ⟨heat_bessel h hh κ t hκ ht, (heat_mass_positive h hh κ t hκ ht).1,
    (heat_mass_positive h hh κ t hκ ht).2.1⟩

/-- **Remark after Theorem 5.2.** Stability and mixed-norm bounds for the heat equation. -/
theorem heat_remark (hh : 0 < h) (κ t : ℝ) (hκ : 0 < κ) (ht : 0 ≤ t) :
    (∀ p : Exponent, 1 ≤ p → ∀ f f', InSeq h p f → InSeq h p f' →
      seqNorm h p (heatSolution h κ f t - heatSolution h κ f' t) ≤ seqNorm h p (f - f')) ∧
    ∀ p q r : Exponent, youngExponents p q r → ∀ f, InSeq h q f →
      seqNorm h r (heatSolution h κ f t) ≤ seqNorm h p (G h κ t) * seqNorm h q f ∧
      seqNorm h p (G h κ t) * seqNorm h q f < ⊤ :=
  ⟨fun p hp f f' hf hf' => heat_stability h hh κ t hκ ht p hp f f' hf hf',
    fun p q r he f hf => (heat_mixed_bound' h hh κ t hκ ht p q r he f hf).2⟩

end

end HFLean.Paper
