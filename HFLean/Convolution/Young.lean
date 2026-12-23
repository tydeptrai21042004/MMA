/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Convolution.Algebra
import HFLean.Convolution.Truncation
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Young-type inequalities and the best constant

Theorem 3.1, Corollary 3.2, the exact norm of `J` (Lemma 3.3), the improved Young inequality and
the best constant for `p = 1` (Theorem 3.4).
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

theorem star_absolute (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) : AbsolutelyDefined f g := by
  have h₁ := (ordinary_young h hh p q r he f g hf hg).1
  have h₂ := (ordinary_young h hh p q r he f (reflect g) hf (reflect_mem h q g hg)).1
  intro n
  have ha := h₁ n
  have hb : Summable (fun m : ℤ => ‖f m * g (n+m)‖) := by
    simpa [reflect, neg_sub, sub_neg_eq_add, add_comm] using h₂ (-n)
  have hc' := h₁ (-n)
  have hd : Summable (fun m : ℤ => ‖f m * g (-n+m)‖) := by
    simpa [reflect, neg_sub, sub_eq_add_neg, add_comm] using h₂ n
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (((ha.add hb).add hc').add hd)
  intro m
  have hle := hfSummand_enorm g n m
  have hmul := mul_le_mul_left' hle ‖f m‖ₑ
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ ‖f m * g (n-m)‖ + ‖f m * g (n+m)‖ + ‖f m * g
      (-n-m)‖)
    (norm_nonneg _), ENNReal.ofReal_add (by positivity : 0 ≤ ‖f m * g (n-m)‖ + ‖f m * g (n+m)‖)
    (norm_nonneg _), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ofReal_norm_eq_enorm, enorm_mul, mul_add] using hmul

theorem reflect_norm (p : Exponent) (f : Seq) : seqNorm h p (reflect f) = seqNorm h p f :=
  seqNorm_perm h p f (Equiv.neg ℤ)

theorem parity_norm_le (p : Exponent) (hp : 1 ≤ p) (f : Seq) :
    seqNorm h p (evenPart f) ≤ seqNorm h p f ∧
    seqNorm h p (oddPart f) ≤ seqNorm h p f := by
  have h1 : evenPart f = (1/2 : ℂ) • (f+reflect f) := by
    funext n; simp [evenPart,reflect]; ring
  have h2 : oddPart f = (1/2 : ℂ) • (f-reflect f) := by
    funext n; simp [oddPart,reflect]; ring
  have hhalf : ‖(1/2 : ℂ)‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_norm_eq_enorm, norm_div]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hsum : seqNorm h p (f+reflect f) ≤ seqNorm h p f + seqNorm h p f := by
    have hb : seqNorm h p (f+reflect f) ≤ seqNorm h p f + seqNorm h p (reflect f) :=
      eLpNorm_add_le (seq_measurable h f) (seq_measurable h (reflect f)) hp
    rwa [reflect_norm] at hb
  have hsub : seqNorm h p (f-reflect f) ≤ seqNorm h p f + seqNorm h p f := by
    have hb : seqNorm h p (f-reflect f) ≤ seqNorm h p f + seqNorm h p (reflect f) :=
      eLpNorm_sub_le (seq_measurable h f) (seq_measurable h (reflect f)) hp
    rwa [reflect_norm] at hb
  have he : (2 : ℝ≥0∞)⁻¹ * (seqNorm h p f + seqNorm h p f) = seqNorm h p f := by
    rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  constructor
  · rw [h1, seqNorm, eLpNorm_const_smul, hhalf]
    exact (mul_le_mul_left' hsum _).trans_eq he
  · rw [h2, seqNorm, eLpNorm_const_smul, hhalf]
    exact (mul_le_mul_left' hsub _).trans_eq he

/-- Corollary 3.2, including ∞ endpoints. -/
theorem young (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r) :
    convolutionBound h p q r 2 := by
  intro f g hf hg
  have hu := ordinary_young h hh p q r he (evenPart f) g (evenPart_mem h p f hf) hg
  have hv := ordinary_young h hh p q r he (oddPart f) g (oddPart_mem h p f hf) hg
  have hnorm := parity_norm_le h p he.1 f
  refine ⟨star_absolute h hh p q r he f g hf hg, ?_, ?_⟩
  · rw [parity_formula h hh p q r he f g hf hg]
    exact hu.2.1.add ((reflect_mem h r _ hv.2.1).const_smul _)
  · rw [parity_formula h hh p q r he f g hf hg]
    calc
      _ ≤ seqNorm h r (conv h (evenPart f) g) + seqNorm h r
          (Complex.I • reflect (conv h (oddPart f) g)) :=
        eLpNorm_add_le (seq_measurable h _) (seq_measurable h _) he.2.2.1
      _ = seqNorm h r (conv h (evenPart f) g) + seqNorm h r (conv h (oddPart f) g) := by
        have hI : seqNorm h r (Complex.I • reflect (conv h (oddPart f) g)) = seqNorm h r
            (conv h (oddPart f) g) := by
          rw [seqNorm, eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Complex.norm_I,
              ENNReal.ofReal_one, one_mul]
          exact reflect_norm h r _
        rw [hI]
      _ ≤ seqNorm h p (evenPart f) * seqNorm h q g + seqNorm h p (oddPart f) * seqNorm h q g :=
        add_le_add hu.2.2 hv.2.2
      _ ≤ seqNorm h p f * seqNorm h q g + seqNorm h p f * seqNorm h q g :=
        add_le_add (mul_le_mul_right' hnorm.1 _) (mul_le_mul_right' hnorm.2 _)
      _ = _ := by ring

/-- Sum over the product lattice after a shift or reflection in each row. -/
theorem hf_power_sum (q : ℝ) (hq : 1 ≤ q) (g : Seq) (n : ℤ) :
    (∑' m : ℤ, ‖hfSummand g n m‖ₑ ^ q) ≤ (4 : ℝ≥0∞) ^ q * ∑' m : ℤ, ‖g m‖ₑ ^ q := by
  have hq0 : 0 ≤ q := by linarith
  -- convexity of `t ^ q`
  have hconv (m : ℤ) : ‖hfSummand g n m‖ₑ ^ q ≤ (4 : ℝ≥0∞) ^ (q - 1) *
      (‖g (n-m)‖ₑ ^ q + ‖g (n+m)‖ₑ ^ q + ‖g (-n-m)‖ₑ ^ q + ‖g (-n+m)‖ₑ ^ q) := by
    refine (ENNReal.rpow_le_rpow (hfSummand_enorm g n m) hq0).trans ?_
    have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 4))
      ![‖g (n-m)‖ₑ, ‖g (n+m)‖ₑ, ‖g (-n-m)‖ₑ, ‖g (-n+m)‖ₑ] hq
    simpa [Fin.sum_univ_four] using this
  -- changes of variables
  let G : ℤ → ℝ≥0∞ := fun k => ‖g k‖ₑ ^ q
  have e₁ : (∑' m : ℤ, G (n-m)) = ∑' k, G k := (Equiv.subLeft n).tsum_eq G
  have e₂ : (∑' m : ℤ, G (n+m)) = ∑' k, G k := (Equiv.addLeft n).tsum_eq G
  have e₃ : (∑' m : ℤ, G (-n-m)) = ∑' k, G k := (Equiv.subLeft (-n)).tsum_eq G
  have e₄ : (∑' m : ℤ, G (-n+m)) = ∑' k, G k := (Equiv.addLeft (-n)).tsum_eq G
  calc
    _ ≤ ∑' m : ℤ, (4 : ℝ≥0∞) ^ (q - 1) * (G (n-m) + G (n+m) + G (-n-m) + G (-n+m)) :=
      ENNReal.tsum_le_tsum hconv
    _ = (4 : ℝ≥0∞) ^ (q - 1) * (4 * ∑' k, G k) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add,
        e₁, e₂, e₃, e₄]
      ring
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      nth_rewrite 2 [← ENNReal.rpow_one 4]
      rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), sub_add_cancel]

/-- The same sum over the columns of the product lattice. -/
theorem hf_power_sum' (q : ℝ) (hq : 1 ≤ q) (g : Seq) (m : ℤ) :
    (∑' n : ℤ, ‖hfSummand g n m‖ₑ ^ q) ≤ (4 : ℝ≥0∞) ^ q * ∑' n : ℤ, ‖g n‖ₑ ^ q := by
  have hq0 : 0 ≤ q := by linarith
  have hconv (n : ℤ) : ‖hfSummand g n m‖ₑ ^ q ≤ (4 : ℝ≥0∞) ^ (q - 1) *
      (‖g (n-m)‖ₑ ^ q + ‖g (n+m)‖ₑ ^ q + ‖g (-n-m)‖ₑ ^ q + ‖g (-n+m)‖ₑ ^ q) := by
    refine (ENNReal.rpow_le_rpow (hfSummand_enorm g n m) hq0).trans ?_
    have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 4))
      ![‖g (n-m)‖ₑ, ‖g (n+m)‖ₑ, ‖g (-n-m)‖ₑ, ‖g (-n+m)‖ₑ] hq
    simpa [Fin.sum_univ_four] using this
  let G : ℤ → ℝ≥0∞ := fun k => ‖g k‖ₑ ^ q
  have e₁ : (∑' n : ℤ, G (n-m)) = ∑' k, G k := (Equiv.subRight m).tsum_eq G
  have e₂ : (∑' n : ℤ, G (n+m)) = ∑' k, G k := (Equiv.addRight m).tsum_eq G
  have e₃ : (∑' n : ℤ, G (-n-m)) = ∑' k, G k :=
    ((Equiv.neg ℤ).trans (Equiv.subRight m)).tsum_eq G
  have e₄ : (∑' n : ℤ, G (-n+m)) = ∑' k, G k :=
    ((Equiv.neg ℤ).trans (Equiv.addRight m)).tsum_eq G
  calc
    _ ≤ ∑' n : ℤ, (4 : ℝ≥0∞) ^ (q - 1) * (G (n-m) + G (n+m) + G (-n-m) + G (-n+m)) :=
      ENNReal.tsum_le_tsum hconv
    _ = (4 : ℝ≥0∞) ^ (q - 1) * (4 * ∑' k, G k) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add,
        e₁, e₂, e₃, e₄]
      ring
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      nth_rewrite 2 [← ENNReal.rpow_one 4]
      rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), sub_add_cancel]

/-- Hölder's inequality for three functions on the product lattice, with exponents `p₁, q₁, r₁`
satisfying `1/p₁ + 1/q₁ + 1/r₁ = 1`. -/
theorem holder_three (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : a + b + c = 1)
    (F G H : ℤ × ℤ → ℝ≥0∞) :
    (∑' z, F z * G z * H z) ≤ (∑' z, F z ^ a⁻¹) ^ a * (∑' z, G z ^ b⁻¹) ^ b *
      (∑' z, H z ^ c⁻¹) ^ c := by
  have := ENNReal.lintegral_prod_norm_pow_le (μ := (Measure.count : Measure (ℤ × ℤ)))
    (Finset.univ : Finset (Fin 3)) (f := ![fun z => F z ^ a⁻¹, fun z => G z ^ b⁻¹,
      fun z => H z ^ c⁻¹]) (fun i _ => (measurable_of_countable _).aemeasurable)
    (p := ![a, b, c]) (by simpa [Fin.sum_univ_three] using he)
    (by intro i _; fin_cases i <;> simp [ha.le, hb.le, hc.le])
  simpa [lintegral_count, Fin.prod_univ_three, ← ENNReal.rpow_mul, ha.ne', hb.ne', hc.ne']
    using this

/-- **Theorem 3.1.** The proof follows the paper: the summand is written as the product `F G H` of
three functions on `T_h × T_h`, their norms are computed as in (3.3)-(3.5), and Hölder's inequality
for three functions is applied. -/
theorem young_trilinear (hh : 0 < h) (p q r : Exponent)
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hp' : p < ⊤) (hq' : q < ⊤) (hr' : r < ⊤)
    (he : recip p + recip q + recip r = 2)
    (f g k : Seq) (hf : InSeq h p f) (hg : InSeq h q g) (hk : InSeq h r k) :
    Summable (fun n : ℤ => ‖star h f g n * k n‖) ∧
    ENNReal.ofReal ‖pairing h (star h f g) k‖ ≤
      2 * seqNorm h p f * seqNorm h q g * seqNorm h r k := by
  have hh0 : ENNReal.ofReal h ≠ 0 := by simp [hh]
  have hht : ENNReal.ofReal h ≠ ⊤ := ENNReal.ofReal_ne_top
  have hreal (s : Exponent) (h1 : 1 < s) (h2 : s < ⊤) : 1 < s.toReal ∧ 0 < recip s ∧ recip s < 1 := by
    have h3 : 1 < s.toReal := by simpa using (ENNReal.toReal_lt_toReal (by norm_num) h2.ne).mpr h1
    exact ⟨h3, inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h3⟩
  obtain ⟨hP, hp0, hp1⟩ := hreal p hp hp'
  obtain ⟨hQ, hq0, hq1⟩ := hreal q hq hq'
  obtain ⟨hR, hr0, hr1⟩ := hreal r hr hr'
  set P := p.toReal with hPd
  set Q := q.toReal with hQd
  set R := r.toReal with hRd
  -- `a = 1/p₁`, `b = 1/q₁`, `c = 1/r₁`
  set a : ℝ := 1 - recip p with had
  set b : ℝ := 1 - recip q with hbd
  set c : ℝ := 1 - recip r with hcd
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have habc : a + b + c = 1 := by linarith
  have hPr : P * recip p = 1 := mul_inv_cancel₀ (by linarith)
  have hQr : Q * recip q = 1 := mul_inv_cancel₀ (by linarith)
  have hRr : R * recip r = 1 := mul_inv_cancel₀ (by linarith)
  let F : ℤ × ℤ → ℝ≥0∞ := fun z => ‖hfSummand g z.1 z.2‖ₑ ^ (Q * a) * ‖k z.1‖ₑ ^ (R * a)
  let G : ℤ × ℤ → ℝ≥0∞ := fun z => ‖f z.2‖ₑ ^ (P * b) * ‖k z.1‖ₑ ^ (R * b)
  let H : ℤ × ℤ → ℝ≥0∞ := fun z => ‖f z.2‖ₑ ^ (P * c) * ‖hfSummand g z.1 z.2‖ₑ ^ (Q * c)
  -- formula (3.2)
  have hFGH (z : ℤ × ℤ) : F z * G z * H z =
      ‖f z.2‖ₑ * ‖hfSummand g z.1 z.2‖ₑ * ‖k z.1‖ₑ := by
    have hP0 : 0 < P := by linarith
    have hQ0 : 0 < Q := by linarith
    have hR0 : 0 < R := by linarith
    have n (x : ℝ≥0∞) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
        x ^ s * x ^ t = x := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hs.le ht.le, hst, ENNReal.rpow_one]
    have n1 := n (‖f z.2‖ₑ) (P*b) (P*c) (by positivity) (by positivity) (by
      rw [← mul_add, show b + c = recip p by linarith, hPr])
    have n2 := n (‖hfSummand g z.1 z.2‖ₑ) (Q*a) (Q*c) (by positivity) (by positivity) (by
      rw [← mul_add, show a + c = recip q by linarith, hQr])
    have n3 := n (‖k z.1‖ₑ) (R*a) (R*b) (by positivity) (by positivity) (by
      rw [← mul_add, show a + b = recip r by linarith, hRr])
    calc
      _ = (‖f z.2‖ₑ ^ (P*b) * ‖f z.2‖ₑ ^ (P*c)) * (‖hfSummand g z.1 z.2‖ₑ ^ (Q*a) *
          ‖hfSummand g z.1 z.2‖ₑ ^ (Q*c)) * (‖k z.1‖ₑ ^ (R*a) * ‖k z.1‖ₑ ^ (R*b)) := by
        simp only [F, G, H]; ring
      _ = _ := by rw [n1, n2, n3]
  let Sf := ∑' m : ℤ, ‖f m‖ₑ ^ P
  let Sg := ∑' m : ℤ, ‖g m‖ₑ ^ Q
  let Sk := ∑' m : ℤ, ‖k m‖ₑ ^ R
  have hpow (x y : ℝ≥0∞) (s t d : ℝ) (hd : 0 < d) :
      (x ^ (s * d) * y ^ (t * d)) ^ d⁻¹ = x ^ s * y ^ t := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hd).le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_assoc, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one, mul_one]
  -- estimate (3.3)
  have hF : (∑' z, F z ^ a⁻¹) ≤ (4 : ℝ≥0∞) ^ Q * Sg * Sk := by
    simp only [F]
    simp_rw [hpow _ _ _ _ a ha]
    rw [ENNReal.tsum_prod (f := fun n m => ‖hfSummand g n m‖ₑ ^ Q * ‖k n‖ₑ ^ R)]
    simp_rw [ENNReal.tsum_mul_right]
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => mul_le_mul_right' (hf_power_sum Q hQ.le g n) _
  -- formula (3.5)
  have hG : (∑' z, G z ^ b⁻¹) = Sf * Sk := by
    simp only [G]
    simp_rw [hpow _ _ _ _ b hb]
    rw [ENNReal.tsum_prod (f := fun n m => ‖f m‖ₑ ^ P * ‖k n‖ₑ ^ R)]
    simp_rw [ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_mul_left]
  -- estimate (3.4)
  have hH : (∑' z, H z ^ c⁻¹) ≤ Sf * ((4 : ℝ≥0∞) ^ Q * Sg) := by
    simp only [H]
    simp_rw [hpow _ _ _ _ c hc]
    rw [ENNReal.tsum_prod (f := fun n m => ‖f m‖ₑ ^ P * ‖hfSummand g n m‖ₑ ^ Q), ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun m => mul_le_mul_left' (hf_power_sum' Q hQ.le g m) _
  -- the norms in terms of the sums
  have hnorm (s : Exponent) (h1 : 1 < s) (h2 : s < ⊤) (x : Seq) :
      seqNorm h s x = ENNReal.ofReal h ^ recip s * (∑' m : ℤ, ‖x m‖ₑ ^ s.toReal) ^ recip s := by
    have h0 : s ≠ 0 := (zero_lt_one.trans h1).ne'
    have hs := ENNReal.toReal_pos h0 h2.ne
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (recip_nonneg s), ← weighted_rpow_sum h s h0 h2.ne,
      ← ENNReal.rpow_mul, recip, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
  -- estimate (3.6)
  let N := seqNorm h p f * seqNorm h q g * seqNorm h r k
  have hN : ENNReal.ofReal h ^ (2 : ℝ) * (Sf ^ recip p * Sg ^ recip q * Sk ^ recip r) = N := by
    simp only [N]
    rw [hnorm p hp hp' f, hnorm q hq hq' g, hnorm r hr hr' k, ← he,
      ENNReal.rpow_add _ _ hh0 hht, ENNReal.rpow_add _ _ hh0 hht]
    ring
  have hsum : (∑' z, F z * G z * H z) ≤ 4 * (Sf ^ recip p * Sg ^ recip q * Sk ^ recip r) := by
    refine (holder_three a b c ha hb hc habc F G H).trans ?_
    rw [hG]
    refine (mul_le_mul' (mul_le_mul_right' (ENNReal.rpow_le_rpow hF ha.le) _)
      (ENNReal.rpow_le_rpow hH hc.le)).trans_eq ?_
    have m (x : ℝ≥0∞) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) : x ^ s * x ^ t = x ^ (s + t) :=
      (ENNReal.rpow_add_of_nonneg _ _ hs.le ht.le).symm
    simp only [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
      ENNReal.mul_rpow_of_nonneg _ _ hc.le]
    calc
      _ = (((4 : ℝ≥0∞) ^ Q) ^ a * ((4 : ℝ≥0∞) ^ Q) ^ c) * ((Sf ^ b * Sf ^ c) * (Sg ^ a * Sg ^ c) *
          (Sk ^ a * Sk ^ b)) := by ring
      _ = _ := by
        rw [m _ a c ha hc, m _ b c hb hc, m _ a c ha hc, m _ a b ha hb,
          show a + c = recip q by linarith, show b + c = recip p by linarith,
          show a + b = recip r by linarith, ← ENNReal.rpow_mul, hQr, ENNReal.rpow_one]
  have hNt : N < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hf.2 hg.2) hk.2
  have hfin : (∑' z, F z * G z * H z) < ⊤ := by
    refine hsum.trans_lt (ENNReal.mul_lt_top (by norm_num) ?_)
    rw [lt_top_iff_ne_top]
    intro hc
    rw [hc, ENNReal.mul_top (by simp [ENNReal.rpow_eq_zero_iff, hh])] at hN
    exact hNt.ne hN.symm
  -- the double sum controls the pairing
  have hdouble : (∑' z, F z * G z * H z) =
      ∑' n : ℤ, (∑' m : ℤ, ‖f m * hfSummand g n m‖ₑ) * ‖k n‖ₑ := by
    simp_rw [hFGH]
    rw [ENNReal.tsum_prod (f := fun n m => ‖f m‖ₑ * ‖hfSummand g n m‖ₑ * ‖k n‖ₑ)]
    simp_rw [ENNReal.tsum_mul_right, enorm_mul]
  have hc2 : ‖(h : ℂ) / 2‖ₑ = ENNReal.ofReal h / 2 := by
    rw [← ofReal_norm_eq_enorm, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hstar (n : ℤ) : ‖star h f g n‖ₑ ≤
      ENNReal.ofReal h / 2 * ∑' m : ℤ, ‖f m * hfSummand g n m‖ₑ := by
    rw [star, enorm_mul, hc2]
    apply mul_le_mul_left'
    by_cases ht : mass (fun m => f m * hfSummand g n m) < ⊤
    · exact enorm_tsum_le_mass _ ht
    · rw [not_lt, top_le_iff] at ht
      exact le_top.trans_eq ht.symm
  have hmass : mass (fun n => star h f g n * k n) ≤
      ENNReal.ofReal h / 2 * ∑' z, F z * G z * H z := by
    rw [hdouble, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    dsimp only
    rw [enorm_mul, ← mul_assoc]
    exact mul_le_mul_right' (hstar n) _
  have hmt : mass (fun n => star h f g n * k n) < ⊤ :=
    hmass.trans_lt (ENNReal.mul_lt_top (ENNReal.div_lt_top hht (by norm_num)) hfin)
  refine ⟨summable_norm_of_mass hmt, ?_⟩
  rw [pairing, ofReal_norm_eq_enorm, enorm_mul, ← ofReal_norm_eq_enorm, Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  calc
    _ ≤ ENNReal.ofReal h * (ENNReal.ofReal h / 2 *
        (4 * (Sf ^ recip p * Sg ^ recip q * Sk ^ recip r))) :=
      mul_le_mul_left' ((enorm_tsum_le_mass _ hmt).trans
        (hmass.trans (mul_le_mul_left' hsum _))) _
    _ = 2 * N := by
      rw [← hN, show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.rpow_add _ _ hh0 hht, ENNReal.rpow_one,
        show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv]
      have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      calc
        _ = ((2 : ℝ≥0∞)⁻¹ * 2) * (2 * (ENNReal.ofReal h * ENNReal.ofReal h *
            (Sf ^ recip p * Sg ^ recip q * Sk ^ recip r))) := by ring
        _ = _ := by rw [h2, one_mul]
    _ = _ := by simp only [N]; ring

theorem young_sup (hh : 0 < h) (p q : Exponent) (he : conjugate p q) :
    convolutionBound h p q ⊤ 2 := by
  apply young h hh
  rcases he with ⟨hp, hq, he⟩
  refine ⟨hp, hq, le_top, ?_⟩
  rw [he]
  simp [recip]

/-- Lemma 3.3, operator norm interpreted as the least bound on the full space. -/
def operatorBound (p : Exponent) (T : Seq → Seq) (C : ℝ≥0∞) : Prop :=
  ∀ f, InSeq h p f → InSeq h p (T f) ∧ seqNorm h p (T f) ≤ C * seqNorm h p f

def exactOperatorNorm (p : Exponent) (T : Seq → Seq) (C : ℝ≥0∞) : Prop :=
  operatorBound h p T C ∧ ∀ D, operatorBound h p T D → C ≤ D

/-- The action on each reflected pair is unitary in the Euclidean norm. -/
theorem J_pair_energy (f : Seq) (n : ℤ) :
    ‖J f n‖ₑ ^ (2 : ℝ) + ‖J f (-n)‖ₑ ^ (2 : ℝ) =
      ‖f n‖ₑ ^ (2 : ℝ) + ‖f (-n)‖ₑ ^ (2 : ℝ) := by
  have h : ‖J f n‖ ^ 2 + ‖J f (-n)‖ ^ 2 = ‖f n‖ ^ 2 + ‖f (-n)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, J, evenPart, oddPart, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, neg_neg, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.div_re,
      Complex.div_im, Complex.normSq_ofNat]
    norm_num
    ring
  simp only [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num [Real.rpow_natCast, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact congrArg ENNReal.ofReal h

theorem A_eq_rpow (p : Exponent) : A p = (2 : ℝ≥0∞) ^ |recip p - 1/2| := by
  unfold A twoPower
  change ENNReal.ofReal ((2 : ℝ) ^ |recip p-1/2|) = _
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : 0 < (2 : ℝ))]
  norm_num

theorem twoPower_eq (x : ℝ) : twoPower x = (2 : ℝ≥0∞) ^ x := by
  unfold twoPower
  change ENNReal.ofReal ((2 : ℝ) ^ x) = _
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : 0 < (2 : ℝ))]
  norm_num

theorem Jinv_eq_reflect_J (f : Seq) : Jinv f = reflect (J f) := by
  funext n
  simp only [Jinv,reflect,J,evenPart,oddPart,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      neg_neg]
  ring

/-- `J` is an isometry of `ℓ²`, because the even and odd parts are orthogonal. -/
theorem J_isometry_two (_hh : 0 < h) (f : Seq) : seqNorm h 2 (J f) = seqNorm h 2 f := by
  have hsum : (∑' n : ℤ, ‖J f n‖ₑ ^ (2 : ℝ)) = ∑' n : ℤ, ‖f n‖ₑ ^ (2 : ℝ) := by
    have hr (z : Seq) : (∑' n : ℤ, ‖z (-n)‖ₑ ^ (2 : ℝ)) = ∑' n : ℤ, ‖z n‖ₑ ^ (2 : ℝ) :=
      (Equiv.neg ℤ).tsum_eq (fun n => ‖z n‖ₑ ^ (2 : ℝ))
    have h1 := tsum_congr (J_pair_energy f)
    rw [ENNReal.tsum_add, ENNReal.tsum_add, hr, hr, ← two_mul, ← two_mul] at h1
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h1
  apply ENNReal.rpow_left_injective (two_ne_zero : (2 : ℝ) ≠ 0)
  dsimp only
  have h2 (z : Seq) := weighted_rpow_sum h 2 (by norm_num) (by norm_num) z
  simp only [ENNReal.toReal_ofNat] at h2
  rw [h2, h2, hsum]

/-- The constant `√2`. -/
def rootTwo : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1/2 : ℝ)

theorem rootTwo_ne_top : rootTwo ≠ ⊤ := by simp [rootTwo, ENNReal.rpow_eq_top_iff]

theorem ofReal_sqrt_two : ENNReal.ofReal (Real.sqrt 2) = rootTwo := by
  rw [rootTwo, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The triangle inequality for `J = (1+i)/2 I + (1-i)/2 R` gives the constant `√2`. -/
theorem J_triangle (p : Exponent) (hp : 1 ≤ p) (f : Seq) :
    seqNorm h p (J f) ≤ rootTwo * seqNorm h p f := by
  have e : J f = ((1 + Complex.I) / 2) • f + ((1 - Complex.I) / 2) • reflect f := by
    funext n
    simp only [J, evenPart, oddPart, reflect, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc (z : ℂ) (hz : Complex.normSq z = 2) : ‖z / 2‖ₑ = rootTwo / 2 := by
    rw [← ofReal_norm_eq_enorm, norm_div, Complex.norm_def, hz, ← ofReal_sqrt_two]
    norm_num [ENNReal.ofReal_div_of_pos]
  have h1 : ‖(1 + Complex.I) / 2‖ₑ = rootTwo / 2 :=
    hc _ (by norm_num [Complex.normSq_apply])
  have h2 : ‖(1 - Complex.I) / 2‖ₑ = rootTwo / 2 :=
    hc _ (by norm_num [Complex.normSq_apply])
  rw [e]
  calc
    _ ≤ seqNorm h p (((1 + Complex.I) / 2) • f) + seqNorm h p (((1 - Complex.I) / 2) • reflect f) :=
      eLpNorm_add_le (seq_measurable h _) (seq_measurable h _) hp
    _ = rootTwo / 2 * seqNorm h p f + rootTwo / 2 * seqNorm h p f := by
      simp only [seqNorm, eLpNorm_const_smul, h1, h2]
      rw [show eLpNorm (reflect f) p (latticeMeasure h) = eLpNorm f p (latticeMeasure h) from
        reflect_norm h p f]
    _ = _ := by rw [← add_mul, ENNReal.add_halves]

theorem J_linear : SimpleLinear (latticeMeasure h) J := by
  refine ⟨fun a b _ _ => ?_, fun c a _ => ?_⟩ <;>
  · funext n
    simp only [J, evenPart, oddPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The upper bound of Lemma 3.3 on finitely supported sequences: Riesz-Thorin interpolation
between `1, 2` and between `2, ∞`. -/
theorem J_bound_finite (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (hpt : p ≠ ⊤) (f : Seq)
    (hf : finSupp f) : seqNorm h p (J f) ≤ A p * seqNorm h p f := by
  have hf' := (simpleFin_iff h hh f).mpr hf
  have r1 : recip 1 = 1 := by norm_num [recip]
  have r2 : recip 2 = 1/2 := by norm_num [recip]
  have r3 : recip ⊤ = 0 := by simp [recip]
  have hm (a : Seq) : AEStronglyMeasurable (J a) (latticeMeasure h) := seq_measurable h _
  have b1 (s : Exponent) (hs : 1 ≤ s) (a : Seq) (_ : SimpleFin (latticeMeasure h) a) :
      eLpNorm (J a) s (latticeMeasure h) ≤ rootTwo * eLpNorm a s (latticeMeasure h) :=
    J_triangle h s hs a
  have b2 (a : Seq) (_ : SimpleFin (latticeMeasure h) a) :
      eLpNorm (J a) 2 (latticeMeasure h) ≤ 1 * eLpNorm a 2 (latticeMeasure h) := by
    rw [one_mul]; exact (J_isometry_two h hh a).le
  have h0 := recip_nonneg p
  have h1 := recip_le_one p hp
  rw [A_eq_rpow]
  rcases le_total (1/2) (recip p) with hle | hle
  · have := riesz_thorin J (J_linear h) 1 2 1 2 p p le_rfl (by norm_num) le_rfl (by norm_num)
      hp hpt hp hpt (2 - 2 * recip p) (by linarith) (by linarith) (by rw [r1, r2]; ring)
      (by rw [r1, r2]; ring) rootTwo 1 rootTwo_ne_top (by norm_num) (fun a _ => hm a)
      (b1 1 le_rfl) b2 f hf'
    refine this.trans_eq ?_
    rw [ENNReal.one_rpow, mul_one, rootTwo, ← ENNReal.rpow_mul, abs_of_nonneg (by linarith)]
    congr 2; ring
  · have := riesz_thorin J (J_linear h) 2 ⊤ 2 ⊤ p p (by norm_num) le_top (by norm_num) le_top
      hp hpt hp hpt (1 - 2 * recip p) (by linarith) (by linarith) (by rw [r2, r3]; ring)
      (by rw [r2, r3]; ring) 1 rootTwo (by norm_num) rootTwo_ne_top (fun a _ => hm a)
      b2 (b1 ⊤ le_top) f hf'
    refine this.trans_eq ?_
    rw [ENNReal.one_rpow, one_mul, rootTwo, ← ENNReal.rpow_mul, abs_of_nonpos (by linarith)]
    congr 2; ring

/-- The upper bounds of Lemma 3.3. The passage from finitely supported sequences to `ℓp`, `p < ∞`,
is by truncation; the case `p = ∞` is the triangle inequality. -/
theorem J_operator_bound (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) :
    operatorBound h p J (A p) ∧ operatorBound h p Jinv (A p) := by
  have key (f : Seq) (hf : InSeq h p f) : seqNorm h p (J f) ≤ A p * seqNorm h p f := by
    by_cases hpt : p = ⊤
    · subst hpt
      have hA : A ⊤ = rootTwo := by
        rw [A_eq_rpow, rootTwo]; norm_num [recip, abs_of_nonneg]
      rw [hA]; exact J_triangle h ⊤ hp f
    · have hlim := (trunc_norm_tendsto h hh p hp hpt (J f) (J_mem h p f hf)).const_add
        (A p * seqNorm h p f)
      rw [add_zero] at hlim
      refine ge_of_tendsto' hlim fun M => ?_
      calc
        seqNorm h p (J f) = seqNorm h p (trunc M (J f) - (trunc M (J f) - J f)) := by
          congr 1; abel
        _ ≤ seqNorm h p (trunc M (J f)) + seqNorm h p (trunc M (J f) - J f) :=
          eLpNorm_sub_le (seq_measurable h _) (seq_measurable h _) hp
        _ ≤ _ := by
          gcongr
          rw [trunc_J]
          refine (J_bound_finite h hh p hp hpt _ (trunc_finSupp M f)).trans ?_
          apply mul_le_mul_left'
          exact eLpNorm_mono fun n => by
            by_cases hn : n.natAbs ≤ M <;> simp [trunc, hn]
  refine ⟨fun f hf => ⟨J_mem h p f hf, key f hf⟩, fun f hf => ⟨Jinv_mem h p f hf, ?_⟩⟩
  rw [Jinv_eq_reflect_J, reflect_norm]
  exact key f hf

theorem delta_norm (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (j : ℤ) :
    seqNorm h p (delta j) = ENNReal.ofReal h ^ recip p := by
  by_cases ht : p = ⊤
  · subst p
    rw [seq_norm_infty h hh]
    simp only [recip, ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero]
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hn : n = j <;> simp [delta,hn]
    · exact (show 1 = ENNReal.ofReal ‖delta j j‖ by simp [delta]).le.trans
          (le_iSup (fun n : ℤ => ENNReal.ofReal ‖delta j n‖) j)
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hP := ENNReal.toReal_pos hp0 ht
  apply ENNReal.rpow_left_injective hP.ne'
  dsimp only
  rw [weighted_rpow_sum h p hp0 ht, ← ENNReal.rpow_mul, recip, inv_mul_cancel₀ hP.ne',
      ENNReal.rpow_one]
  rw [tsum_eq_single j]
  · simp [delta]
  · intro n hn
    simp [delta,hn,ENNReal.zero_rpow_of_pos hP]

theorem delta_mem (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (j : ℤ) :
    InSeq h p (delta j) := by
  refine ⟨seq_measurable h _, ?_⟩
  change seqNorm h p (delta j) < ⊤
  rw [delta_norm h hh p hp]
  exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top

theorem J_delta_point (n : ℤ) :
    ‖J (delta 1) n‖ₑ ^ (2 : ℝ) = if n = 1 ∨ n = -1 then 2⁻¹ else 0 := by
  have hplus : ‖((1+Complex.I)/2 : ℂ)‖ₑ ^ (2 : ℝ) = 2⁻¹ := by
    have hr : ‖((1+Complex.I)/2 : ℂ)‖ ^ 2 = (1/2 : ℝ) := by
      rw [Complex.sq_norm]
      norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,
          Complex.normSq_ofNat]
    rw [← ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_two,hr]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hminus : ‖((1-Complex.I)/2 : ℂ)‖ₑ ^ (2 : ℝ) = 2⁻¹ := by
    have hr : ‖((1-Complex.I)/2 : ℂ)‖ ^ 2 = (1/2 : ℝ) := by
      rw [Complex.sq_norm]
      norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.sub_re,Complex.sub_im,
          Complex.normSq_ofNat]
    rw [← ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_two,hr]
    norm_num [ENNReal.ofReal_div_of_pos]
  by_cases h1 : n = 1
  · subst n
    have he : J (delta 1) 1 = (1+Complex.I)/2 := by
      norm_num [J,delta,evenPart,oddPart,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    simpa using hplus
  by_cases h2 : n = -1
  · subst n
    have he : J (delta 1) (-1) = (1-Complex.I)/2 := by
      norm_num [J,delta,evenPart,oddPart,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    simpa using hminus
  have hneg : -n ≠ 1 := by omega
  simp [J,delta,evenPart,oddPart,h1,h2,hneg]

theorem J_delta_norm (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) :
    seqNorm h p (J (delta 1)) = (2 : ℝ≥0∞) ^ (recip p-1/2) * seqNorm h p (delta 1) := by
  by_cases ht : p = ⊤
  · subst p
    rw [delta_norm h hh ⊤ hp, seq_norm_infty h hh]
    simp only [recip, ENNReal.toReal_top, inv_zero, zero_sub, ENNReal.rpow_zero,mul_one]
    have e : ((2 : ℝ≥0∞)^(-(1/2 : ℝ))) ^ (2 : ℝ) = 2⁻¹ := by
      rw [← ENNReal.rpow_mul]
      norm_num [ENNReal.rpow_neg_one]
    apply le_antisymm
    · apply iSup_le
      intro n
      apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).mp
      rw [e,ofReal_norm_eq_enorm,J_delta_point]
      split <;> simp
    · apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).mp
      rw [e]
      have hd := ENNReal.rpow_le_rpow (le_iSup (fun n : ℤ => ENNReal.ofReal ‖J (delta 1) n‖) 1)
        (show 0 ≤ (2 : ℝ) by norm_num)
      simpa only [ofReal_norm_eq_enorm,J_delta_point,if_pos (Or.inl rfl)] using hd
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hP := ENNReal.toReal_pos hp0 ht
  apply ENNReal.rpow_left_injective hP.ne'
  dsimp only
  rw [weighted_rpow_sum h p hp0 ht, ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.rpow_mul,
    weighted_rpow_sum h p hp0 ht]
  have e : (recip p-1/2)*p.toReal = 1-p.toReal/2 := by dsimp [recip]; field_simp; ring
  rw [e]
  have hsum : (∑' n : ℤ, ‖J (delta 1) n‖ₑ ^ p.toReal) = 2*(2 : ℝ≥0∞) ^ (-(p.toReal/2)) := by
    have he (n : ℤ) : ‖J (delta 1) n‖ₑ ^ p.toReal =
        if n=1 ∨ n = -1 then (2 : ℝ≥0∞) ^ (-(p.toReal/2)) else 0 := by
      rw [show p.toReal = 2*(p.toReal/2) by ring, ENNReal.rpow_mul,J_delta_point]
      split
      · rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul]
        congr 1
        ring
      · exact ENNReal.zero_rpow_of_pos (by positivity)
    simp_rw [he]
    rw [tsum_eq_sum (s := ({1,-1} : Finset ℤ)) (fun n hn => by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hn
      simp [hn])]
    norm_num [Finset.sum_insert,Finset.sum_singleton,two_mul]
  have hd : (∑' n : ℤ, ‖delta 1 n‖ₑ ^ p.toReal) = 1 := by
    rw [tsum_eq_single (1 : ℤ)]
    · simp [delta]
    · intro n hn
      simp [delta,hn,ENNReal.zero_rpow_of_pos hP]
  rw [hsum,hd,mul_one,sub_eq_add_neg,ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
      ENNReal.rpow_one]
  ac_rfl

/-- **Lemma 3.3.** The norms of `J` and `J⁻¹` on `ℓp`. -/
theorem J_norm (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) :
    exactOperatorNorm h p J (A p) ∧ exactOperatorNorm h p Jinv (A p) := by
  let B : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (recip p-1/2)
  let d := delta 1
  have hd : InSeq h p d := delta_mem h hh p hp 1
  have hn : seqNorm h p d ≠ 0 := by
    rw [delta_norm h hh p hp]
    simp [ENNReal.rpow_eq_zero_iff,hh]
  have hf : seqNorm h p d ≠ ⊤ := hd.2.ne
  have hB0 : B ≠ 0 := by simp [B,ENNReal.rpow_eq_zero_iff]
  have hBt : B ≠ ⊤ := by simp [B,ENNReal.rpow_eq_top_iff]
  have hJ : seqNorm h p (J d) = B * seqNorm h p d := J_delta_norm h hh p hp
  have hJi : seqNorm h p (Jinv d) = B * seqNorm h p d := by
    rw [Jinv_eq_reflect_J,reflect_norm,hJ]
  have hA : A p = if 0 ≤ recip p-1/2 then B else B⁻¹ := by
    rw [A_eq_rpow]
    split_ifs with he
    · rw [abs_of_nonneg he]
    · rw [abs_of_neg (lt_of_not_ge he), ENNReal.rpow_neg]
  have low (T : Seq → Seq) (D : ℝ≥0∞) (hD : operatorBound h p T D)
      (S : Seq → Seq) (hS : InSeq h p (S d)) (he : T (S d) = d)
      (hTd : seqNorm h p (T d) = B * seqNorm h p d)
      (hSd : seqNorm h p (S d) = B * seqNorm h p d) : A p ≤ D := by
    rw [hA]
    split_ifs with e
    · apply (ENNReal.mul_le_mul_right hn hf).mp
      rw [← hTd]
      exact (hD d hd).2
    · have hh' := (hD (S d) hS).2
      rw [he,hSd,← mul_assoc] at hh'
      have he' : 1 ≤ D*B := (ENNReal.mul_le_mul_right hn hf).mp (by simpa only [one_mul] using hh')
      apply (ENNReal.mul_le_mul_right hB0 hBt).mp
      rw [ENNReal.inv_mul_cancel hB0 hBt]
      exact he'
  exact ⟨⟨(J_operator_bound h hh p hp).1, fun D hD => low J D hD Jinv
    (Jinv_mem h p d hd) (J_Jinv _) hJ hJi⟩,
    ⟨(J_operator_bound h hh p hp).2, fun D hD => low Jinv D hD J
    (J_mem h p d hd) (Jinv_J _) hJi hJ⟩⟩

theorem improved_young (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r) :
    convolutionBound h p q r (A r * A q) := by
  intro f g hf hg
  have hqJ := (J_operator_bound h hh q he.2.1).1 g hg
  have hc := ordinary_young h hh p q r he f (J g) hf hqJ.1
  have hrJ := (J_operator_bound h hh r he.2.2.1).2 (conv h f (J g)) hc.2.1
  refine ⟨star_absolute h hh p q r he f g hf hg, ?_, ?_⟩
  · rw [conjugation_formula h hh p q r he f g hf hg]
    exact hrJ.1
  · rw [conjugation_formula h hh p q r he f g hf hg]
    calc
      _ ≤ A r * seqNorm h r (conv h f (J g)) := hrJ.2
      _ ≤ A r * (seqNorm h p f * seqNorm h q (J g)) := mul_le_mul_left' hc.2.2 _
      _ ≤ A r * (seqNorm h p f * (A q * seqNorm h q g)) :=
        mul_le_mul_left' (mul_le_mul_left' hqJ.2 _) _
      _ = _ := by ac_rfl

/-- Explicit second witness for the p=1 sharp Young estimate. -/
theorem sharp_large_q_witness (hh : 0 < h) :
    star h ((h : ℂ)⁻¹ • delta 1)
      (delta 1 + delta 3 + Complex.I • delta (-1) - Complex.I • delta (-3)) 2 = 2 := by
  unfold star
  rw [tsum_eq_single 1]
  · have hc : (h : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hh
    norm_num [delta, hfSummand, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring_nf
  · intro m hm
    simp [delta, hm]

/-- A sequence with constant pointwise modulus on a finite nonempty set. -/
theorem finite_constant_modulus_norm (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q)
    (S : Finset ℤ) (hS : S.Nonempty) (c : ℝ≥0∞) (f : Seq)
    (hf : ∀ n, ‖f n‖ₑ = if n ∈ S then c else 0) :
    seqNorm h q f = c * (ENNReal.ofReal h * (S.card : ℝ≥0∞)) ^ recip q := by
  by_cases ht : q = ⊤
  · subst q
    rw [seq_norm_infty h hh]
    simp only [recip,ENNReal.toReal_top,inv_zero,ENNReal.rpow_zero,mul_one,
      ofReal_norm_eq_enorm,hf]
    apply le_antisymm
    · apply iSup_le
      intro n; split <;> simp
    · obtain ⟨n,hn⟩ := hS
      simpa [hn] using
        (le_iSup (fun n : ℤ => if n ∈ S then c else 0) n)
  have hq0 := (zero_lt_one.trans_le hq).ne'
  have hP := ENNReal.toReal_pos hq0 ht
  apply ENNReal.rpow_left_injective hP.ne'
  dsimp only
  rw [weighted_rpow_sum h q hq0 ht, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
    ← ENNReal.rpow_mul,recip,inv_mul_cancel₀ hP.ne',ENNReal.rpow_one]
  rw [tsum_eq_sum (s := S) (fun n hn => by rw [hf,if_neg hn,ENNReal.zero_rpow_of_pos hP])]
  rw [Finset.sum_congr rfl (fun n hn => by rw [hf,if_pos hn])]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ac_rfl

theorem normalized_delta_l1 (hh : 0 < h) (j : ℤ) :
    seqNorm h 1 ((h : ℂ)⁻¹ • delta j) = 1 := by
  rw [seqNorm_one_mass,mass_smul,mass_delta,mul_one]
  rw [← ofReal_norm_eq_enorm,norm_inv,Complex.norm_real,Real.norm_of_nonneg hh.le,
    ENNReal.ofReal_inv_of_pos hh,ENNReal.mul_inv_cancel (by simp [hh]) ENNReal.ofReal_ne_top]

/-- Theorem 3.4, sharp for every q (not just q=1,2,∞). -/
theorem sharp_young (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q) :
    bestConstant h 1 q q (twoPower |2 * recip q - 1|) := by
  let a := (h : ℂ)⁻¹ • delta 1
  have ha : InSeq h 1 a := (delta_in_l1 h hh 1).const_smul _
  have han : seqNorm h 1 a = 1 := normalized_delta_l1 h hh 1
  have he : youngExponents 1 q q := by simp [youngExponents,recip,hq]
  have hC : A q * A q = twoPower |2 * recip q - 1| := by
    rw [A_eq_rpow, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    rw [twoPower_eq]
    congr 1
    rw [← two_mul, show 2 * recip q - 1 = 2 * (recip q - 1/2) by ring, abs_mul]
    norm_num
  refine ⟨hC ▸ improved_young h hh 1 q q he, ?_⟩
  intro D hD
  let P := ENNReal.ofReal h ^ recip q
  have hP0 : P ≠ 0 := by simp [P,ENNReal.rpow_eq_zero_iff,hh]
  have hPt : P ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      ENNReal.ofReal_ne_top).ne
  by_cases hR : 0 ≤ 2 * recip q - 1
  · have hg := delta_mem h hh q hq 2
    have hb := (hD a (delta 2) ha hg).2.2
    rw [han,mul_one,delta_norm h hh q hq,delta_witness h hh] at hb
    let S : Finset ℤ := {3,1,-3,-1}
    have hS : S.Nonempty := ⟨3,by simp [S]⟩
    have hhalf : ENNReal.ofReal (1/2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    have hmod (n : ℤ) : ‖((1/2 : ℂ) •
        (delta 3 + delta 1 + Complex.I • delta (-3) - Complex.I • delta (-1))) n‖ₑ =
        if n ∈ S then (2 : ℝ≥0∞)⁻¹ else 0 := by
      by_cases h3 : n = 3
      · subst n; norm_num [S,delta,enorm_mul,← ofReal_norm_eq_enorm]; exact hhalf
      by_cases h1 : n = 1
      · subst n; norm_num [S,delta,enorm_mul,← ofReal_norm_eq_enorm]; exact hhalf
      by_cases h3' : n = -3
      · subst n; norm_num [S,delta,enorm_mul,← ofReal_norm_eq_enorm,Complex.norm_I]; exact hhalf
      by_cases h1' : n = -1
      · subst n; norm_num [S,delta,enorm_mul,← ofReal_norm_eq_enorm,Complex.norm_I]; exact hhalf
      · simp [S,delta,h3,h1,h3',h1']
    rw [finite_constant_modulus_norm h hh q hq S hS _ _ hmod] at hb
    have hc : (S.card : ℝ≥0∞) = 4 := by norm_num [S]
    rw [hc,ENNReal.mul_rpow_of_nonneg _ _
        (show 0 ≤ recip q from inv_nonneg.mpr ENNReal.toReal_nonneg)] at hb
    have heq : (2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)^recip q =
        twoPower |2*recip q-1| := by
      rw [abs_of_nonneg hR, twoPower_eq]
      rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞)^(2 : ℝ) by norm_num,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_neg_one,
            ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
      congr 1
      ring
    apply (ENNReal.mul_le_mul_right hP0 hPt).mp
    change _ * P ≤ D * P
    rw [← heq]
    simpa [P,mul_assoc,mul_left_comm,mul_comm] using hb
  · let g := delta 1 + delta 3 + Complex.I • delta (-1) - Complex.I • delta (-3)
    have hg : InSeq h q g := (((delta_mem h hh q hq 1).add
      (delta_mem h hh q hq 3)).add ((delta_mem h hh q hq (-1)).const_smul _)).sub
      ((delta_mem h hh q hq (-3)).const_smul _)
    let S : Finset ℤ := {1,3,-1,-3}
    have hS : S.Nonempty := ⟨1,by simp [S]⟩
    have hmod (n : ℤ) : ‖g n‖ₑ = if n ∈ S then 1 else 0 := by
      by_cases h1 : n = 1
      · subst n; norm_num [g,S,delta]
      by_cases h3 : n = 3
      · subst n; norm_num [g,S,delta]
      by_cases h1' : n = -1
      · subst n; norm_num [g,S,delta,← ofReal_norm_eq_enorm,Complex.norm_I]
      by_cases h3' : n = -3
      · subst n; norm_num [g,S,delta,← ofReal_norm_eq_enorm,Complex.norm_I]
      · simp [g,S,delta,h1,h3,h1',h3']
    have hgn := finite_constant_modulus_norm h hh q hq S hS 1 g hmod
    have hc : (S.card : ℝ≥0∞) = 4 := by norm_num [S]
    rw [hc,one_mul,ENNReal.mul_rpow_of_nonneg _ _
      (show 0 ≤ recip q from inv_nonneg.mpr ENNReal.toReal_nonneg)] at hgn
    have hl : seqNorm h q ((2 : ℂ) • delta 2) ≤ seqNorm h q (star h a g) := by
      apply eLpNorm_mono
      intro n
      by_cases hn : n = 2
      · subst n
        change ‖(2 : ℂ) • delta 2 2‖ ≤ ‖star h a g 2‖
        rw [sharp_large_q_witness h hh]
        simp [delta]
      · simp [delta,hn]
    rw [seqNorm,eLpNorm_const_smul,← ofReal_norm_eq_enorm] at hl
    change (ENNReal.ofReal ‖(2 : ℂ)‖) * seqNorm h q (delta 2) ≤ _ at hl
    norm_num at hl
    rw [delta_norm h hh q hq] at hl
    have hb := hl.trans (hD a g ha hg).2.2
    rw [han,mul_one,hgn] at hb
    have h4 : (4 : ℝ≥0∞)^recip q ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff]
    have h4t : (4 : ℝ≥0∞)^recip q ≠ ⊤ := by simp [ENNReal.rpow_eq_top_iff]
    have hb' : (2 : ℝ≥0∞) ≤ D * (4 : ℝ≥0∞)^recip q :=
      (ENNReal.mul_le_mul_right hP0 hPt).mp (by simpa [P,mul_assoc,mul_left_comm,mul_comm] using hb)
    apply (ENNReal.mul_le_mul_right h4 h4t).mp
    refine le_trans (le_of_eq ?_) hb'
    rw [abs_of_neg (lt_of_not_ge hR),twoPower_eq,
      show (4 : ℝ≥0∞) = (2 : ℝ≥0∞)^(2 : ℝ) by norm_num, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    rw [show -(2*recip q-1)+2*recip q = 1 by ring,ENNReal.rpow_one]

theorem l1_subset_lp (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (f : Seq) (hf : InSeq h 1 f) :
    InSeq h p f := by
  have hy : youngExponents 1 p p := by simp [youngExponents,recip,hp]
  have he : InSeq h p (identitySeq h) := (delta_mem h hh p hp 0).const_smul (h : ℂ)⁻¹
  have := (ordinary_young h hh 1 p p hy f (identitySeq h) hf he).2.1
  rwa [conv_right_identity h hh] at this

/-- The module norm ‖Jf‖_q is equivalent to the usual norm. -/
theorem module_norm_equiv (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q) (f : Seq) (hf : InSeq h q f) :
    seqNorm h q (J f) ≤ A q * seqNorm h q f ∧ seqNorm h q f ≤ A q * seqNorm h q (J f) := by
  refine ⟨((J_operator_bound h hh q hq).1 f hf).2, ?_⟩
  have := ((J_operator_bound h hh q hq).2 (J f) (J_mem h q f hf)).2
  rwa [Jinv_J] at this

end

end HFLean
