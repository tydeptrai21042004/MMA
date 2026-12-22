/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Convolution.Algebra
import Mathlib.Analysis.MeanInequalitiesPow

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

/-- Theorem 3.1: absolute convergence of trilinear pairing and estimate. -/
theorem young_trilinear (hh : 0 < h) (p q r : Exponent)
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (_hp' : p < ⊤) (_hq' : q < ⊤) (hr' : r < ⊤)
    (he : recip p + recip q + recip r = 2)
    (f g k : Seq) (hf : InSeq h p f) (hg : InSeq h q g) (hk : InSeq h r k) :
    Summable (fun n : ℤ => ‖star h f g n * k n‖) ∧
    ENNReal.ofReal ‖pairing h (star h f g) k‖ ≤
      2 * seqNorm h p f * seqNorm h q g * seqNorm h r k := by
  let t : Exponent := (ENNReal.ofReal (1-recip r))⁻¹
  have hR : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr'.ne hr.le
  have hrec : recip r ≤ 1 := inv_le_one_of_one_le₀ hR
  have hrec' : 0 ≤ recip r := inv_nonneg.mpr ENNReal.toReal_nonneg
  have ht : 1 ≤ t := by
    dsimp [t]
    rw [← ENNReal.inv_le_inv, inv_inv, inv_one]
    simpa using ENNReal.ofReal_le_ofReal (show 1-recip r ≤ 1 by linarith)
  have ht' : recip t = 1-recip r := by
    rw [recip_toReal_inv]
    simp [t, ENNReal.toReal_ofReal (sub_nonneg.mpr hrec)]
  have hpc : youngExponents p q t := ⟨hp.le,hq.le,ht,by rw [ht']; linarith⟩
  have htc : conjugate t r := ⟨ht,hr.le,by rw [ht']; ring⟩
  obtain ⟨_,hm,hn⟩ := young h hh p q t hpc f g hf hg
  obtain ⟨hs,hb⟩ := pairing_bound h hh t r htc (star h f g) k hm hk
  exact ⟨hs, hb.trans (mul_le_mul_right' hn _)⟩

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

theorem Jinv_pair_energy (f : Seq) (n : ℤ) :
    ‖Jinv f n‖ₑ ^ (2 : ℝ) + ‖Jinv f (-n)‖ₑ ^ (2 : ℝ) =
      ‖f n‖ₑ ^ (2 : ℝ) + ‖f (-n)‖ₑ ^ (2 : ℝ) := by
  simpa only [J_Jinv] using (J_pair_energy (Jinv f) n).symm

theorem concave_pair_rpow (x y : ℝ≥0∞) (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) :
    x ^ k + y ^ k ≤ (2 : ℝ≥0∞) ^ (1-k) * (x+y) ^ k := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (x ^ k) (y ^ k)
    (one_le_inv₀ hk |>.mpr hk1)
  have h' := ENNReal.rpow_le_rpow h hk.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hk.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ hk.ne', ENNReal.rpow_one,
    ENNReal.rpow_one, inv_mul_cancel₀ hk.ne', ENNReal.rpow_one] at h'
  rwa [show (k⁻¹-1)*k = 1-k by field_simp] at h'

theorem pair_power_comparison (x y u v : ℝ≥0∞) (k : ℝ) (hk : 0 < k)
    (he : x+y = u+v) :
    x ^ k + y ^ k ≤ (2 : ℝ≥0∞) ^ |k-1| * (u^k+v^k) := by
  by_cases h1 : 1 ≤ k
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    exact (ENNReal.add_rpow_le_rpow_add x y h1).trans
      (he.symm ▸ ENNReal.rpow_add_le_mul_rpow_add_rpow u v h1)
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h1)), neg_sub]
    calc
      _ ≤ (2 : ℝ≥0∞) ^ (1-k) * (x+y)^k := concave_pair_rpow x y k hk (le_of_not_ge h1)
      _ = (2 : ℝ≥0∞) ^ (1-k) * (u+v)^k := by rw [he]
      _ ≤ _ := mul_le_mul_left' (ENNReal.rpow_add_le_add_rpow u v hk.le (le_of_not_ge h1)) _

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

theorem pair_energy_norm_bound (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (f g : Seq)
    (he : ∀ n : ℤ, ‖g n‖ₑ ^ (2 : ℝ) + ‖g (-n)‖ₑ ^ (2 : ℝ) =
      ‖f n‖ₑ ^ (2 : ℝ) + ‖f (-n)‖ₑ ^ (2 : ℝ)) :
    seqNorm h p g ≤ A p * seqNorm h p f := by
  by_cases hpt : p = ⊤
  · subst p
    rw [seq_norm_infty h hh g]
    apply iSup_le
    intro n
    rw [ofReal_norm_eq_enorm]
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).mp
    have hA : A ⊤ ^ (2 : ℝ) = 2 := by
      rw [A_eq_rpow, ← ENNReal.rpow_mul]
      norm_num [recip, abs_of_nonneg]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ)), hA]
    have hf (m : ℤ) : ‖f m‖ₑ ≤ seqNorm h ⊤ f := by
      rw [seq_norm_infty h hh]
      simpa only [ofReal_norm_eq_enorm] using le_iSup (fun n : ℤ => ENNReal.ofReal ‖f n‖) m
    calc
      _ ≤ ‖g n‖ₑ ^ (2 : ℝ) + ‖g (-n)‖ₑ ^ (2 : ℝ) := le_self_add
      _ = _ := he n
      _ ≤ seqNorm h ⊤ f ^ (2 : ℝ) + seqNorm h ⊤ f ^ (2 : ℝ) :=
        add_le_add (ENNReal.rpow_le_rpow (hf n) (by norm_num))
            (ENNReal.rpow_le_rpow (hf (-n)) (by norm_num))
      _ = _ := by ring
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hP := ENNReal.toReal_pos hp0 hpt
  let k : ℝ := p.toReal / 2
  have hk : 0 < k := by dsimp [k]; positivity
  have hb (n : ℤ) :
      ‖g n‖ₑ ^ p.toReal + ‖g (-n)‖ₑ ^ p.toReal ≤
        (2 : ℝ≥0∞) ^ |k-1| * (‖f n‖ₑ ^ p.toReal + ‖f (-n)‖ₑ ^ p.toReal) := by
    have h := pair_power_comparison _ _ _ _ k hk (he n)
    simpa only [← ENNReal.rpow_mul, show (2 : ℝ)*k = p.toReal by dsimp [k]; ring] using h
  have htot := ENNReal.tsum_le_tsum hb
  have hr (z : Seq) : (∑' n : ℤ, ‖z (-n)‖ₑ ^ p.toReal) = ∑' n : ℤ, ‖z n‖ₑ ^ p.toReal :=
    (Equiv.neg ℤ).tsum_eq (fun n => ‖z n‖ₑ ^ p.toReal)
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_add, hr g, hr f, ← two_mul, ← two_mul]
      at htot
  have hsum : (∑' n : ℤ, ‖g n‖ₑ ^ p.toReal) ≤
      (2 : ℝ≥0∞) ^ |k-1| * (∑' n : ℤ, ‖f n‖ₑ ^ p.toReal) := by
    have hcomm : (2 : ℝ≥0∞)^|k-1| * (2 * ∑' n : ℤ, ‖f n‖ₑ ^ p.toReal) =
      2 * ((2 : ℝ≥0∞)^|k-1| * ∑' n : ℤ, ‖f n‖ₑ ^ p.toReal) := by ac_rfl
    rw [hcomm] at htot
    exact (ENNReal.mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp htot
  have hA : A p ^ p.toReal = (2 : ℝ≥0∞) ^ |k-1| := by
    have e : (recip p-1/2)*p.toReal = -(k-1) := by
      dsimp [recip,k]
      field_simp
      ring
    rw [A_eq_rpow, ← ENNReal.rpow_mul, ← abs_of_nonneg hP.le, ← abs_mul, e, abs_neg]
  apply (ENNReal.rpow_le_rpow_iff hP).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le,hA,weighted_rpow_sum h p hp0 hpt,
    weighted_rpow_sum h p hp0 hpt]
  calc
    _ ≤ ENNReal.ofReal h * ((2 : ℝ≥0∞) ^ |k-1| * ∑' n : ℤ, ‖f n‖ₑ ^ p.toReal) :=
      mul_le_mul_left' hsum _
    _ = _ := by ac_rfl

theorem J_operator_bound (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) :
    operatorBound h p J (A p) ∧ operatorBound h p Jinv (A p) := by
  exact ⟨fun f hf => ⟨J_mem h p f hf, pair_energy_norm_bound h hh p hp f (J f) (J_pair_energy f)⟩,
    fun f hf => ⟨Jinv_mem h p f hf, pair_energy_norm_bound h hh p hp f (Jinv f)
        (Jinv_pair_energy f)⟩⟩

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

theorem Jinv_eq_reflect_J (f : Seq) : Jinv f = reflect (J f) := by
  funext n
  simp only [Jinv,reflect,J,evenPart,oddPart,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      neg_neg]
  ring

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
