/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Convolution.L1

/-!
# The classical discrete Young inequality

Hölder's inequality and Young's inequality for the ordinary convolution on `T_h`, for all
admissible exponents including `∞`.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

/-- Convert the manuscript's real reciprocal convention to mathlib's extended exponents. -/
theorem recip_toReal_inv (p : Exponent) : recip p = (p⁻¹).toReal := by
  simp [recip, ENNReal.toReal_inv]

theorem conjugate_holder (p q : Exponent) (he : conjugate p q) :
    ENNReal.HolderConjugate p q := by
  have hp : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.1)
  have hq : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.2.1)
  refine ENNReal.holderConjugate_iff.mpr ?_
  apply ENNReal.toReal_eq_toReal_iff' (by simp [hp,hq]) ENNReal.one_ne_top |>.mp
  rw [ENNReal.toReal_add (by simp [hp]) (by simp [hq]), ← recip_toReal_inv, ← recip_toReal_inv]
  simpa using he.2.2

set_option maxHeartbeats 1000000 in
theorem pairing_bound (hh : 0 < h) (p q : Exponent) (he : conjugate p q)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) :
    Summable (fun n : ℤ => ‖f n * g n‖) ∧
    ENNReal.ofReal ‖pairing h f g‖ ≤ seqNorm h p f * seqNorm h q g := by
  letI : ENNReal.HolderConjugate p q := conjugate_holder p q he
  have hm : InSeq h 1 (f * g) := MemLp.mul (p := p) (q := q) (r := 1) hg hf
  have hn : seqNorm h 1 (f * g) ≤ seqNorm h p f * seqNorm h q g := by
    exact eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) (f := g) (φ := f) hg.1 hf.1
  refine ⟨(l1_iff_summable h hh _).mp hm, ?_⟩
  apply le_trans _ hn
  rw [seqNorm_one_mass]
  have hb : ‖∑' n : ℤ, (f*g) n‖ₑ ≤ mass (f*g) :=
    enorm_tsum_le_mass _ (mass_finite h hh _ hm)
  rw [pairing, ofReal_norm_eq_enorm, enorm_mul, ← ofReal_norm_eq_enorm,
    Complex.norm_real, Real.norm_of_nonneg hh.le]
  exact mul_le_mul_left' hb _

/-- Weighted counting version of the usual Hölder estimate; all three indices
are permitted to be infinite. -/
theorem count_holder_real (p q r : Exponent) (he : ENNReal.HolderTriple p q r)
    (a b : ℤ → ℝ) :
    eLpNorm (a*b) r (latticeMeasure h) ≤
      eLpNorm a p (latticeMeasure h) * eLpNorm b q (latticeMeasure h) := by
  letI := he
  exact eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) (f := b) (φ := a)
    (measurable_of_countable b).aestronglyMeasurable
        (measurable_of_countable a).aestronglyMeasurable

theorem latticeMeasure_ne_zero (hh : 0 < h) : latticeMeasure h ≠ 0 := by
  intro he
  have hs := congrArg (fun μ : Measure ℤ => μ {0}) he
  simp [latticeMeasure, hh] at hs
  exact hh.not_le hs

theorem weighted_rpow_sum (p : Exponent) (hp : p ≠ 0) (ht : p ≠ ⊤) (f : Seq) :
    seqNorm h p f ^ p.toReal = ENNReal.ofReal h * (∑' n : ℤ, ‖f n‖ₑ ^ p.toReal) := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp ht
  rw [seqNorm, eLpNorm_eq_lintegral_rpow_enorm hp ht, ← ENNReal.rpow_mul]
  rw [one_div, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_one, latticeMeasure, lintegral_smul_measure,
    lintegral_count, smul_eq_mul]

theorem powered_norm (hh : 0 < h) (p : Exponent) (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (a : ℝ) (ha : 0 ≤ a) (f : Seq) :
    eLpNorm (fun n => ‖f n‖ ^ a) (ENNReal.ofReal (a / p.toReal))⁻¹ (latticeMeasure h) =
      seqNorm h p f ^ a := by
  by_cases hz : a = 0
  · subst a
    simp only [zero_div, ENNReal.ofReal_zero, ENNReal.inv_zero, Real.rpow_zero, ENNReal.rpow_zero]
    rw [eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero (latticeMeasure_ne_zero h hh)]
    simp
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  rw [eLpNorm_norm_rpow f ha']
  congr 2
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hdiv : 0 < a / p.toReal := div_pos ha' hp'
  have h1 : ENNReal.ofReal (a / p.toReal) ≠ 0 := by simp [hdiv]
  have h2 : ENNReal.ofReal (a / p.toReal) ≠ ⊤ := ENNReal.ofReal_ne_top
  apply ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp [h1]) ENNReal.ofReal_ne_top) hpt
      |>.mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hdiv.le,
      ENNReal.toReal_ofReal ha]
  field_simp

theorem finite_young_exponents (p q r : Exponent) (he : youngExponents p q r)
    (hrt : r ≠ ⊤) : p ≠ ⊤ ∧ q ≠ ⊤ ∧ 0 < p.toReal ∧ 0 < q.toReal ∧ 0 < r.toReal ∧
      p.toReal ≤ r.toReal ∧ q.toReal ≤ r.toReal := by
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.2.2.1)
  have hr' : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hrp : 0 < recip r := inv_pos.mpr hr'
  have hrecip (s : Exponent) (hs : 1 ≤ s) : recip s ≤ 1 := by
    by_cases ht : s = ⊤
    · simp [ht, recip]
    have h1 : 1 ≤ s.toReal := by simpa using ENNReal.toReal_mono ht hs
    exact inv_le_one_of_one_le₀ h1
  have hpt : p ≠ ⊤ := by
    intro h
    have hc := he.2.2.2
    simp [h, recip] at hc
    have hh := hrecip q he.2.1
    dsimp [recip] at hh hrp
    linarith
  have hqt : q ≠ ⊤ := by
    intro h
    have hc := he.2.2.2
    simp [h, recip] at hc
    have hh := hrecip p he.1
    dsimp [recip] at hh hrp
    linarith
  have hp' : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one he.1)) hpt
  have hq' : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one he.2.1)) hqt
  refine ⟨hpt,hqt,hp',hq',hr',?_,?_⟩
  · apply (inv_le_inv₀ hr' hp').mp
    have hh := hrecip q he.2.1
    have hc := he.2.2.2
    dsimp [recip] at hc hh
    linarith
  · apply (inv_le_inv₀ hr' hq').mp
    have hh := hrecip p he.1
    have hc := he.2.2.2
    dsimp [recip] at hc hh
    linarith

/-- The power-weighted row sums have exactly the product mass, by Tonelli
and the translation bijection of the integer lattice. -/
theorem young_power_mass (p q : Exponent) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpt : p ≠ ⊤) (hqt : q ≠ ⊤) (f g : Seq) :
    ENNReal.ofReal h * (∑' n : ℤ, ENNReal.ofReal h *
      ∑' m : ℤ, ‖f m‖ₑ ^ p.toReal * ‖g (n-m)‖ₑ ^ q.toReal) =
      seqNorm h p f ^ p.toReal * seqNorm h q g ^ q.toReal := by
  rw [weighted_rpow_sum h p hp hpt, weighted_rpow_sum h q hq hqt,
      ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  have e (m : ℤ) : (∑' n : ℤ, ‖g (n-m)‖ₑ ^ q.toReal) =
      ∑' n : ℤ, ‖g n‖ₑ ^ q.toReal :=
    (Equiv.addRight (-m)).tsum_eq (fun n => ‖g n‖ₑ ^ q.toReal)
  simp_rw [ENNReal.tsum_mul_left, e, ENNReal.tsum_mul_right]
  ac_rfl

theorem row_weighted_norm (hh : 0 < h) (p q r : Exponent)
    (he : youngExponents p q r) (hrt : r ≠ ⊤)
    (f g : Seq) (n : ℤ) :
    ENNReal.ofReal h * mass (fun m => f m * g (n-m)) ≤
      (ENNReal.ofReal h * ∑' m : ℤ, ‖f m‖ₑ ^ p.toReal * ‖g (n-m)‖ₑ ^ q.toReal) ^
        r.toReal⁻¹ *
      (seqNorm h p f ^ (1-p.toReal/r.toReal) * seqNorm h q g ^ (1-q.toReal/r.toReal)) := by
  obtain ⟨hpt,hqt,hP,hQ,hR,hPR,hQR⟩ := finite_young_exponents p q r he hrt
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.1)
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.2.1)
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.2.2.1)
  let a : ℝ := 1-p.toReal/r.toReal
  let b : ℝ := 1-q.toReal/r.toReal
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hR).mpr hPR)
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one hR).mpr hQR)
  let u : Exponent := (ENNReal.ofReal (a / p.toReal))⁻¹
  let v : Exponent := (ENNReal.ofReal (b / q.toReal))⁻¹
  let t : Exponent := (ENNReal.ofReal (a / p.toReal + b / q.toReal))⁻¹
  have ht : ENNReal.HolderTriple u v t := by
    constructor
    simp only [u, v, t, inv_inv, ENNReal.ofReal_add (div_nonneg ha hP.le) (div_nonneg hb hQ.le)]
  have ht' : ENNReal.HolderTriple r t 1 := by
    constructor
    simp only [t, inv_inv, inv_one]
    have hh' : r⁻¹ ≠ ⊤ := by simp [hr0]
    have hx : a / p.toReal + b / q.toReal = 1 - r.toReal⁻¹ := by
      have hc := he.2.2.2
      dsimp [recip] at hc
      calc
        _ = p.toReal⁻¹ + q.toReal⁻¹ - 2*r.toReal⁻¹ := by
          dsimp [a,b]
          field_simp [hP.ne', hQ.ne', hR.ne']
          ring
        _ = _ := by linarith
    apply ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hh', ENNReal.ofReal_ne_top⟩)
      ENNReal.one_ne_top |>.mp
    rw [ENNReal.toReal_add hh' ENNReal.ofReal_ne_top, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (add_nonneg (div_nonneg ha hP.le) (div_nonneg hb hQ.le)), hx]
    simp
  let g' : Seq := fun m => g (n-m)
  have hg' : seqNorm h q g' = seqNorm h q g := by
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight n)
    have he' : g' = g ∘ e := by funext m; simp [g',e, sub_eq_add_neg, add_comm]
    rw [he', seqNorm_perm]
  let A : ℤ → ℝ := fun m => ‖f m‖ ^ (p.toReal/r.toReal) * ‖g' m‖ ^ (q.toReal/r.toReal)
  let B : ℤ → ℝ := fun m => ‖f m‖ ^ a
  let C : ℤ → ℝ := fun m => ‖g' m‖ ^ b
  have heq : (fun m => ‖f m * g' m‖) = A * (B*C) := by
    funext m
    simp only [A, B, C, Pi.mul_apply, norm_mul]
    calc
      _ = ‖f m‖ ^ (p.toReal/r.toReal+a) * ‖g' m‖ ^ (q.toReal/r.toReal+b) := by
        simp [a,b]
      _ = _ := by
        rw [Real.rpow_add_of_nonneg (norm_nonneg _) (div_nonneg hP.le hR.le) ha,
          Real.rpow_add_of_nonneg (norm_nonneg _) (div_nonneg hQ.le hR.le) hb]
        ring
  have hA : eLpNorm A r (latticeMeasure h) =
      (ENNReal.ofReal h * ∑' m : ℤ, ‖f m‖ₑ ^ p.toReal * ‖g' m‖ₑ ^ q.toReal) ^ r.toReal⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hr0 hrt, one_div, latticeMeasure, lintegral_smul_measure,
      lintegral_count, smul_eq_mul]
    congr 2
    apply tsum_congr
    intro m
    rw [show ‖A m‖ₑ = ENNReal.ofReal (A m) by
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (by dsimp [A]; positivity)]]
    dsimp [A]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (div_nonneg hP.le hR.le),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (div_nonneg hQ.le hR.le),
      ofReal_norm_eq_enorm, ofReal_norm_eq_enorm, ENNReal.mul_rpow_of_nonneg _ _ hR.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hR.ne', div_mul_cancel₀ _ hR.ne']
  calc
    _ = seqNorm h 1 (fun m => f m * g' m) := by rw [seqNorm_one_mass]
    _ = eLpNorm (fun m => ‖f m * g' m‖) 1 (latticeMeasure h) := by rw [eLpNorm_norm]; rfl
    _ = eLpNorm (A * (B*C)) 1 (latticeMeasure h) := by rw [heq]
    _ ≤ eLpNorm A r (latticeMeasure h) * eLpNorm (B*C) t (latticeMeasure h) :=
      count_holder_real h r t 1 ht' A (B*C)
    _ ≤ eLpNorm A r (latticeMeasure h) *
        (eLpNorm B u (latticeMeasure h) * eLpNorm C v (latticeMeasure h)) :=
      mul_le_mul_left' (count_holder_real h u v t ht B C) _
    _ = _ := by rw [hA, powered_norm h hh p hp0 hpt a ha f, powered_norm h hh q hq0 hqt b hb g',
        hg']

set_option maxHeartbeats 1500000 in
/-- Ordinary discrete Young's inequality: independent classical dependency. -/
theorem ordinary_young (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) :
    (∀ n : ℤ, Summable (fun m : ℤ => ‖f m * g (n-m)‖)) ∧
    InSeq h r (conv h f g) ∧
    seqNorm h r (conv h f g) ≤ seqNorm h p f * seqNorm h q g := by
  by_cases hrt : r = ⊤
  · subst r
    have he' : conjugate p q := ⟨he.1, he.2.1, by simpa [recip] using he.2.2.2⟩
    have hr (n : ℤ) : Summable (fun m : ℤ => ‖f m * g (n-m)‖) ∧
        ‖conv h f g n‖ₑ ≤ seqNorm h p f * seqNorm h q g := by
      let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight n)
      have e' : (fun m => g (n-m)) = g ∘ e := by funext m; simp [e, sub_eq_add_neg, add_comm]
      have hb := pairing_bound h hh p q he' f (g ∘ e) hf (InSeq_perm h q g e hg)
      rw [seqNorm_perm, ← e', ofReal_norm_eq_enorm] at hb
      exact hb
    have hn : seqNorm h ⊤ (conv h f g) ≤ seqNorm h p f * seqNorm h q g := by
      rw [seq_norm_infty h hh]
      exact iSup_le (fun n => by simpa only [ofReal_norm_eq_enorm] using (hr n).2)
    exact ⟨fun n => (hr n).1, ⟨seq_measurable h _, hn.trans_lt (ENNReal.mul_lt_top hf.2 hg.2)⟩, hn⟩
  obtain ⟨hpt,hqt,hP,hQ,hR,hPR,hQR⟩ := finite_young_exponents p q r he hrt
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.1)
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.2.1)
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one he.2.2.1)
  have hh0 : ENNReal.ofReal h ≠ 0 := by simp [hh]
  let S : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal h *
    ∑' m : ℤ, ‖f m‖ₑ ^ p.toReal * ‖g (n-m)‖ₑ ^ q.toReal
  let A := seqNorm h p f
  let B := seqNorm h q g
  let a := 1-p.toReal/r.toReal
  let b := 1-q.toReal/r.toReal
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hR).mpr hPR)
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one hR).mpr hQR)
  have hS : ENNReal.ofReal h * ∑' n : ℤ, S n = A ^ p.toReal * B ^ q.toReal :=
    young_power_mass h p q hp0 hq0 hpt hqt f g
  have hSfin : ∀ n, S n < ⊤ := by
    intro n
    have ht : ENNReal.ofReal h * ∑' k : ℤ, S k < ⊤ := by
      rw [hS]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hP.le hf.2.ne)
        (ENNReal.rpow_lt_top_of_nonneg hQ.le hg.2.ne)
    have hl : (∑' k : ℤ, S k) < ⊤ := by
      by_contra! hbad
      rw [top_le_iff.mp hbad, ENNReal.mul_top hh0] at ht
      exact (lt_irrefl _) ht
    exact (ENNReal.le_tsum n).trans_lt hl
  have hrow (n : ℤ) : mass (fun m => f m * g (n-m)) < ⊤ := by
    have hbd := row_weighted_norm h hh p q r he hrt f g n
    have ht := hbd.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hR.le) (hSfin n).ne)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha hf.2.ne)
        (ENNReal.rpow_lt_top_of_nonneg hb hg.2.ne)))
    by_contra! hbad
    rw [top_le_iff.mp hbad, ENNReal.mul_top hh0] at ht
    exact (lt_irrefl _) ht
  have hpoint (n : ℤ) : ‖conv h f g n‖ₑ ^ r.toReal ≤
      S n * (A ^ a * B ^ b) ^ r.toReal := by
    have hbd : ‖conv h f g n‖ₑ ≤ S n ^ r.toReal⁻¹ * (A ^ a * B ^ b) := by
      calc
        _ = ENNReal.ofReal h * ‖∑' m : ℤ, f m * g (n-m)‖ₑ := by
          rw [conv, enorm_mul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg hh.le]
        _ ≤ ENNReal.ofReal h * mass (fun m => f m * g (n-m)) :=
          mul_le_mul_left' (enorm_tsum_le_mass _ (hrow n)) _
        _ ≤ _ := row_weighted_norm h hh p q r he hrt f g n
    have hpw := ENNReal.rpow_le_rpow hbd hR.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hR.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hR.ne',
      ENNReal.rpow_one] at hpw
  have hnorm : seqNorm h r (conv h f g) ≤ A * B := by
    apply (ENNReal.rpow_le_rpow_iff hR).mp
    rw [weighted_rpow_sum h r hr0 hrt]
    calc
      _ ≤ ENNReal.ofReal h * ∑' n : ℤ, S n * (A ^ a * B ^ b) ^ r.toReal :=
        mul_le_mul_left' (ENNReal.tsum_le_tsum hpoint) _
      _ = (A ^ p.toReal * B ^ q.toReal) * (A ^ a * B ^ b) ^ r.toReal := by
        rw [ENNReal.tsum_mul_right, ← mul_assoc, hS]
      _ = (A * B) ^ r.toReal := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hR.le, ENNReal.mul_rpow_of_nonneg A B hR.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        calc
          _ = (A ^ p.toReal * A ^ (a*r.toReal)) * (B ^ q.toReal * B ^ (b*r.toReal)) := by ac_rfl
          _ = _ := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hP.le (mul_nonneg ha hR.le),
              ← ENNReal.rpow_add_of_nonneg _ _ hQ.le (mul_nonneg hb hR.le)]
            have e1 : p.toReal + a*r.toReal = r.toReal := by dsimp [a]; field_simp
            have e2 : q.toReal + b*r.toReal = r.toReal := by dsimp [b]; field_simp
            rw [e1,e2]
  exact ⟨fun n => summable_norm_of_mass (hrow n),
    ⟨seq_measurable h _, hnorm.trans_lt (ENNReal.mul_lt_top hf.2 hg.2)⟩, hnorm⟩

end

end HFLean
