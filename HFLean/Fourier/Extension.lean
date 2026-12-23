/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Convolution.Young
import HFLean.Fourier.Parseval

/-!
# Continuous extensions of the transforms

Density of finite truncations, existence and uniqueness of extensions, and a converse to Hölder's
inequality tested on finitely supported sequences.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

theorem extension_unique (_hh : 0 < h) (T : Seq → Spectrum) (q : Exponent) (hq : 1 ≤ q)
    (f : Seq) (V W : Spectrum) (hV : Extension h T q f V) (hW : Extension h T q f W) :
    V =ᵐ[frequencyMeasure h] W := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have hb (M : ℕ) : freqNorm h q (V-W) ≤
      freqNorm h q (T (trunc M f)-W) + freqNorm h q (T (trunc M f)-V) := by
    have he : V-W = (T (trunc M f)-W)-(T (trunc M f)-V) := by abel
    rw [he]
    exact eLpNorm_sub_le ((hW.2.1 M).sub hW.1.1) ((hV.2.1 M).sub hV.1.1) hq
  have hlim : Tendsto (fun M => freqNorm h q (T (trunc M f)-W) +
      freqNorm h q (T (trunc M f)-V)) atTop (𝓝 0) := by
    simpa only [add_zero] using hW.2.2.add hV.2.2
  have hz : freqNorm h q (V-W) = 0 :=
    le_antisymm (ge_of_tendsto' hlim hb) bot_le
  have he := (eLpNorm_eq_zero_iff (hV.1.1.sub hW.1.1) hq0).mp hz
  filter_upwards [he] with y hy
  exact sub_eq_zero.mp hy

theorem F_sub (hh : 0 < h) (f g : Seq) (hf : InSeq h 1 f) (hg : InSeq h 1 g) :
    F h (f-g) = F h f - F h g := by
  simpa only [one_smul,neg_one_smul,← sub_eq_add_neg] using
    F_linear h hh f g hf hg 1 (-1)

theorem F_frequency_bound (hh : 0 < h) (q : Exponent) (f : Seq) (hf : InSeq h 1 f) :
    InFreq h q (F h f) ∧
    freqNorm h q (F h f) ≤ (ENNReal.ofReal (1/h)) ^ recip q * seqNorm h 1 f := by
  have hpoint (y : ℝ) : ‖F h f y‖ ≤ h * ∑' n : ℤ, ‖f n‖ := F_point_bound h hh f hf y
  have he : ENNReal.ofReal (h * ∑' n : ℤ, ‖f n‖) = seqNorm h 1 f := by
    rw [ENNReal.ofReal_mul hh.le, ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _)
      ((l1_iff_summable h hh f).mp hf), seqNorm_one]
  have hb : freqNorm h q (F h f) ≤
      (ENNReal.ofReal (1/h)) ^ recip q * seqNorm h 1 f := by
    simpa only [freqNorm,frequency_mass h hh,recip,he] using
      (eLpNorm_le_of_ae_bound (p := q) (μ := frequencyMeasure h)
        (ae_of_all _ hpoint))
  refine ⟨⟨(F_continuous h hh f hf).aestronglyMeasurable, hb.trans_lt ?_⟩,hb⟩
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.ofReal_ne_top)
    hf.2

theorem F_extension_l1 (hh : 0 < h) (q : Exponent) (f : Seq) (hf : InSeq h 1 f) :
    Extension h (F h) q f (F h f) := by
  refine ⟨(F_frequency_bound h hh q f hf).1,
    fun M => (F_continuous h hh _ (trunc_in_l1 h hh M f)).aestronglyMeasurable,?_⟩
  have ht := trunc_norm_tendsto h hh 1 (by norm_num) (by norm_num) f hf
  have hC : (ENNReal.ofReal (1/h)) ^ recip q ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      ENNReal.ofReal_ne_top).ne
  have hb := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (1/h)) ^ recip q) ht (Or.inr hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun M => (ENNReal.ofReal (1/h)) ^ recip q *
      seqNorm h 1 (trunc M f-f)) atTop (𝓝 0) by simpa using hb)
    (fun _ => bot_le)
  intro M
  dsimp only
  rw [← F_sub h hh _ _ (trunc_in_l1 h hh M f) hf]
  exact (F_frequency_bound h hh q _ ((trunc_in_l1 h hh M f).sub hf)).2

/-- A finite-support bound with constant one produces the continuous extension. -/
theorem F_extension_exists (hh : 0 < h) (p q : Exponent) (hp : 1 ≤ p) (hpt : p ≠ ⊤) (hq : 1 ≤ q)
    (hb : ∀ a, finSupp a → freqNorm h q (F h a) ≤ seqNorm h p a)
    (f : Seq) (hf : InSeq h p f) :
    ∃ V, Extension h (F h) q f V ∧ freqNorm h q V ≤ seqNorm h p f := by
  haveI : Fact (1 ≤ q) := ⟨hq⟩
  have hm (M : ℕ) : InFreq h q (F h (trunc M f)) :=
    (F_frequency_bound h hh q _ (trunc_in_l1 h hh M f)).1
  let u : ℕ → Lp ℂ q (frequencyMeasure h) := fun M => (hm M).toLp _
  have ht := trunc_norm_tendsto h hh p hp hpt f hf
  have hdist (M N : ℕ) : edist (u M) (u N) ≤
      seqNorm h p (trunc M f - f) + seqNorm h p (trunc N f - f) := by
    rw [Lp.edist_toLp_toLp]
    rw [← F_sub h hh _ _ (trunc_in_l1 h hh M f) (trunc_in_l1 h hh N f)]
    refine (hb _ (finSupp_sub _ _ (trunc_finSupp M f) (trunc_finSupp N f))).trans ?_
    have he : trunc M f - trunc N f = (trunc M f - f) - (trunc N f - f) := by abel
    rw [he]
    exact eLpNorm_sub_le (seq_measurable h _) (seq_measurable h _) hp
  have hu : CauchySeq u := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < ε/2 := ENNReal.half_pos hε.ne'
    obtain ⟨N,hN⟩ := (eventually_atTop.mp (ht.eventually (gt_mem_nhds hε2)))
    refine ⟨N, fun m hm' n hn => (hdist m n).trans_lt ?_⟩
    calc
      _ < ε/2 + ε/2 := ENNReal.add_lt_add (hN m hm') (hN n hn)
      _ = ε := ENNReal.add_halves ε
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hu
  have hlim : Tendsto (fun M => freqNorm h q (F h (trunc M f) - ⇑v)) atTop (𝓝 0) := by
    have := tendsto_iff_edist_tendsto_0.mp hv
    refine this.congr fun M => ?_
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hm M).coeFn_toLp.sub (EventuallyEq.refl _ _))
  refine ⟨v, ⟨Lp.memLp v, fun M => (hm M).1, hlim⟩, ?_⟩
  have hb' (M : ℕ) : freqNorm h q v ≤ seqNorm h p f + freqNorm h q (F h (trunc M f) - ⇑v) := by
    have he : (⇑v : Spectrum) = F h (trunc M f) - (F h (trunc M f) - ⇑v) := by abel
    calc
      freqNorm h q v = freqNorm h q (F h (trunc M f) - (F h (trunc M f) - ⇑v)) := by rw [← he]
      _ ≤ freqNorm h q (F h (trunc M f)) + freqNorm h q (F h (trunc M f) - ⇑v) :=
        eLpNorm_sub_le (hm M).1 ((hm M).1.sub (Lp.memLp v).1) hq
      _ ≤ _ := by
        gcongr
        refine (hb _ (trunc_finSupp M f)).trans (eLpNorm_mono fun n => ?_)
        by_cases hn : n.natAbs ≤ M <;> simp [trunc,hn]
  have hl := hlim.const_add (seqNorm h p f)
  rw [add_zero] at hl
  exact ge_of_tendsto' hl hb'

/-- Converse Hölder: testing against finitely supported sequences. -/
theorem norming (hh : 0 < h) (p q : Exponent) (he : conjugate p q) (hpt : p ≠ ⊤)
    (g : Seq) (C : ℝ≥0∞)
    (hb : ∀ a, finSupp a → ‖pairing h a g‖ₑ ≤ C * seqNorm h p a) :
    seqNorm h q g ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le he.1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le he.2.1).ne'
  have hh0 : ENNReal.ofReal h ≠ 0 := by simp [hh]
  have hhe : ‖(h : ℂ)‖ₑ = ENNReal.ofReal h := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg hh.le]
  by_cases hqt : q = ⊤
  · subst q
    have hp1 : recip p = 1 := by have := he.2.2; simpa [recip] using this
    rw [seq_norm_infty h hh]
    apply iSup_le
    intro n
    have hd := hb (delta n) ((Set.finite_singleton n).subset (by
      intro m hm; by_contra hc; exact hm (by simp [delta, show m ≠ n from hc])))
    rw [delta_norm h hh p he.1, hp1, ENNReal.rpow_one, pairing,
      tsum_eq_single n (fun m hm => by simp [delta,hm]), enorm_mul, hhe, mul_comm C] at hd
    rw [ofReal_norm_eq_enorm]
    exact (ENNReal.mul_le_mul_left hh0 ENNReal.ofReal_ne_top).mp (by simpa [delta] using hd)
  have hP := ENNReal.toReal_pos hp0 hpt
  have hQ := ENNReal.toReal_pos hq0 hqt
  have hrec : p.toReal⁻¹ + q.toReal⁻¹ = 1 := he.2.2
  have hPQ : (q.toReal - 1) * p.toReal = q.toReal := by
    field_simp at hrec; nlinarith
  have hmain (T : Finset ℤ) :
      (ENNReal.ofReal h * ∑ n ∈ T, ‖g n‖ₑ ^ q.toReal) ^ recip q ≤ C := by
    let a : Seq := fun n => if n ∈ T then
      (starRingEnd ℂ) (g n) * ((‖g n‖ ^ (q.toReal - 2) : ℝ) : ℂ) else 0
    have ha : finSupp a := T.finite_toSet.subset (by
      intro n hn; by_contra hc; exact hn (by simp [a, show n ∉ T from hc]))
    have hag (n : ℤ) (hn : n ∈ T) : a n * g n = ((‖g n‖ ^ q.toReal : ℝ) : ℂ) := by
      simp only [a, if_pos hn]
      by_cases hg : g n = 0
      · simp [hg, Real.zero_rpow hQ.ne']
      · have hgp : 0 < ‖g n‖ := norm_pos_iff.mpr hg
        have e : (starRingEnd ℂ) (g n) * g n = ((‖g n‖^2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          _ = ((starRingEnd ℂ) (g n) * g n) * ((‖g n‖ ^ (q.toReal - 2) : ℝ) : ℂ) := by ring
          _ = _ := by
            rw [e, ← Complex.ofReal_mul]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_add hgp]
            congr 1; push_cast; ring
    have han (n : ℤ) (hn : n ∈ T) : ‖a n‖ₑ ^ p.toReal = ‖g n‖ₑ ^ q.toReal := by
      simp only [a, if_pos hn]
      by_cases hg : g n = 0
      · simp [hg, ENNReal.zero_rpow_of_pos hP, ENNReal.zero_rpow_of_pos hQ]
      · have hgp : 0 < ‖g n‖ := norm_pos_iff.mpr hg
        have e : ‖(starRingEnd ℂ) (g n) * ((‖g n‖ ^ (q.toReal - 2) : ℝ) : ℂ)‖ =
            ‖g n‖ ^ (q.toReal - 1) := by
          rw [norm_mul, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          nth_rewrite 1 [← Real.rpow_one ‖g n‖]
          rw [← Real.rpow_add hgp]
          congr 1; ring
        rw [← ofReal_norm_eq_enorm, e, ← ofReal_norm_eq_enorm,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hP.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQ.le,
          ← Real.rpow_mul (norm_nonneg _), hPQ]
    let S := ENNReal.ofReal h * ∑ n ∈ T, ‖g n‖ₑ ^ q.toReal
    have hS : S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun n _ => ENNReal.rpow_ne_top_of_nonneg hQ.le (by simp))
    have h1 : ‖pairing h a g‖ₑ = S := by
      rw [pairing, tsum_eq_sum (s := T) (fun n hn => by simp [a,hn]),
        Finset.sum_congr rfl hag, enorm_mul, hhe, ← Complex.ofReal_sum, ← ofReal_norm_eq_enorm,
        Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
      dsimp only [S]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQ.le]
    have h2 : seqNorm h p a = S ^ recip p := by
      apply ENNReal.rpow_left_injective hP.ne'
      dsimp only
      rw [weighted_rpow_sum h p hp0 hpt, ← ENNReal.rpow_mul, recip, inv_mul_cancel₀ hP.ne',
        ENNReal.rpow_one, tsum_eq_sum (s := T) (fun n hn => by
          simp [a,hn, ENNReal.zero_rpow_of_pos hP]), Finset.sum_congr rfl han]
    have h3 := hb a ha
    rw [h1,h2] at h3
    exact cancel_power hS (inv_pos.mpr hQ) hrec h3
  apply (ENNReal.rpow_le_rpow_iff hQ).mp
  rw [weighted_rpow_sum h q hq0 hqt, ← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  have := ENNReal.rpow_le_rpow (hmain T) hQ.le
  rwa [← ENNReal.rpow_mul, recip, inv_mul_cancel₀ hQ.ne', ENNReal.rpow_one, Finset.mul_sum] at this

end

end HFLean
