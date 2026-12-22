/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Fourier.Interpolation

/-!
# Plancherel and Hausdorff-Young theorems

Proposition 2.1, Lemma 4.1, Proposition 4.2 and Theorem 4.3.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

def range12 (p : Exponent) : Prop := 1 ≤ p ∧ p ≤ 2

def HYBound (T : Seq → Spectrum) (p q : Exponent) (C : ℝ≥0∞) : Prop :=
  ∀ f, InSeq h p f → ∃ V, Extension h T q f V ∧ freqNorm h q V ≤ C * seqNorm h p f

theorem conj_one (q : Exponent) (he : conjugate 1 q) : q = ⊤ := by
  by_contra hqt
  have hq0 := (zero_lt_one.trans_le he.2.1).ne'
  have hpos : 0 < recip q := inv_pos.mpr (ENNReal.toReal_pos hq0 hqt)
  have hr := he.2.2
  have h1 : recip 1 = 1 := by norm_num [recip]
  linarith

theorem conj_two (q : Exponent) (he : conjugate 2 q) : q = 2 := by
  have hq0 := (zero_lt_one.trans_le he.2.1).ne'
  have hr := he.2.2
  have hrec : recip q = 1/2 := by norm_num [recip] at hr ⊢; linarith
  have hqt : q ≠ ⊤ := by intro e; simp [e,recip] at hrec
  apply (ENNReal.toReal_eq_toReal_iff' hqt (by norm_num)).mp
  have hinv := congrArg (fun x : ℝ => x⁻¹) hrec
  simpa [recip] using hinv

/-- Hausdorff–Young with constant one on finitely supported sequences, for all 1≤p≤2. -/
theorem fourier_HY_finite (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q)
    (a : Seq) (ha : finSupp a) : freqNorm h q (F h a) ≤ seqNorm h p a := by
  by_cases hp1 : p = 1
  · subst p
    rw [conj_one q he]
    simpa [recip] using (F_frequency_bound h hh ⊤ a (finSupp_l1 h hh a ha)).2
  by_cases hp2 : p = 2
  · subst p
    rw [conj_two q he]
    exact (fourier_two h hh a (finSupp_l1 h hh a ha)).le
  exact fourier_HY_finite_interior h hh p q (lt_of_le_of_ne hp.1 (Ne.symm hp1))
    (lt_of_le_of_ne hp.2 hp2) he a ha

/-- Lemma 4.1 (ii): Fourier Hausdorff–Young on all of ℓp, 1≤p≤2. -/
theorem fourier_HY (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q) :
    HYBound h (F h) p q 1 := by
  intro f hf
  obtain ⟨V,hV,hn⟩ := F_extension_exists h hh p q hp.1 (hp.2.trans_lt (by norm_num)).ne he.2.1
    (fourier_HY_finite h hh p q hp he) f hf
  exact ⟨V,hV,by rwa [one_mul]⟩

/-- Plancherel theorem for the h-Fourier transform. -/
theorem fourier_plancherel (hh : 0 < h) : Plancherel h (F h) := by
  refine ⟨?_,?_,?_⟩
  · intro f hf
    obtain ⟨V,hV,hn⟩ := F_extension_exists h hh 2 2 (by norm_num) (by norm_num) (by norm_num)
      (fun a ha => (fourier_two h hh a (finSupp_l1 h hh a ha)).le) f hf
    refine ⟨V,hV,le_antisymm hn ?_⟩
    have ht := trunc_norm_tendsto h hh 2 (by norm_num) (by norm_num) f hf
    have hlim := (ht.add hV.2.2).add_const (freqNorm h 2 V)
    rw [add_zero, zero_add] at hlim
    refine ge_of_tendsto' hlim fun M => ?_
    have ha := trunc_in_l1 h hh M f
    have hm := (F_frequency_bound h hh 2 _ ha).1
    calc
      seqNorm h 2 f = seqNorm h 2 (trunc M f - (trunc M f - f)) := by congr 1; abel
      _ ≤ seqNorm h 2 (trunc M f) + seqNorm h 2 (trunc M f - f) :=
        eLpNorm_sub_le (seq_measurable h _) (seq_measurable h _) (by norm_num)
      _ = freqNorm h 2 ((F h (trunc M f) - V) + V) + seqNorm h 2 (trunc M f - f) := by
        rw [← fourier_two h hh _ ha]; congr 2; abel
      _ ≤ (freqNorm h 2 (F h (trunc M f) - V) + freqNorm h 2 V) + seqNorm h 2 (trunc M f - f) := by
        gcongr
        exact eLpNorm_add_le (hm.1.sub hV.1.1) hV.1.1 (by norm_num)
      _ = _ := by ring
  · intro V hV
    have hP := parseval h hh V hV
    refine ⟨inverseF h V,hP.1,hV,fun M =>
      (F_continuous h hh _ (trunc_in_l1 h hh M _)).aestronglyMeasurable,?_⟩
    have ht := trunc_norm_tendsto h hh 2 (by norm_num) (by norm_num) _ hP.1
    refine ht.congr fun M => ?_
    have ha := trunc_in_l1 h hh M (inverseF h V)
    have hm := (F_frequency_bound h hh 2 _ ha).1
    have hq := (parseval h hh _ (hm.sub hV)).2
    rw [inverseF_sub h _ _ (F_integrable h hh _ ha) (hV.integrable (by norm_num)),
      inverse_fourier h hh _ ha] at hq
    exact hq
  · intro f V W hV hW
    exact extension_unique h hh (F h) 2 (by norm_num) f V W hV hW

theorem J_isometry_two (hh : 0 < h) (f : Seq) (hf : InSeq h 2 f) :
    seqNorm h 2 (J f) = seqNorm h 2 f := by
  have hA : A 2 = 1 := by norm_num [A_eq_rpow,recip]
  have h1 := (J_operator_bound h hh 2 (by norm_num)).1 f hf
  have h2 := (J_operator_bound h hh 2 (by norm_num)).2 (J f) h1.1
  rw [Jinv_J,hA,one_mul] at h2
  exact le_antisymm (by simpa [hA] using h1.2) h2.2

theorem extension_H_iff_FJ (hh : 0 < h) (q : Exponent) (f : Seq) (V : Spectrum) :
    Extension h (H h) q f V ↔ Extension h (F h) q (J f) V := by
  have he (M : ℕ) : H h (trunc M f) = F h (trunc M (J f)) := by
    rw [trunc_J, hartley_as_fourier_J h hh _ (trunc_in_l1 h hh M f)]
  unfold Extension
  simp_rw [he]

/-- Reduction of the Hartley Plancherel theorem to Fourier Plancherel,
using the independently established norm of J. -/
theorem hartley_plancherel (hh : 0 < h) : Plancherel h (H h) := by
  obtain ⟨hF,hS,hU⟩ := fourier_plancherel h hh
  refine ⟨?_,?_,?_⟩
  · intro f hf
    obtain ⟨V,hV,hn⟩ := hF (J f) (J_mem h 2 f hf)
    exact ⟨V,(extension_H_iff_FJ h hh 2 f V).mpr hV, hn.trans (J_isometry_two h hh f hf)⟩
  · intro V hV
    obtain ⟨f,hf,hE⟩ := hS V hV
    refine ⟨Jinv f,Jinv_mem h 2 f hf, (extension_H_iff_FJ h hh 2 _ _).mpr ?_⟩
    simpa only [J_Jinv] using hE
  · intro f V W hV hW
    exact hU (J f) V W ((extension_H_iff_FJ h hh 2 f V).mp hV)
      ((extension_H_iff_FJ h hh 2 f W).mp hW)

theorem recip_ge_half (p : Exponent) (hp : range12 p) : 1/2 ≤ recip p := by
  have ht : p ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hp.2 (by norm_num))
  have h0 : p ≠ 0 := (zero_lt_one.trans_le hp.1).ne'
  have hpos := ENNReal.toReal_pos h0 ht
  have hle : p.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp.2
  simpa [one_div,recip] using
    (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hpos).mpr hle

/-- Pairing of a finite sequence with an inverse transform. -/
theorem pairing_inverseF (_hh : 0 < h) (a : Seq) (ha : finSupp a) (V : Spectrum)
    (hV : Integrable V (frequencyMeasure h)) :
    pairing h a (inverseF h V) = ∫ y, V y * F h (reflect a) y ∂frequencyMeasure h := by
  have hs (n : ℤ) (hn : n ∉ ha.toFinset) : a n = 0 := by simpa using hn
  have hI (n : ℤ) : Integrable (fun y => V y * Complex.exp (Complex.I * (phase h y n : ℂ)))
      (frequencyMeasure h) := by
    have hC : Continuous (fun y : ℝ => Complex.exp (Complex.I * (phase h y n : ℂ))) := by
      unfold phase; fun_prop
    simpa [mul_comm] using hV.bdd_mul hC.aestronglyMeasurable
      ⟨1, fun y => by simp [Complex.norm_exp, Complex.mul_re]⟩
  have e : (fun y => V y * F h (reflect a) y) = fun y => (h : ℂ) * ∑ n ∈ ha.toFinset,
      a n * (V y * Complex.exp (Complex.I * (phase h y n : ℂ))) := by
    funext y
    rw [F_reflect]
    unfold F
    rw [tsum_eq_sum (s := ha.toFinset) (fun n hn => by rw [hs n hn, zero_mul]),
      mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    have : character (phase h (-y) n) = Complex.exp (Complex.I * (phase h y n : ℂ)) := by
      unfold character; congr 1; simp [phase]
    rw [this]; ring
  rw [e, integral_const_mul, integral_finset_sum _ (fun n _ => (hI n).const_mul _), pairing,
    tsum_eq_sum (s := ha.toFinset) (fun n hn => by rw [hs n hn, zero_mul])]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]; rfl

theorem inverse_fourier_HY (hh : 0 < h) (p q : Exponent) (hp : range12 p)
    (he : conjugate p q) (V : Spectrum) (hV : InFreq h p V) :
    seqNorm h q (inverseF h V) ≤ freqNorm h p V := by
  apply norming h hh p q he (hp.2.trans_lt (by norm_num)).ne
  intro a ha
  have hr := finSupp_reflect a ha
  have hm := (F_frequency_bound h hh q _ (finSupp_l1 h hh _ hr)).1
  rw [pairing_inverseF h hh a ha V (hV.integrable hp.1)]
  letI : ENNReal.HolderConjugate p q := conjugate_holder p q he
  have hH : eLpNorm (V • F h (reflect a)) 1 (frequencyMeasure h) ≤
      eLpNorm V p (frequencyMeasure h) * eLpNorm (F h (reflect a)) q (frequencyMeasure h) :=
    eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hm.1 hV.1
  calc
    _ ≤ ∫⁻ y, ‖V y * F h (reflect a) y‖ₑ ∂frequencyMeasure h := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (V • F h (reflect a)) 1 (frequencyMeasure h) := by
      rw [eLpNorm_one_eq_lintegral_enorm]; rfl
    _ ≤ freqNorm h p V * freqNorm h q (F h (reflect a)) := hH
    _ ≤ freqNorm h p V * seqNorm h p a := by
      gcongr
      exact (fourier_HY_finite h hh p q hp he _ hr).trans_eq (reflect_norm h p a)

/-- Lemma 4.1, inverse Hartley estimate. -/
theorem inverse_hartley_HY (hh : 0 < h) (p q : Exponent) (hp : range12 p)
    (he : conjugate p q) (V : Spectrum) (hV : InFreq h p V) :
    InSeq h q (inverseH h V) ∧
    seqNorm h q (inverseH h V) ≤ twoPower (recip p - 1/2) * freqNorm h p V := by
  have hb := inverse_fourier_HY h hh p q hp he V hV
  have hm : InSeq h q (inverseF h V) := ⟨seq_measurable h _, hb.trans_lt hV.2⟩
  have hJ := (J_operator_bound h hh q he.2.1).2 _ hm
  rw [← inverseH_as_Jinv h V (hV.integrable hp.1)] at hJ
  refine ⟨hJ.1, hJ.2.trans ?_⟩
  have hA : A q = twoPower (recip p - 1/2) := by
    unfold A
    congr 1
    rw [abs_of_nonpos (by linarith [recip_ge_half p hp, he.2.2])]
    linarith [he.2.2]
  rw [hA]
  exact mul_le_mul_left' hb _

/-- Lemma 4.1: forward Hartley estimate follows from the Fourier estimate
and the exact operator bound for J. -/
theorem hartley_HY (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q) :
    HYBound h (H h) p q (twoPower (recip p - 1/2)) := by
  intro f hf
  have hJ := (J_operator_bound h hh p hp.1).1 f hf
  obtain ⟨V,hV,hb⟩ := fourier_HY h hh p q hp he (J f) hJ.1
  refine ⟨V,(extension_H_iff_FJ h hh q f V).mpr hV, ?_⟩
  rw [one_mul] at hb
  refine hb.trans ?_
  simpa only [A,abs_of_nonneg (sub_nonneg.mpr (recip_ge_half p hp))] using hJ.2

theorem extension_agrees_l1 (hh : 0 < h) (T : Seq → Spectrum)
    (hT : T = F h ∨ T = H h) (p q : Exponent) (_hp : range12 p) (_he : conjugate p q)
    (f : Seq) (hf : InSeq h 1 f) (_hfp : InSeq h p f) :
    Extension h T q f (T f) := by
  rcases hT with rfl | rfl
  · exact F_extension_l1 h hh q f hf
  · rw [hartley_as_fourier_J h hh f hf]
    exact (extension_H_iff_FJ h hh q f _).mpr
      (F_extension_l1 h hh q (J f) (J_mem h 1 f hf))

theorem fourier_HY_sharp (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q) :
    ∀ C, HYBound h (F h) p q C → 1 ≤ C := by
  intro C hC
  let d := delta 0
  have hd := delta_mem h hh p hp.1 0
  have hd1 := delta_in_l1 h hh 0
  obtain ⟨V,hV,hb⟩ := hC d hd
  have hE := F_extension_l1 h hh q d hd1
  have hEq := extension_unique h hh (F h) q he.2.1 d V (F h d) hV hE
  have hF : F h d = fun _ => (h : ℂ) := by
    funext y
    unfold d F
    rw [tsum_eq_single 0]
    · simp [delta,phase,character]
    · intro n hn; simp [delta,hn]
  have hmu : frequencyMeasure h ≠ 0 := by
    intro hz
    have hm := frequency_mass h hh
    rw [hz] at hm
    have hpos : 0 < ENNReal.ofReal (1/h) := ENNReal.ofReal_pos.mpr (by positivity)
    exact hpos.ne' (by simpa using hm.symm)
  have hn : freqNorm h q (F h d) = seqNorm h p d := by
    rw [hF,freqNorm,eLpNorm_const _ (zero_lt_one.trans_le he.2.1).ne' hmu,
      frequency_mass h hh, one_div, ← ofReal_norm_eq_enorm, Complex.norm_real,
      Real.norm_of_nonneg hh.le, delta_norm h hh p hp.1,
      ENNReal.ofReal_inv_of_pos hh, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    have hh0 : ENNReal.ofReal h ≠ 0 := by simp [hh]
    nth_rewrite 1 [← ENNReal.rpow_one (ENNReal.ofReal h)]
    rw [← ENNReal.rpow_add _ _ hh0 ENNReal.ofReal_ne_top]
    congr 1
    have := he.2.2
    simp only [recip, one_div] at this ⊢
    linarith
  rw [show freqNorm h q V = freqNorm h q (F h d) from eLpNorm_congr_ae hEq, hn] at hb
  have hd0 : seqNorm h p d ≠ 0 := by
    rw [delta_norm h hh p hp.1]; simp [ENNReal.rpow_eq_zero_iff,hh]
  exact (ENNReal.mul_le_mul_right hd0 hd.2.ne).mp (by simpa only [one_mul] using hb)

theorem hartley_HY_sharp_endpoint (hh : 0 < h) (p q : Exponent)
    (hp : p = 1 ∨ p = 2) (he : conjugate p q) :
    ∀ C, HYBound h (H h) p q C → twoPower (recip p - 1/2) ≤ C := by
  intro C hC
  rcases hp with rfl | rfl
  · have hq : q = ⊤ := conj_one q he
    subst q
    let d := delta 1
    have hd : InSeq h 1 d := delta_in_l1 h hh 1
    obtain ⟨V,hV,hbound⟩ := hC d hd
    have hE := extension_agrees_l1 h hh (H h) (Or.inr rfl) 1 ⊤
      (by constructor <;> norm_num) he d hd hd
    have hEq := extension_unique h hh (H h) ⊤ (by simp) d V (H h d) hV hE
    have hn : seqNorm h 1 d = ENNReal.ofReal h := by
      rw [delta_norm h hh 1 (by norm_num)]
      norm_num [recip]
    rw [show freqNorm h ⊤ V = freqNorm h ⊤ (H h d) from eLpNorm_congr_ae hEq,hn] at hbound
    have hH (y : ℝ) : H h d y = (h : ℂ) * cas (h*y) := by
      unfold d H
      rw [tsum_eq_single 1]
      · simp [delta,phase]
      · intro n hn; simp [delta,hn]
    let M := (freqNorm h ⊤ (H h d)).toReal
    have hM : freqNorm h ⊤ (H h d) ≠ ⊤ := hE.1.2.ne
    have hae : ∀ᵐ y ∂frequencyMeasure h, ‖H h d y‖ ≤ M := by
      have hb := enorm_ae_le_eLpNormEssSup (H h d) (frequencyMeasure h)
      filter_upwards [hb] with y hy
      rw [← freq_norm_infty] at hy
      exact (ENNReal.toReal_mono hM hy).trans_eq (by rfl)
    have haev : ∀ᵐ y ∂volume.restrict (band h), ‖H h d y‖ ≤ M :=
      (Measure.ae_smul_measure_iff (by positivity :
        ENNReal.ofReal (1/(2*Real.pi)) ≠ 0)).mp hae
    have hI : Ioo (-Real.pi/h) (Real.pi/h) ⊆ band h := Ioo_subset_Icc_self
    have haev' := ae_restrict_of_ae_restrict_of_subset hI haev
    have hcont : Continuous (fun y => ‖H h d y‖) := by
      simp_rw [hH]
      unfold cas
      fun_prop
    have hmax : EqOn (fun y => max (‖H h d y‖) M) (fun _ => M)
        (Ioo (-Real.pi/h) (Real.pi/h)) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq
        (haev'.mono fun y hy => max_eq_right hy) isOpen_Ioo
        (hcont.max continuous_const).continuousOn continuous_const.continuousOn
    let y := Real.pi/(4*h)
    have hy : y ∈ Ioo (-Real.pi/h) (Real.pi/h) := by
      have hpos : 0 < Real.pi/(4*h) := by positivity
      refine ⟨(div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hh).trans hpos, ?_⟩
      dsimp only [y]
      rw [div_lt_div_iff₀ (by positivity) hh]
      nlinarith [Real.pi_pos, mul_pos Real.pi_pos hh]
    have hyb : ‖H h d y‖ ≤ M := max_eq_right_iff.mp (hmax hy)
    rw [hH,show h*y = Real.pi/4 by dsimp [y]; field_simp [hh.ne']; ring,
      cas,Real.cos_pi_div_four,Real.sin_pi_div_four,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_of_nonneg hh.le,Real.norm_of_nonneg (by positivity)] at hyb
    have hlow := ENNReal.ofReal_le_ofReal hyb
    rw [ENNReal.ofReal_toReal hM,ENNReal.ofReal_mul hh.le,
      show Real.sqrt 2 / 2 + Real.sqrt 2 / 2 = Real.sqrt 2 by ring] at hlow
    have hb := hlow.trans hbound
    rw [mul_comm (ENNReal.ofReal h)] at hb
    have hh0 : ENNReal.ofReal h ≠ 0 := by simp [hh]
    have hb' := (ENNReal.mul_le_mul_right hh0 ENNReal.ofReal_ne_top).mp hb
    have e : twoPower (recip 1 - 1/2) = ENNReal.ofReal (Real.sqrt 2) := by
      unfold twoPower
      rw [Real.sqrt_eq_rpow, show recip 1 - 1/2 = 1/2 by norm_num [recip]]
      rfl
    rw [e]; exact hb'
  · have hF : HYBound h (F h) 2 q C := by
      intro f hf
      obtain ⟨V,hV,hb⟩ := hC (Jinv f) (Jinv_mem h 2 f hf)
      have hE := (extension_H_iff_FJ h hh q (Jinv f) V).mp hV
      rw [J_Jinv] at hE
      have hn := J_isometry_two h hh (Jinv f) (Jinv_mem h 2 f hf)
      rw [J_Jinv] at hn
      rw [← hn] at hb
      exact ⟨V,hE,hb⟩
    simpa [twoPower,recip] using fourier_HY_sharp h hh 2 q
      (by constructor <;> norm_num) he C hF

theorem inverseH_sub (V W : Spectrum) (hV : Integrable V (frequencyMeasure h))
    (hW : Integrable W (frequencyMeasure h)) :
    inverseH h (V - W) = inverseH h V - inverseH h W := by
  rw [inverseH_as_Jinv h _ (hV.sub hW), inverseH_as_Jinv h _ hV, inverseH_as_Jinv h _ hW,
    inverseF_sub h V W hV hW]
  funext n
  simp only [Jinv, evenPart, oddPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem eq_of_norm_zero (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (f g : Seq)
    (hz : seqNorm h p (f-g) = 0) : f = g := by
  have hne : ENNReal.ofReal h ≠ 0 := by simp [hh]
  have he := (eLpNorm_eq_zero_iff (seq_measurable h _) (zero_lt_one.trans_le hp).ne').mp hz
  funext n
  have := (Measure.ae_count_iff.mp ((Measure.ae_smul_measure_iff hne).mp he)) n
  exact sub_eq_zero.mp this

/-- Proposition 4.2: equality in the sequence space. -/
theorem extended_factorization (hh : 0 < h) (p q r p' q' r' : Exponent)
    (hp : range12 p) (hq : range12 q) (hr : range12 r)
    (hpc : conjugate p p') (hqc : conjugate q q') (hrc : conjugate r r')
    (he : recip p' + recip q' = recip r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g)
    (V W : Spectrum) (hV : FExt h p' f V) (hW : HExt h q' g W) :
    InFreq h r (V * W) ∧ InSeq h r' (star h f g) ∧
    star h f g = inverseH h (V * W) := by
  have hp0 := (zero_lt_one.trans_le hpc.2.1).ne'
  have hq0 := (zero_lt_one.trans_le hqc.2.1).ne'
  have hr0 := (zero_lt_one.trans_le hr.1).ne'
  letI : ENNReal.HolderTriple p' q' r := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [hp0,hq0]) (by simp [hr0])).mp
    rw [ENNReal.toReal_add (by simp [hp0]) (by simp [hq0]),
      ← recip_toReal_inv, ← recip_toReal_inv, ← recip_toReal_inv]
    exact he
  have hprod : InFreq h r (V*W) := MemLp.mul (p := p') (q := q') (r := r) hW.1 hV.1
  have hy : youngExponents p q r' := ⟨hp.1,hq.1,hrc.2.1,by
    have h1 := hpc.2.2
    have h2 := hqc.2.2
    have h3 := hrc.2.2
    linarith⟩
  refine ⟨hprod,(improved_young h hh p q r' hy f g hf hg).2.1,?_⟩
  have hrc1 := hrc.2.1
  have hP1 : p ≠ ⊤ := (hp.2.trans_lt (by norm_num)).ne
  have hQ1 : q ≠ ⊤ := (hq.2.trans_lt (by norm_num)).ne
  let a : ℕ → Seq := fun M => trunc M f
  let b : ℕ → Seq := fun M => trunc M g
  have ha (M : ℕ) : InSeq h p (a M) := trunc_mem h p f hf M
  have hb (M : ℕ) : InSeq h q (b M) := trunc_mem h q g hg M
  have ha1 (M : ℕ) : InSeq h 1 (a M) := trunc_in_l1 h hh M f
  have hb1 (M : ℕ) : InSeq h 1 (b M) := trunc_in_l1 h hh M g
  have hta := trunc_norm_tendsto h hh p hp.1 hP1 f hf
  have htb := trunc_norm_tendsto h hh q hq.1 hQ1 g hg
  have hbn (M : ℕ) : seqNorm h q (b M) ≤ seqNorm h q g := eLpNorm_mono fun n => by
    by_cases hn : n.natAbs ≤ M <;> simp [b,trunc,hn]
  have hFm (M : ℕ) : InFreq h p' (F h (a M)) := (F_frequency_bound h hh p' _ (ha1 M)).1
  have hHm (M : ℕ) : InFreq h q' (H h (b M)) := by
    rw [hartley_as_fourier_J h hh _ (hb1 M)]
    exact (F_frequency_bound h hh q' _ (J_mem h 1 _ (hb1 M))).1
  let c : ℝ≥0∞ := A r' * A q
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- sequence side
  have hS : Tendsto (fun M => seqNorm h r' (star h (a M) (b M) - star h f g)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun M => c * seqNorm h p (a M - f) * seqNorm h q g +
        c * seqNorm h p f * seqNorm h q (b M - g)) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.mul_const (b := seqNorm h q g)
        (ENNReal.Tendsto.const_mul (a := c) hta (Or.inr hc)) (Or.inr hg.2.ne)
      have h2 := ENNReal.Tendsto.const_mul (a := c * seqNorm h p f) htb
        (Or.inr (ENNReal.mul_ne_top hc hf.2.ne))
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun M => ?_
    have e1 := (star_bilinear h hh p q r' hy (a M) f (b M) (b M) (ha M) hf (hb M) (hb M) 1 (-1)).1
    have e2 := (star_bilinear h hh p q r' hy f f (b M) g hf hf (hb M) hg 1 (-1)).2
    simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at e1 e2
    have e : star h (a M) (b M) - star h f g = star h (a M - f) (b M) + star h f (b M - g) := by
      rw [e1,e2]; abel
    dsimp only
    rw [e]
    have i1 := (improved_young h hh p q r' hy _ _ ((ha M).sub hf) (hb M)).2.2
    have i2 := (improved_young h hh p q r' hy _ _ hf ((hb M).sub hg)).2.2
    refine (eLpNorm_add_le (seq_measurable h _) (seq_measurable h _) hrc1).trans
      (add_le_add (i1.trans ?_) i2)
    exact mul_le_mul_left' (hbn M) _
  -- frequency side
  have hprodb (X Y : Spectrum) (hX : InFreq h p' X) (hY : InFreq h q' Y) :
      InFreq h r (X*Y) ∧ freqNorm h r (X*Y) ≤ freqNorm h p' X * freqNorm h q' Y :=
    ⟨MemLp.mul (p := p') (q := q') (r := r) hY hX,
      eLpNorm_smul_le_mul_eLpNorm (p := p') (q := q') (r := r) (f := Y) (φ := X) hY.1 hX.1⟩
  have hG : Tendsto (fun M => freqNorm h r (F h (a M) * H h (b M) - V*W)) atTop (𝓝 0) := by
    have hV0 := hV.2.2
    have hW0 := hW.2.2
    have hlim : Tendsto (fun M => freqNorm h p' (F h (a M) - V) *
          (freqNorm h q' (H h (b M) - W) + freqNorm h q' W) +
        freqNorm h p' V * freqNorm h q' (H h (b M) - W)) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.mul hV0 (Or.inr (by simpa using hW.1.2.ne))
        (hW0.add_const (freqNorm h q' W)) (Or.inr ENNReal.zero_ne_top)
      have h2 := ENNReal.Tendsto.const_mul (a := freqNorm h p' V) hW0 (Or.inr hV.1.2.ne)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun M => ?_
    have e : F h (a M) * H h (b M) - V*W =
        (F h (a M) - V) * H h (b M) + V * (H h (b M) - W) := by ring
    dsimp only
    rw [e]
    have j1 := hprodb _ _ ((hFm M).sub hV.1) (hHm M)
    have j2 := hprodb _ _ hV.1 ((hHm M).sub hW.1)
    refine (eLpNorm_add_le j1.1.1 j2.1.1 hr.1).trans (add_le_add (j1.2.trans ?_) j2.2)
    apply mul_le_mul_left'
    have e' : H h (b M) = (H h (b M) - W) + W := by abel
    calc
      freqNorm h q' (H h (b M)) = freqNorm h q' ((H h (b M) - W) + W) := by rw [← e']
      _ ≤ _ := eLpNorm_add_le ((hHm M).1.sub hW.1.1) hW.1.1 hqc.2.1
  have hT : Tendsto (fun M => seqNorm h r' (star h (a M) (b M) - inverseH h (V*W)))
      atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul (a := twoPower (recip r - 1/2)) hG
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun M => ?_
    have hm := (hprodb _ _ (hFm M) (hHm M)).1
    dsimp only
    rw [convolution_inversion h hh _ _ (ha1 M) (hb1 M),
      ← inverseH_sub h _ _ (hm.integrable hr.1) (hprod.integrable hr.1)]
    exact (inverse_hartley_HY h hh r r' hr hrc _ (hm.sub hprod)).2
  apply eq_of_norm_zero h hh r' hrc1
  apply le_antisymm _ bot_le
  have hsum := hT.add hS
  rw [add_zero] at hsum
  refine ge_of_tendsto' hsum fun M => ?_
  have e : star h f g - inverseH h (V*W) =
      (star h (a M) (b M) - inverseH h (V*W)) - (star h (a M) (b M) - star h f g) := by abel
  rw [e]
  exact eLpNorm_sub_le (seq_measurable h _) (seq_measurable h _) hrc1

/-- Theorem 4.3: exponent-dependent constant, not claimed sharp for all triples. -/
theorem convolution_HY (hh : 0 < h) (p q r p' q' r' : Exponent)
    (hp : range12 p) (hq : range12 q) (hr : range12 r)
    (hpc : conjugate p p') (hqc : conjugate q q') (hrc : conjugate r r')
    (he : recip p' + recip q' = recip r) :
    convolutionBound h p q r' (twoPower (1 - recip p)) := by
  have he' : youngExponents p q r' := ⟨hp.1,hq.1,hrc.2.1,by
    have h1 := hpc.2.2
    have h2 := hqc.2.2
    have h3 := hrc.2.2
    linarith⟩
  have hrec (v : Exponent) (hv : range12 v) : 1/2 ≤ recip v := by
    have hvt : v ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hv.2 (by norm_num))
    have hv0 : v ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hv.1)
    have hv' := ENNReal.toReal_pos hv0 hvt
    have hb : v.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hv.2
    simpa [one_div,recip] using
        (show (2 : ℝ)⁻¹ ≤ v.toReal⁻¹ from (inv_le_inv₀ (by norm_num) hv').mpr hb)
  have hq' : 0 ≤ recip q-1/2 := sub_nonneg.mpr (hrec q hq)
  have hr' : recip r'-1/2 ≤ 0 := by
    have h3 := hrc.2.2
    have hb := hrec r hr
    linarith
  have hC : A r' * A q = twoPower (1-recip p) := by
    rw [A_eq_rpow,A_eq_rpow,abs_of_nonpos hr',abs_of_nonneg hq',
      ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    unfold twoPower
    change (2 : ℝ≥0∞) ^ (_+_) = ENNReal.ofReal ((2 : ℝ) ^ (1-recip p))
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
    congr 1
    have h1 := he'.2.2.2
    linarith
  rw [← hC]
  exact improved_young h hh p q r' he'

theorem HY_sharp_at_122 (hh : 0 < h) : bestConstant h 1 2 2 1 := by
  have he : youngExponents 1 2 2 := by norm_num [youngExponents,recip]
  have hA : A 2 = 1 := by norm_num [A_eq_rpow,recip]
  constructor
  · simpa only [hA,mul_one] using improved_young h hh 1 2 2 he
  · intro D hD
    have hI : identitySeq h = (h : ℂ)⁻¹ • delta 0 := by
      funext n; rfl
    have hn : seqNorm h 1 (identitySeq h) = 1 := by
      rw [hI,seqNorm,eLpNorm_const_smul, ← ofReal_norm_eq_enorm,norm_inv,
        Complex.norm_real,Real.norm_of_nonneg hh.le]
      change ENNReal.ofReal h⁻¹ * seqNorm h 1 (delta 0) = _
      rw [delta_norm h hh 1 (by norm_num),show recip 1 = 1 by norm_num [recip],
        ENNReal.rpow_one,ENNReal.ofReal_inv_of_pos hh,
            ENNReal.inv_mul_cancel (by simp [hh]) ENNReal.ofReal_ne_top]
    have hd := delta_mem h hh 2 (by norm_num) 1
    have hb := (hD (identitySeq h) (delta 1) (identity_in_l1 h hh) hd).2.2
    rw [left_identity h hh,hn,mul_one] at hb
    have hz : seqNorm h 2 (delta 1) ≠ 0 := by rw [delta_norm h hh 2 (by norm_num)]; simp
        [hh,ENNReal.rpow_eq_zero_iff]
    apply (ENNReal.mul_le_mul_right hz hd.2.ne).mp
    simpa using hb

/-- The continuous extensions of the Fourier and Hartley transforms are linear. -/
theorem extension_linear (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q) (f g : Seq) (V W : Spectrum)
    (a b : ℂ) :
    (Extension h (F h) q f V → Extension h (F h) q g W →
      Extension h (F h) q (a • f + b • g) (a • V + b • W)) ∧
    (Extension h (H h) q f V → Extension h (H h) q g W →
      Extension h (H h) q (a • f + b • g) (a • V + b • W)) := by
  have key (f g : Seq) (hV : Extension h (F h) q f V) (hW : Extension h (F h) q g W) :
      Extension h (F h) q (a • f + b • g) (a • V + b • W) := by
    have et (M : ℕ) : trunc M (a • f + b • g) = a • trunc M f + b • trunc M g := by
      funext n; by_cases hn : n.natAbs ≤ M <;> simp [trunc,hn]
    have eF (M : ℕ) : F h (trunc M (a • f + b • g)) = a • F h (trunc M f) + b • F h (trunc M g) :=
        by
      rw [et, F_linear h hh _ _ (trunc_in_l1 h hh M f) (trunc_in_l1 h hh M g)]
    refine ⟨(hV.1.const_smul a).add (hW.1.const_smul b), fun M => by
      rw [eF]; exact ((hV.2.1 M).const_smul a).add ((hW.2.1 M).const_smul b), ?_⟩
    have hl := (ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) hV.2.2 (Or.inr (by simp))).add
      (ENNReal.Tendsto.const_mul (a := ‖b‖ₑ) hW.2.2 (Or.inr (by simp)))
    simp only [mul_zero, add_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
      fun M => ?_
    have e : F h (trunc M (a • f + b • g)) - (a • V + b • W) =
        a • (F h (trunc M f) - V) + b • (F h (trunc M g) - W) := by
      rw [eF]; simp only [smul_sub]; abel
    dsimp only
    rw [e]
    refine (eLpNorm_add_le (((hV.2.1 M).sub hV.1.1).const_smul a)
      (((hW.2.1 M).sub hW.1.1).const_smul b) hq).trans_eq ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul]; rfl
  refine ⟨key f g, fun hV hW => ?_⟩
  rw [extension_H_iff_FJ h hh] at hV hW ⊢
  have eJ : J (a • f + b • g) = a • J f + b • J g := by
    funext n
    simp only [J, evenPart, oddPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [eJ]
  exact key _ _ hV hW

/-- Theorem 4.3 by the manuscript's own route: Hölder and Hausdorff–Young on the
transform side, then the inverse Hartley estimate and the extended factorization. -/
theorem convolution_HY_via_transforms (hh : 0 < h) (p q r p' q' r' : Exponent)
    (hp : range12 p) (hq : range12 q) (hr : range12 r)
    (hpc : conjugate p p') (hqc : conjugate q q') (hrc : conjugate r r')
    (he : recip p' + recip q' = recip r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) :
    ∃ V W, FExt h p' f V ∧ HExt h q' g W ∧
      freqNorm h r (V*W) ≤ twoPower (recip q - 1/2) * seqNorm h p f * seqNorm h q g ∧
      seqNorm h r' (star h f g) ≤ twoPower (1 - recip p) * seqNorm h p f * seqNorm h q g := by
  obtain ⟨V,hV,hVn⟩ := fourier_HY h hh p p' hp hpc f hf
  obtain ⟨W,hW,hWn⟩ := hartley_HY h hh q q' hq hqc g hg
  obtain ⟨hprod,_,hE⟩ := extended_factorization h hh p q r p' q' r' hp hq hr hpc hqc hrc he
    f g hf hg V W hV hW
  have hp0 := (zero_lt_one.trans_le hpc.2.1).ne'
  have hq0 := (zero_lt_one.trans_le hqc.2.1).ne'
  have hr0 := (zero_lt_one.trans_le hr.1).ne'
  letI : ENNReal.HolderTriple p' q' r := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [hp0,hq0]) (by simp [hr0])).mp
    rw [ENNReal.toReal_add (by simp [hp0]) (by simp [hq0]),
      ← recip_toReal_inv, ← recip_toReal_inv, ← recip_toReal_inv]
    exact he
  have hH : freqNorm h r (V*W) ≤ freqNorm h p' V * freqNorm h q' W :=
    eLpNorm_smul_le_mul_eLpNorm (p := p') (q := q') (r := r) (f := W) (φ := V) hW.1.1 hV.1.1
  rw [one_mul] at hVn
  have hb : freqNorm h r (V*W) ≤ twoPower (recip q - 1/2) * seqNorm h p f * seqNorm h q g :=
    hH.trans ((mul_le_mul' hVn hWn).trans_eq (by ring))
  refine ⟨V,W,hV,hW,hb,?_⟩
  rw [hE]
  refine ((inverse_hartley_HY h hh r r' hr hrc _ hprod).2.trans (mul_le_mul_left' hb _)).trans_eq ?_
  have hc : twoPower (recip r - 1/2) * twoPower (recip q - 1/2) = twoPower (1 - recip p) := by
    rw [twoPower_eq, twoPower_eq, twoPower_eq, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    congr 1
    linarith [hpc.2.2, hqc.2.2]
  rw [← hc]; ring

/-- Remark 5: the constant improves the uniform constant √2 when p<2. -/
theorem HY_constant_improves (p : Exponent) (hp1 : 1 ≤ p) (hp2 : p < 2) :
    twoPower (1 - recip p) < ENNReal.ofReal (Real.sqrt 2) := by
  have hpt : p ≠ ⊤ := (hp2.trans (by norm_num)).ne
  have hP := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  have h2 : p.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hpt (by norm_num)).mpr hp2
  have hr : 1/2 < recip p := by
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hP).mpr h2
  rw [Real.sqrt_eq_rpow]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))

end

end HFLean
