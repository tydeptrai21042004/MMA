/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Fourier.Transforms
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Parseval's identity on the frequency band

Transported from mathlib's Fourier basis of `L²(AddCircle T)`.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

theorem band_lt (hh : 0 < h) : -Real.pi/h < Real.pi/h :=
  div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hh

/-- Match the normalized interval coefficients used by mathlib to the
normalization of the manuscript's inverse transform. -/
theorem inverseF_eq_circleCoeff (hh : 0 < h) (V : Spectrum) (n : ℤ) :
    inverseF h V n = ((h : ℂ)⁻¹) * fourierCoeffOn (band_lt h hh) V (-n) := by
  have hab := band_lt h hh
  rw [fourierCoeffOn_eq_integral]
  simp only [inverseF, frequencyMeasure, integral_smul_measure, band,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab.le]
  have he : (fun y : ℝ => fourier (-(-n))
      (y : AddCircle (Real.pi/h - -Real.pi/h)) • V y) =
    fun y => V y * Complex.exp (Complex.I * (phase h y n : ℂ)) := by
    funext y
    rw [fourier_coe_apply]
    simp only [smul_eq_mul, neg_neg]
    rw [mul_comm]
    congr 2
    unfold phase
    push_cast
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    rw [show (Real.pi : ℂ)/h - -Real.pi/h = 2*Real.pi/h by ring]
    field_simp
    ring
  rw [he]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*Real.pi))]
  simp only [Complex.real_smul]
  push_cast
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [show (Real.pi : ℂ)/h - -Real.pi/h = 2*Real.pi/h by ring, ← mul_assoc]
  congr 1
  field_simp

theorem circle_parseval {T : ℝ} [hT : Fact (0 < T)] (G : AddCircle T → ℂ)
    (hG : MemLp G 2 AddCircle.haarAddCircle) :
    ∑' n : ℤ, ‖fourierCoeff G n‖ₑ ^ (2 : ℝ) =
      ∫⁻ t, ‖G t‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle := by
  let g := hG.toLp G
  have hc (n : ℤ) : fourierBasis.repr g n = fourierCoeff G n := by
    rw [fourierBasis_repr]
    unfold fourierCoeff
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with t ht
    rw [ht]
  have hs := lp.hasSum_norm (p := 2) (by norm_num) (fourierBasis.repr g)
  simp only [hc, LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat] at hs
  have hn : ‖g‖ₑ ^ (2 : ℝ) = ∫⁻ t, ‖G t‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle := by
    rw [Lp.enorm_toLp, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
      ← ENNReal.rpow_mul]
    norm_num
  rw [← hn, ← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  apply tsum_congr
  intro n
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]

theorem inverseF_congr (V W : Spectrum) (he : V =ᵐ[frequencyMeasure h] W) :
    inverseF h V = inverseF h W := by
  funext n
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

theorem lintegral_frequency (V : ℝ → ℝ≥0∞) :
    ∫⁻ y, V y ∂frequencyMeasure h = ENNReal.ofReal (1/(2*Real.pi)) *
      ∫⁻ y in Ioc (-Real.pi/h) (Real.pi/h), V y := by
  rw [frequencyMeasure, lintegral_smul_measure, band, ← restrict_Ioc_eq_restrict_Icc, smul_eq_mul]

theorem parseval_power (hh : 0 < h) (V : Spectrum) (hV : InFreq h 2 V) :
    ENNReal.ofReal h * ∑' n : ℤ, ‖inverseF h V n‖ₑ ^ (2 : ℝ) =
      ∫⁻ y, ‖V y‖ₑ ^ (2 : ℝ) ∂frequencyMeasure h := by
  -- a genuinely measurable representative
  let W : Spectrum := hV.1.mk V
  have hWm : Measurable W := hV.1.stronglyMeasurable_mk.measurable
  have hVW : V =ᵐ[frequencyMeasure h] W := hV.1.ae_eq_mk
  have hW : InFreq h 2 W := (memLp_congr_ae hVW).mp hV
  rw [inverseF_congr h V W hVW, lintegral_congr_ae
    (show (fun y => ‖V y‖ₑ ^ (2 : ℝ)) =ᵐ[frequencyMeasure h] fun y => ‖W y‖ₑ ^ (2 : ℝ) by
      filter_upwards [hVW] with y hy; rw [hy])]
  have hab := band_lt h hh
  let a : ℝ := -Real.pi/h
  let T : ℝ := Real.pi/h - -Real.pi/h
  have hTp : 0 < T := sub_pos.mpr hab
  haveI hT : Fact (0 < T) := ⟨hTp⟩
  have haT : a + T = Real.pi/h := by dsimp [a,T]; ring
  have hTval : T = 2*Real.pi/h := by dsimp [T]; ring
  let G : AddCircle T → ℂ := AddCircle.liftIoc T a W
  have hGm : Measurable G :=
    (hWm.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIoc T a).measurable
  have hvol : ∫⁻ t : AddCircle T, ‖G t‖ₑ ^ (2 : ℝ) =
      ∫⁻ y in Ioc a (a+T), ‖W y‖ₑ ^ (2 : ℝ) := by
    rw [← (AddCircle.measurePreserving_mk T a).lintegral_comp (hGm.enorm.pow_const _)]
    apply setLIntegral_congr_fun measurableSet_Ioc
    apply ae_of_all
    intro y hy
    simp only [G]
    rw [AddCircle.liftIoc_coe_apply hy]
  have hhaar : ENNReal.ofReal T * ∫⁻ t, ‖G t‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle =
      ∫⁻ y in Ioc a (a+T), ‖W y‖ₑ ^ (2 : ℝ) := by
    rw [← hvol, AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul]
  have hfreq := lintegral_frequency h (fun y => ‖W y‖ₑ ^ (2 : ℝ))
  rw [← haT] at hfreq
  change _ = _ * ∫⁻ y in Ioc a (a+T), ‖W y‖ₑ ^ (2 : ℝ) at hfreq
  have hfin : ∫⁻ y, ‖W y‖ₑ ^ (2 : ℝ) ∂frequencyMeasure h < ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hW.2
    simpa using this
  have hT0 : ENNReal.ofReal T ≠ 0 := by simp [hTp]
  have hc0 : ENNReal.ofReal (1/(2*Real.pi)) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hGfin : ∫⁻ t, ‖G t‖ₑ ^ (2 : ℝ) ∂AddCircle.haarAddCircle < ⊤ := by
    by_contra! hbad
    rw [top_le_iff] at hbad
    rw [hbad, ENNReal.mul_top hT0] at hhaar
    rw [hfreq, ← hhaar, ENNReal.mul_top hc0] at hfin
    exact lt_irrefl _ hfin
  have hG : MemLp G 2 AddCircle.haarAddCircle := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simpa using hGfin.ne)
  have hP := circle_parseval G hG
  have hcoef (n : ℤ) : inverseF h W n = (h : ℂ)⁻¹ * fourierCoeff G (-n) :=
    inverseF_eq_circleCoeff h hh W n
  have hne : ‖(h : ℂ)⁻¹‖ₑ = ENNReal.ofReal h⁻¹ := by
    rw [← ofReal_norm_eq_enorm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh.le]
  simp_rw [hcoef, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hneg : ∑' n : ℤ, ‖fourierCoeff G (-n)‖ₑ ^ (2 : ℝ) = ∑' n : ℤ,
      ‖fourierCoeff G n‖ₑ ^ (2 : ℝ) :=
    (Equiv.neg ℤ).tsum_eq (fun n => ‖fourierCoeff G n‖ₑ ^ (2 : ℝ))
  rw [ENNReal.tsum_mul_left, hneg, hP,
    hfreq, ← hhaar, ← mul_assoc, ← mul_assoc, hne, ENNReal.ofReal_rpow_of_nonneg
      (inv_nonneg.mpr hh.le) (by norm_num), ← ENNReal.ofReal_mul hh.le,
      ← ENNReal.ofReal_mul (by positivity)]
  have hcst : h * h⁻¹ ^ (2 : ℝ) = 1/(2*Real.pi) * T := by
    rw [hTval, Real.rpow_two]
    field_simp
    ring
  rw [hcst]

/-- Parseval's identity for the inverse transform. -/
theorem parseval (hh : 0 < h) (V : Spectrum) (hV : InFreq h 2 V) :
    InSeq h 2 (inverseF h V) ∧ seqNorm h 2 (inverseF h V) = freqNorm h 2 V := by
  have hP := parseval_power h hh V hV
  have hn : seqNorm h 2 (inverseF h V) = freqNorm h 2 V := by
    rw [seqNorm, freqNorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), latticeMeasure,
      lintegral_smul_measure, lintegral_count, smul_eq_mul]
    simp only [ENNReal.toReal_ofNat]
    rw [hP]
  exact ⟨⟨seq_measurable h _, by
    change seqNorm h 2 _ < ⊤
    rw [hn]; exact hV.2⟩, hn⟩

/-- Uniqueness theorem for square-integrable spectra. -/
theorem ae_zero_of_inverseF_zero (hh : 0 < h) (V : Spectrum) (hV : InFreq h 2 V)
    (hz : inverseF h V = 0) : V =ᵐ[frequencyMeasure h] 0 := by
  have hn := (parseval h hh V hV).2
  rw [hz] at hn
  have h0 : freqNorm h 2 V = 0 := by rw [← hn]; simp [seqNorm]
  exact (eLpNorm_eq_zero_iff hV.1 (by norm_num)).mp h0

theorem inverseF_sub (V W : Spectrum) (hV : Integrable V (frequencyMeasure h))
    (hW : Integrable W (frequencyMeasure h)) :
    inverseF h (V - W) = inverseF h V - inverseF h W := by
  have hC (n : ℤ) : Continuous (fun y : ℝ => Complex.exp (Complex.I * (phase h y n : ℂ))) := by
    unfold phase; fun_prop
  have hI (U : Spectrum) (hU : Integrable U (frequencyMeasure h)) (n : ℤ) :
      Integrable (fun y => U y * Complex.exp (Complex.I * (phase h y n : ℂ)))
        (frequencyMeasure h) := by
    simpa [mul_comm] using hU.bdd_mul (hC n).aestronglyMeasurable
      ⟨1, fun y => by simp [Complex.norm_exp, Complex.mul_re]⟩
  funext n
  simp only [inverseF, Pi.sub_apply, sub_mul]
  exact integral_sub (hI V hV n) (hI W hW n)

end

end HFLean
