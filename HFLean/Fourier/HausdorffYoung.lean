/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Fourier.Extension

/-!
# Plancherel and Hausdorff-Young theorems

Proposition 2.1, Lemma 4.1, Proposition 4.2 and Theorem 4.3. The estimates of Lemma 4.1 are obtained
from the Riesz-Thorin theorem, applied to `F`, `H` and `H⁻¹` between the exponents `1` and `2`.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

instance frequency_finite : IsFiniteMeasure (frequencyMeasure h) := by
  refine ⟨?_⟩
  rw [frequencyMeasure, Measure.smul_apply, Measure.restrict_apply_univ, band, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem fourier_two (hh : 0 < h) (a : Seq) (ha : InSeq h 1 a) :
    freqNorm h 2 (F h a) = seqNorm h 2 a := by
  have := (parseval h hh (F h a) (F_frequency_bound h hh 2 a ha).1).2
  rw [inverse_fourier h hh a ha] at this
  exact this.symm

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

theorem recip_ge_half (p : Exponent) (hp : range12 p) : 1/2 ≤ recip p := by
  have ht : p ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hp.2 (by norm_num))
  have h0 : p ≠ 0 := (zero_lt_one.trans_le hp.1).ne'
  have hpos := ENNReal.toReal_pos h0 ht
  have hle : p.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp.2
  simpa [one_div,recip] using
    (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hpos).mpr hle

/-- The interpolation parameter `θ = 2 - 2/p` between the exponents `1` and `2`. -/
theorem theta_range (p : Exponent) (hp : range12 p) :
    0 ≤ 2 - 2 * recip p ∧ 2 - 2 * recip p ≤ 1 := by
  have h1 := recip_ge_half p hp
  have h2 := recip_le_one p hp.1
  constructor <;> linarith

/-- Riesz-Thorin interpolation between an `L¹ → L^∞` and an `L² → L²` bound. -/
theorem interpolate_one_two {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (T : (X → ℂ) → Y → ℂ) (hT : SimpleLinear μ T)
    (p q : Exponent) (hp : range12 p) (he : conjugate p q) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hm : ∀ a, SimpleFin μ a → AEStronglyMeasurable (T a) ν)
    (h₁ : ∀ a, SimpleFin μ a → eLpNorm (T a) ⊤ ν ≤ M * eLpNorm a 1 μ)
    (h₂ : ∀ a, SimpleFin μ a → eLpNorm (T a) 2 ν ≤ eLpNorm a 2 μ)
    (a : X → ℂ) (ha : SimpleFin μ a) :
    eLpNorm (T a) q ν ≤ M ^ (2 * recip p - 1) * eLpNorm a p μ := by
  have r1 : recip 1 = 1 := by norm_num [recip]
  have r2 : recip 2 = 1/2 := by norm_num [recip]
  have r3 : recip ⊤ = 0 := by simp [recip]
  by_cases hp1 : p = 1
  · subst hp1
    rw [conj_one q he, r1, show (2 : ℝ) * 1 - 1 = 1 by norm_num, ENNReal.rpow_one]
    exact h₁ a ha
  have hpt : p ≠ ⊤ := (hp.2.trans_lt (by norm_num)).ne
  have hqt : q ≠ ⊤ := by
    intro hq
    have h0 := he.2.2
    rw [hq, r3, add_zero] at h0
    have h1 : p.toReal = 1 := inv_eq_one.mp h0
    exact hp1 ((ENNReal.toReal_eq_one_iff p).mp h1)
  obtain ⟨hθ0, hθ1⟩ := theta_range p hp
  have := riesz_thorin T hT 1 2 ⊤ 2 p q le_rfl (by norm_num) le_top (by norm_num) hp.1 hpt
    he.2.1 hqt (2 - 2 * recip p) hθ0 hθ1 (by rw [r1, r2]; ring)
    (by rw [r2, r3]; linarith [he.2.2]) M 1 hM (by norm_num) hm h₁
    (fun a ha => by rw [one_mul]; exact h₂ a ha) a ha
  refine this.trans_eq ?_
  rw [ENNReal.one_rpow, mul_one]
  congr 2; ring

theorem rootTwo_power (p : Exponent) : rootTwo ^ (2 * recip p - 1) = twoPower (recip p - 1/2) := by
  rw [rootTwo, ← ENNReal.rpow_mul, twoPower_eq]
  congr 1; ring

theorem F_linear_simple (hh : 0 < h) : SimpleLinear (latticeMeasure h) (F h) := by
  have hl (a : Seq) (ha : SimpleFin (latticeMeasure h) a) : InSeq h 1 a := ha.memLp 1
  refine ⟨fun a b ha hb => ?_, fun c a ha => ?_⟩
  · simpa only [one_smul] using F_linear h hh a b (hl a ha) (hl b hb) 1 1
  · simpa only [zero_smul, add_zero] using F_linear h hh a a (hl a ha) (hl a ha) c 0

theorem H_linear_simple (hh : 0 < h) : SimpleLinear (latticeMeasure h) (H h) := by
  have hl (a : Seq) (ha : SimpleFin (latticeMeasure h) a) : InSeq h 1 a := ha.memLp 1
  have hF := F_linear_simple h hh
  have hJ (a : Seq) (ha : SimpleFin (latticeMeasure h) a) : SimpleFin (latticeMeasure h) (J a) := by
    rw [simpleFin_iff h hh] at ha ⊢
    have h1 := finSupp_reflect a ha
    apply (ha.union h1).subset
    intro n hn
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    apply hn
    have h2 : a (-n) = 0 := hc.2
    simp [J, evenPart, oddPart, hc.1, h2]
  refine ⟨fun a b ha hb => ?_, fun c a ha => ?_⟩
  · rw [hartley_as_fourier_J h hh _ (hl _ (ha.add hb)), hartley_as_fourier_J h hh _ (hl a ha),
      hartley_as_fourier_J h hh _ (hl b hb), (J_linear h).add a b ha hb, hF.add _ _ (hJ a ha) (hJ b hb)]
  · rw [hartley_as_fourier_J h hh _ (hl _ (ha.smul c)), hartley_as_fourier_J h hh _ (hl a ha),
      (J_linear h).smul c a ha, hF.smul c _ (hJ a ha)]

/-- The kernel of the Hartley transform is bounded by `√2`. -/
theorem cas_enorm (x : ℝ) : ‖cas x‖ₑ ≤ rootTwo := by
  rw [← ofReal_norm_eq_enorm, ← ofReal_sqrt_two]
  apply ENNReal.ofReal_le_ofReal
  rw [cas, Complex.norm_real, Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x - Real.sin x)]

/-- Estimate (4.3). -/
theorem hartley_one_top (_hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    freqNorm h ⊤ (H h f) ≤ rootTwo * seqNorm h 1 f := by
  rw [freqNorm, eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  apply ae_of_all
  intro y
  have hm : mass (fun n => f n * cas (phase h y n)) ≤ rootTwo * mass f := by
    unfold mass
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    dsimp only
    rw [enorm_mul, mul_comm]
    exact mul_le_mul_right' (cas_enorm _) _
  have hfin := hm.trans_lt (ENNReal.mul_lt_top rootTwo_ne_top.lt_top (mass_finite h _hh f hf))
  have hc : ‖(h : ℂ)‖ₑ = ENNReal.ofReal h := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg _hh.le]
  calc
    ‖H h f y‖ₑ ≤ ENNReal.ofReal h * (rootTwo * mass f) := by
      rw [H, enorm_mul, hc]
      exact mul_le_mul_left' ((enorm_tsum_le_mass _ hfin).trans hm) _
    _ = _ := by rw [seqNorm_one_mass]; ring

/-- The identity (4.4) for summable sequences. -/
theorem hartley_two (hh : 0 < h) (a : Seq) (ha : InSeq h 1 a) :
    freqNorm h 2 (H h a) = seqNorm h 2 a := by
  rw [hartley_as_fourier_J h hh a ha, fourier_two h hh _ (J_mem h 1 a ha), J_isometry_two h hh]

theorem H_continuous (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) : Continuous (H h f) := by
  rw [hartley_as_fourier_J h hh f hf]
  exact F_continuous h hh _ (J_mem h 1 f hf)

/-- Hausdorff–Young for the Fourier transform on finitely supported sequences: interpolation
between the `ℓ¹ → L^∞` bound and Plancherel's identity. -/
theorem fourier_HY_finite (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q)
    (a : Seq) (ha : finSupp a) : freqNorm h q (F h a) ≤ seqNorm h p a := by
  have hl (a : Seq) (ha : SimpleFin (latticeMeasure h) a) : InSeq h 1 a := ha.memLp 1
  have := interpolate_one_two (F h) (F_linear_simple h hh) p q hp he 1 (by norm_num)
    (fun a ha => (F_continuous h hh a (hl a ha)).aestronglyMeasurable (μ := frequencyMeasure h))
    (fun a ha => by
      simpa [recip, freqNorm, seqNorm] using (F_frequency_bound h hh ⊤ a (hl a ha)).2)
    (fun a ha => (fourier_two h hh a (hl a ha)).le) a ((simpleFin_iff h hh a).mpr ha)
  simpa [freqNorm, seqNorm] using this

/-- Hausdorff–Young for the Hartley transform on finitely supported sequences: interpolation
between (4.3) and (4.4). -/
theorem hartley_HY_finite (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q)
    (a : Seq) (ha : finSupp a) :
    freqNorm h q (H h a) ≤ twoPower (recip p - 1/2) * seqNorm h p a := by
  have hl (a : Seq) (ha : SimpleFin (latticeMeasure h) a) : InSeq h 1 a := ha.memLp 1
  have := interpolate_one_two (H h) (H_linear_simple h hh) p q hp he rootTwo rootTwo_ne_top
    (fun a ha => (H_continuous h hh a (hl a ha)).aestronglyMeasurable (μ := frequencyMeasure h))
    (fun a ha => hartley_one_top h hh a (hl a ha))
    (fun a ha => (hartley_two h hh a (hl a ha)).le) a ((simpleFin_iff h hh a).mpr ha)
  rwa [rootTwo_power] at this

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
    exact ⟨V,(extension_H_iff_FJ h hh 2 f V).mpr hV, hn.trans (J_isometry_two h hh f)⟩
  · intro V hV
    obtain ⟨f,hf,hE⟩ := hS V hV
    refine ⟨Jinv f,Jinv_mem h 2 f hf, (extension_H_iff_FJ h hh 2 _ _).mpr ?_⟩
    simpa only [J_Jinv] using hE
  · intro f V W hV hW
    exact hU (J f) V W ((extension_H_iff_FJ h hh 2 f V).mp hV)
      ((extension_H_iff_FJ h hh 2 f W).mp hW)

/-- The inverse Hartley transform is linear on integrable functions. -/
theorem inverseH_linear (a b : Spectrum) (ha : Integrable a (frequencyMeasure h))
    (hb : Integrable b (frequencyMeasure h)) (c d : ℂ) :
    inverseH h (c • a + d • b) = c • inverseH h a + d • inverseH h b := by
  have hC (n : ℤ) : Continuous (fun y : ℝ => cas (phase h y n)) := by
    unfold cas phase; fun_prop
  have hI (U : Spectrum) (hU : Integrable U (frequencyMeasure h)) (n : ℤ) :
      Integrable (fun y => U y * cas (phase h y n)) (frequencyMeasure h) := by
    refine (hU.norm.mul_const 2).mono' (hU.1.mul (hC n).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [cas, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;>
      linarith [Real.neg_one_le_cos (phase h y n), Real.cos_le_one (phase h y n),
        Real.neg_one_le_sin (phase h y n), Real.sin_le_one (phase h y n)]
  funext n
  have e : (fun y => (c • a + d • b) y * cas (phase h y n)) =
      fun y => c * (a y * cas (phase h y n)) + d * (b y * cas (phase h y n)) := by
    funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [inverseH, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [inverseH, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [e, integral_add ((hI a ha n).const_mul c) ((hI b hb n).const_mul d), integral_const_mul,
    integral_const_mul]

/-- The kernel bound `|cas| ≤ √2` gives the `L¹ → ℓ^∞` estimate for `H⁻¹`. -/
theorem inverse_hartley_one_top (hh : 0 < h) (V : Spectrum) :
    seqNorm h ⊤ (inverseH h V) ≤ rootTwo * freqNorm h 1 V := by
  rw [seq_norm_infty h hh]
  apply iSup_le
  intro n
  rw [ofReal_norm_eq_enorm, freqNorm, eLpNorm_one_eq_lintegral_enorm,
    ← lintegral_const_mul' _ _ rootTwo_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  dsimp only
  rw [enorm_mul, mul_comm]
  exact mul_le_mul_right' (cas_enorm _) _

/-- The inverse Hartley transform is an isometry on `L²`. -/
theorem inverse_hartley_two (hh : 0 < h) (V : Spectrum) (hV : InFreq h 2 V) :
    seqNorm h 2 (inverseH h V) = freqNorm h 2 V := by
  rw [inverseH_as_Jinv h V (hV.integrable (by norm_num)), Jinv_eq_reflect_J, reflect_norm,
    J_isometry_two h hh, (parseval h hh V hV).2]

/-- Lemma 4.1, estimate for the inverse Hartley transform: interpolation on simple functions, then
approximation of a general `V ∈ L^p`. -/
theorem inverse_hartley_HY (hh : 0 < h) (p q : Exponent) (hp : range12 p)
    (he : conjugate p q) (V : Spectrum) (hV : InFreq h p V) :
    InSeq h q (inverseH h V) ∧
    seqNorm h q (inverseH h V) ≤ twoPower (recip p - 1/2) * freqNorm h p V := by
  have hpt : p ≠ ⊤ := (hp.2.trans_lt (by norm_num)).ne
  have hI (a : Spectrum) (ha : SimpleFin (frequencyMeasure h) a) :
      Integrable a (frequencyMeasure h) := memLp_one_iff_integrable.mp (ha.memLp 1)
  have hlin : SimpleLinear (frequencyMeasure h) (inverseH h) := by
    refine ⟨fun a b ha hb => ?_, fun c a ha => ?_⟩
    · simpa only [one_smul] using inverseH_linear h a b (hI a ha) (hI b hb) 1 1
    · simpa only [zero_smul, add_zero] using inverseH_linear h a a (hI a ha) (hI a ha) c 0
  have hsimple (a : Spectrum) (ha : SimpleFin (frequencyMeasure h) a) :
      seqNorm h q (inverseH h a) ≤ twoPower (recip p - 1/2) * freqNorm h p a := by
    have := interpolate_one_two (inverseH h) hlin p q hp he rootTwo rootTwo_ne_top
      (fun a _ => seq_measurable h (inverseH h a))
      (fun a _ => inverse_hartley_one_top h hh a)
      (fun a ha => (inverse_hartley_two h hh a (ha.memLp 2)).le) a ha
    rwa [rootTwo_power] at this
  -- approximation by simple functions
  have happ (k : ℕ) : ∃ W : Spectrum, SimpleFin (frequencyMeasure h) W ∧
      freqNorm h p (V - W) < ((k : ℝ≥0∞) + 1)⁻¹ := by
    obtain ⟨g, hg, hgm⟩ := hV.exists_simpleFunc_eLpNorm_sub_lt hpt
      (ε := ((k : ℝ≥0∞) + 1)⁻¹) (by simp)
    refine ⟨g, ⟨g, rfl, ?_⟩, hg⟩
    exact (SimpleFunc.memLp_iff_finMeasSupp (zero_lt_one.trans_le hp.1).ne' hpt).mp hgm
  choose W hW hWn using happ
  have hWt : Tendsto (fun k => freqNorm h p (V - W k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun k => (hWn k).le
  have hWp (k : ℕ) : InFreq h p (W k) := (hW k).memLp p
  have hVi : Integrable V (frequencyMeasure h) := hV.integrable hp.1
  -- pointwise convergence of the inverse transforms
  have hone : Tendsto (fun k => freqNorm h 1 (V - W k)) atTop (𝓝 0) := by
    let c : ℝ≥0∞ := frequencyMeasure h univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
    have hc : c ≠ ⊤ := by
      apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top _ _)
      have := recip_le_one p hp.1
      simp only [ENNReal.toReal_one, one_div, inv_one]
      unfold recip at this
      linarith
    have h1 := ENNReal.Tendsto.mul_const hWt (Or.inr hc)
    rw [zero_mul] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun k => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.1 (hV.1.sub (hWp k).1)
  have hpt' (n : ℤ) : Tendsto (fun k => inverseH h (W k) n) atTop (𝓝 (inverseH h V n)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have h1 := ENNReal.Tendsto.const_mul hone (Or.inr rootTwo_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun k => ?_
    have h2 := inverseH_linear h V (W k) hVi (hI _ (hW k)) 1 (-1)
    simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h2
    have h3 := inverse_hartley_one_top h hh (V - W k)
    rw [seq_norm_infty h hh] at h3
    have h4 := (le_iSup (fun n : ℤ => ENNReal.ofReal ‖inverseH h (V - W k) n‖) n).trans h3
    dsimp only at h4 ⊢
    rw [h2, ofReal_norm_eq_enorm, Pi.sub_apply] at h4
    rwa [edist_comm, edist_eq_enorm_sub]
  have hbound : seqNorm h q (inverseH h V) ≤ twoPower (recip p - 1/2) * freqNorm h p V := by
    have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q) (μ := latticeMeasure h)
      (fun k => seq_measurable h (inverseH h (W k))) (inverseH h V) (ae_of_all _ hpt')
    have h2 : Tendsto (fun k => twoPower (recip p - 1/2) *
        (freqNorm h p V + freqNorm h p (V - W k))) atTop
        (𝓝 (twoPower (recip p - 1/2) * (freqNorm h p V + 0))) :=
      ENNReal.Tendsto.const_mul (hWt.const_add _) (Or.inr ENNReal.ofReal_ne_top)
    rw [add_zero] at h2
    refine h1.trans ?_
    rw [← h2.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => (hsimple _ (hW k)).trans ?_)
    apply mul_le_mul_left'
    calc
      freqNorm h p (W k) = freqNorm h p (V - (V - W k)) := by congr 1; abel
      _ ≤ _ := eLpNorm_sub_le hV.1 (hV.1.sub (hWp k).1) hp.1
  exact ⟨⟨seq_measurable h _, hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV.2)⟩,
    hbound⟩

/-- Lemma 4.1, forward Hartley estimate (4.1) on all of `ℓp`. -/
theorem hartley_HY (hh : 0 < h) (p q : Exponent) (hp : range12 p) (he : conjugate p q) :
    HYBound h (H h) p q (twoPower (recip p - 1/2)) := by
  intro f hf
  have hpt : p ≠ ⊤ := (hp.2.trans_lt (by norm_num)).ne
  obtain ⟨V, hV, _⟩ := F_extension_exists h hh p q hp.1 hpt he.2.1
    (fourier_HY_finite h hh p q hp he) (J f) (J_mem h p f hf)
  have hE := (extension_H_iff_FJ h hh q f V).mpr hV
  refine ⟨V, hE, ?_⟩
  have hlim := hE.2.2.const_add (twoPower (recip p - 1/2) * seqNorm h p f)
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun M => ?_
  have hm := hE.2.1 M
  calc
    freqNorm h q V = freqNorm h q (H h (trunc M f) - (H h (trunc M f) - V)) := by congr 1; abel
    _ ≤ freqNorm h q (H h (trunc M f)) + freqNorm h q (H h (trunc M f) - V) :=
      eLpNorm_sub_le hm (hm.sub hE.1.1) he.2.1
    _ ≤ _ := by
      gcongr
      refine (hartley_HY_finite h hh p q hp he _ (trunc_finSupp M f)).trans ?_
      apply mul_le_mul_left'
      exact eLpNorm_mono fun n => by
        by_cases hn : n.natAbs ≤ M <;> simp [trunc, hn]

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
      have hn := J_isometry_two h hh (Jinv f)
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

/-- **Proposition 4.2.** Finite truncations, the Young-type inequality (3.7) on the sequence side, and
Hölder's inequality with the inverse Hartley estimate on the frequency side. -/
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
  refine ⟨hprod,(young h hh p q r' hy f g hf hg).2.1,?_⟩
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
  let c : ℝ≥0∞ := 2
  have hc : c ≠ ⊤ := by norm_num [c]
  -- sequence side, by (3.7)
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
    have i1 := (young h hh p q r' hy _ _ ((ha M).sub hf) (hb M)).2.2
    have i2 := (young h hh p q r' hy _ _ hf ((hb M).sub hg)).2.2
    refine (eLpNorm_add_le (seq_measurable h _) (seq_measurable h _) hrc1).trans
      (add_le_add (i1.trans ?_) i2)
    exact mul_le_mul_left' (hbn M) _
  -- frequency side, by Hölder's inequality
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

/-- Remark 5: the estimate of Theorem 4.3 also follows from the improved Young inequality (3.10). -/
theorem convolution_HY_of_improved_young (hh : 0 < h) (p q r p' q' r' : Exponent)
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

/-- The proof of Theorem 4.3: Hölder and Hausdorff–Young on the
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

/-- **Theorem 4.3**, with the proof of the paper. -/
theorem convolution_HY (hh : 0 < h) (p q r p' q' r' : Exponent)
    (hp : range12 p) (hq : range12 q) (hr : range12 r)
    (hpc : conjugate p p') (hqc : conjugate q q') (hrc : conjugate r r')
    (he : recip p' + recip q' = recip r) :
    convolutionBound h p q r' (twoPower (1 - recip p)) := by
  intro f g hf hg
  obtain ⟨V, W, hV, hW, _, hb⟩ := convolution_HY_via_transforms h hh p q r p' q' r' hp hq hr
    hpc hqc hrc he f g hf hg
  have hy : youngExponents p q r' := ⟨hp.1, hq.1, hrc.2.1, by
    linarith [hpc.2.2, hqc.2.2, hrc.2.2]⟩
  exact ⟨star_absolute h hh p q r' hy f g hf hg,
    (extended_factorization h hh p q r p' q' r' hp hq hr hpc hqc hrc he f g hf hg V W hV hW).2.1,
    hb⟩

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
