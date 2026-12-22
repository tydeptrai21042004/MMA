/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Defs.Parity
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.NormedSpace.FunctionSeries

/-!
# The discrete Fourier, cosine, sine and Hartley transforms

Definitions of the transforms on `T_h`, their inversion formulas on `ℓ¹`, the relations between
them, explicit formulas for the norms, and the predicate `Extension` describing the continuous
extension of a transform to `ℓp`.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

def cas (x : ℝ) : ℂ := (Real.cos x + Real.sin x : ℝ)

def phase (h y : ℝ) (n : ℤ) : ℝ := (n : ℝ) * h * y

def character (x : ℝ) : ℂ := Complex.exp (-Complex.I * (x : ℂ))

def F (f : Seq) : Spectrum := fun y =>
  (h : ℂ) * ∑' n : ℤ, f n * character (phase h y n)

def Tc (f : Seq) : Spectrum := fun y =>
  (h : ℂ) * ∑' n : ℤ, f n * (Real.cos (phase h y n) : ℂ)

def Ts (f : Seq) : Spectrum := fun y =>
  (h : ℂ) * ∑' n : ℤ, f n * (Real.sin (phase h y n) : ℂ)

def H (f : Seq) : Spectrum := fun y =>
  (h : ℂ) * ∑' n : ℤ, f n * cas (phase h y n)

def inverseF (V : Spectrum) : Seq := fun n =>
  ∫ y, V y * Complex.exp (Complex.I * (phase h y n : ℂ)) ∂(frequencyMeasure h)

def inverseH (V : Spectrum) : Seq := fun n =>
  ∫ y, V y * cas (phase h y n) ∂(frequencyMeasure h)

/-- These relations express the actual continuous extension, not a raw Fourier
tsum for a general ℓp input. Representatives are unique a.e. -/
def Extension (transform : Seq → Spectrum) (q : Exponent) (f : Seq) (V : Spectrum) : Prop :=
  InFreq h q V ∧
  (∀ M : ℕ, AEStronglyMeasurable (transform (trunc M f)) (frequencyMeasure h)) ∧
  Tendsto (fun M : ℕ => freqNorm h q (transform (trunc M f) - V)) atTop (𝓝 0)

def FExt := Extension h (F h)

def HExt := Extension h (H h)

/-- Section 1: explicit norm normalization (finite p and infinity). -/
theorem seq_norm_finite (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (f : Seq) (hf : InSeq h p f) :
    (seqNorm h p f).toReal =
      Real.rpow (h * ∑' n : ℤ, Real.rpow ‖f n‖ p.toReal) (recip p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hi := hf.integrable_norm_rpow hp0 ht
  have hic : Integrable (fun n : ℤ => ‖f n‖ ^ p.toReal) Measure.count :=
    (integrable_smul_measure (by simp [hh]) ENNReal.ofReal_ne_top).mp hi
  have he := integral_countable' hic
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] at he
  rw [seqNorm, hf.eLpNorm_eq_integral_rpow_norm hp0 ht, latticeMeasure,
    integral_smul_measure, ENNReal.toReal_ofReal hh.le, smul_eq_mul, he, recip,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
        (mul_nonneg hh.le (tsum_nonneg fun n => Real.rpow_nonneg (norm_nonneg _) _)) _)]
  rfl

theorem seq_norm_infty (hh : 0 < h) (f : Seq) :
    seqNorm h ⊤ f = ⨆ n : ℤ, ENNReal.ofReal ‖f n‖ := by
  rw [seqNorm, eLpNorm_exponent_top, latticeMeasure,
      eLpNormEssSup_smul_measure (by simp [hh]), eLpNormEssSup_count]
  simp [ofReal_norm_eq_enorm]

theorem freq_norm_finite (_hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (V : Spectrum) (hV : InFreq h p V) :
    (freqNorm h p V).toReal =
      Real.rpow ((1/(2*Real.pi)) * ∫ y in band h, Real.rpow ‖V y‖ p.toReal) (recip p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [freqNorm, hV.eLpNorm_eq_integral_rpow_norm hp0 ht, frequencyMeasure,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi)),
    smul_eq_mul, recip, ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _)) _)]
  rfl

/-- The frequency endpoint is an essential, not pointwise, supremum. -/
theorem freq_norm_infty (V : Spectrum) :
    freqNorm h ⊤ V = eLpNormEssSup V (frequencyMeasure h) := by
  simp [freqNorm, eLpNorm]

theorem l1_iff_summable (hh : 0 < h) (f : Seq) :
    InSeq h 1 f ↔ Summable (fun n : ℤ => ‖f n‖) := by
  rw [InSeq, memLp_one_iff_integrable, latticeMeasure,
    integrable_smul_measure (by simp [hh]) ENNReal.ofReal_ne_top, integrable_count_iff]

theorem seqNorm_one (f : Seq) :
    seqNorm h 1 f = ENNReal.ofReal h * ∑' n : ℤ, ENNReal.ofReal ‖f n‖ := by
  rw [seqNorm, eLpNorm_one_eq_lintegral_enorm, latticeMeasure, lintegral_smul_measure,
    lintegral_count]
  simp [ofReal_norm_eq_enorm]

theorem seq_measurable (f : Seq) : AEStronglyMeasurable f (latticeMeasure h) :=
  (measurable_of_countable f).aestronglyMeasurable

theorem lattice_permutation (e : ℤ ≃ ℤ) :
    MeasurePreserving e (latticeMeasure h) (latticeMeasure h) := by
  refine ⟨measurable_of_countable _, ?_⟩
  unfold latticeMeasure
  rw [Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, Measure.count_apply
    (hs.preimage (measurable_of_countable _)), Measure.count_apply hs,
    Set.encard_preimage_of_bijective e.bijective]

theorem seqNorm_perm (p : Exponent) (f : Seq) (e : ℤ ≃ ℤ) :
    seqNorm h p (f ∘ e) = seqNorm h p f :=
  eLpNorm_comp_measurePreserving (seq_measurable h f) (lattice_permutation h e)

theorem InSeq_perm (p : Exponent) (f : Seq) (e : ℤ ≃ ℤ) (hf : InSeq h p f) :
    InSeq h p (f ∘ e) :=
  ⟨seq_measurable h _, by
    change seqNorm h p (f ∘ e) < ⊤
    rw [seqNorm_perm h p f e]
    exact hf.2⟩

theorem summable_cos (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) (y : ℝ) :
    Summable (fun n : ℤ => f n * (Real.cos (phase h y n) : ℂ)) := by
  refine Summable.of_norm_bounded (fun n => ‖f n‖) ((l1_iff_summable h hh f).mp hf) ?_
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem summable_sin (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) (y : ℝ) :
    Summable (fun n : ℤ => f n * (Real.sin (phase h y n) : ℂ)) := by
  refine Summable.of_norm_bounded (fun n => ‖f n‖) ((l1_iff_summable h hh f).mp hf) ?_
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)

theorem hartley_cos_sin (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    H h f = Tc h f + Ts h f := by
  funext y
  simp only [H, Tc, Ts, Pi.add_apply, cas, Complex.ofReal_add, mul_add]
  rw [(summable_cos h hh f hf y).tsum_add (summable_sin h hh f hf y)]
  ring

theorem character_euler (x : ℝ) :
    character x = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  unfold character
  rw [show -Complex.I * (x : ℂ) = (-(x : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

theorem fourier_cos_sin (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    F h f = Tc h f - Complex.I • Ts h f := by
  funext y
  simp only [F, Tc, Ts, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, character_euler, mul_sub]
  have hs := (summable_sin h hh f hf y).mul_left Complex.I
  have he : (fun n : ℤ => f n * (Real.cos (phase h y n) : ℂ) -
        f n * (Complex.I * (Real.sin (phase h y n) : ℂ))) =
      (fun n : ℤ => f n * (Real.cos (phase h y n) : ℂ) -
        Complex.I * (f n * (Real.sin (phase h y n) : ℂ))) := by
    funext n
    ring
  rw [he, (summable_cos h hh f hf y).tsum_sub hs, tsum_mul_left]
  ring

theorem character_norm (x : ℝ) : ‖character x‖ = 1 := by
  simp [character, Complex.norm_exp, Complex.mul_re]

theorem summable_character (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) (y : ℝ) :
    Summable (fun n : ℤ => f n * character (phase h y n)) := by
  refine Summable.of_norm_bounded (fun n => ‖f n‖) ((l1_iff_summable h hh f).mp hf) ?_
  intro n
  simp [norm_mul, character_norm]

theorem F_linear (hh : 0 < h) (f g : Seq) (hf : InSeq h 1 f) (hg : InSeq h 1 g)
    (a b : ℂ) : F h (a • f + b • g) = a • F h f + b • F h g := by
  funext y
  simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e : (fun n : ℤ => (a * f n + b * g n) * character (phase h y n)) =
      (fun n : ℤ => a * (f n * character (phase h y n)) + b * (g n * character (phase h y n))) := by
    funext n
    ring
  rw [e, ((summable_character h hh f hf y).mul_left a).tsum_add
    ((summable_character h hh g hg y).mul_left b), tsum_mul_left, tsum_mul_left]
  ring

theorem reflect_mem (p : Exponent) (f : Seq) (hf : InSeq h p f) : InSeq h p (reflect f) :=
  InSeq_perm h p f (Equiv.neg ℤ) hf

theorem F_reflect (f : Seq) (y : ℝ) : F h (reflect f) y = F h f (-y) := by
  unfold F
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => f n * character (phase h (-y) n))]
  apply tsum_congr
  intro n
  congr 2
  simp [reflect, phase]

theorem Tc_neg (f : Seq) (y : ℝ) : Tc h f (-y) = Tc h f y := by
  unfold Tc
  congr 1
  apply tsum_congr
  intro n
  simp [phase, mul_neg, Real.cos_neg]

theorem Ts_neg (f : Seq) (y : ℝ) : Ts h f (-y) = -Ts h f y := by
  unfold Ts
  rw [← mul_neg, ← tsum_neg]
  congr 1
  apply tsum_congr
  intro n
  simp [phase, mul_neg, Real.sin_neg]

theorem evenPart_mem (p : Exponent) (f : Seq) (hf : InSeq h p f) : InSeq h p (evenPart f) := by
  have he : evenPart f = (1/2 : ℂ) • (f + reflect f) := by
    funext n
    change (f n + f (-n))/2 = (1/2) * (f n + f (-n))
    ring
  rw [he]
  exact (hf.add (reflect_mem h p f hf)).const_smul _

theorem oddPart_mem (p : Exponent) (f : Seq) (hf : InSeq h p f) : InSeq h p (oddPart f) := by
  have he : oddPart f = (1/2 : ℂ) • (f - reflect f) := by
    funext n
    change (f n - f (-n))/2 = (1/2) * (f n - f (-n))
    ring
  rw [he]
  exact (hf.sub (reflect_mem h p f hf)).const_smul _

theorem J_mem (p : Exponent) (f : Seq) (hf : InSeq h p f) : InSeq h p (J f) :=
  (evenPart_mem h p f hf).add ((oddPart_mem h p f hf).const_smul _)

theorem fourier_of_even_odd (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    F h (evenPart f) = Tc h f ∧ F h (oddPart f) = -Complex.I • Ts h f := by
  have he : evenPart f = (1/2 : ℂ) • f + (1/2 : ℂ) • reflect f := by
    funext n
    change (f n + f (-n))/2 = (1/2)*f n + (1/2)*f (-n)
    ring
  have ho : oddPart f = (1/2 : ℂ) • f + (-1/2 : ℂ) • reflect f := by
    funext n
    change (f n - f (-n))/2 = (1/2)*f n + (-1/2)*f (-n)
    ring
  rw [he, ho, F_linear h hh f (reflect f) hf (reflect_mem h 1 f hf),
    F_linear h hh f (reflect f) hf (reflect_mem h 1 f hf)]
  constructor <;> funext y <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F_reflect,
      fourier_cos_sin h hh f hf, Pi.sub_apply, Tc_neg, Ts_neg] <;> ring

theorem hartley_as_fourier_J (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    H h f = F h (J f) := by
  have he : J f = (1 : ℂ) • evenPart f + Complex.I • oddPart f := by simp [J]
  rw [he, F_linear h hh _ _ (evenPart_mem h 1 f hf) (oddPart_mem h 1 f hf),
    (fourier_of_even_odd h hh f hf).1, (fourier_of_even_odd h hh f hf).2,
    hartley_cos_sin h hh f hf]
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [show Complex.I * (-Complex.I * Ts h f y) = Ts h f y by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]

theorem fourier_from_hartley (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) (y : ℝ) :
    F h f y = (1-Complex.I)/2 * H h f y + (1+Complex.I)/2 * H h f (-y) := by
  simp only [fourier_cos_sin h hh f hf, hartley_cos_sin h hh f hf,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Tc_neg, Ts_neg]
  ring

theorem frequency_mass (hh : 0 < h) : frequencyMeasure h Set.univ = ENNReal.ofReal (1/h) := by
  rw [frequencyMeasure, Measure.smul_apply, Measure.restrict_apply_univ, band, Real.volume_Icc,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(2*Real.pi))]
  congr 1
  field_simp [Real.pi_ne_zero, hh.ne']
  ring

theorem frequency_character_orthogonal (hh : 0 < h) (k : ℤ) :
    (∫ y, Complex.exp (Complex.I * (phase h y k : ℂ)) ∂(frequencyMeasure h)) =
      if k = 0 then (h : ℂ)⁻¹ else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [phase, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      if_pos rfl, integral_const, measureReal_def, frequency_mass h hh,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/h)]
    simp [Complex.real_smul, one_div]
  · rw [if_neg hk, frequencyMeasure, integral_smul_measure, band, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith [Real.pi_pos])
          hh.le : -Real.pi/h ≤ Real.pi/h)]
    have e : (fun y : ℝ => Complex.exp (Complex.I * (phase h y k : ℂ))) =
      fun y : ℝ => Complex.exp ((Complex.I * (k : ℂ) * (h : ℂ)) * y) := by
      funext y
      congr 1
      simp [phase]
      ring
    rw [e, integral_exp_mul_complex (by
      have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hkc) hhc)]
    have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have ep : Complex.exp ((Complex.I * (k : ℂ) * (h : ℂ)) * (Real.pi/h : ℝ)) =
        Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I) := by
      congr 1
      push_cast
      field_simp
      ring
    have em : Complex.exp ((Complex.I * (k : ℂ) * (h : ℂ)) * (-Real.pi/h : ℝ)) =
        Complex.exp (-((k : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
      congr 1
      push_cast
      field_simp
      ring
    rw [ep, em]
    have eq : Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp (-((k : ℂ) * (Real.pi : ℂ) * Complex.I)) := by
      calc
        _ = Complex.exp (-((k : ℂ) * (Real.pi : ℂ) * Complex.I) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by congr 1; ring
        _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [eq, sub_self, zero_div, smul_zero]

theorem inverse_fourier (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    inverseF h (F h f) = f := by
  funext n
  let A : ℤ → ℝ → ℂ := fun m y =>
    f m * Complex.exp (Complex.I * (phase h y (n-m) : ℂ))
  have hA : ∀ m, AEStronglyMeasurable (A m) (frequencyMeasure h) := by
    intro m
    apply Continuous.aestronglyMeasurable
    unfold A phase
    fun_prop
  have hn : ∀ m y, ‖A m y‖ₑ = ‖f m‖ₑ := by
    intro m y
    simp [A, enorm_mul, ← ofReal_norm_eq_enorm (Complex.exp _), Complex.norm_exp, Complex.mul_re]
  have hs : (∑' m, ∫⁻ y, ‖A m y‖ₑ ∂(frequencyMeasure h)) ≠ ⊤ := by
    simp_rw [hn, lintegral_const, frequency_mass h hh, ENNReal.tsum_mul_right]
    have hs' : (∑' m : ℤ, ‖f m‖ₑ) < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun m => ‖f m‖₊)).mpr
        ((l1_iff_summable h hh f).mp hf)
    exact (ENNReal.mul_lt_top hs' (by simp)).ne
  have he : (fun y => F h f y * Complex.exp (Complex.I * (phase h y n : ℂ))) =
      (fun y => (h : ℂ) * ∑' m, A m y) := by
    funext y
    unfold F
    rw [mul_assoc, ← tsum_mul_right]
    congr 1
    apply tsum_congr
    intro m
    dsimp [A, character]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp [phase]
    ring
  unfold inverseF
  rw [he, integral_const_mul, integral_tsum hA hs]
  simp only [A, integral_const_mul, frequency_character_orthogonal h hh]
  rw [tsum_eq_single n]
  · have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    simp
    field_simp
  · intro m hm
    have he' : n-m ≠ 0 := by omega
    simp [he']

theorem F_continuous (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) : Continuous (F h f) := by
  unfold F
  apply continuous_const.mul
  refine continuous_tsum (fun n => ?_) ((l1_iff_summable h hh f).mp hf) (fun n y => ?_)
  · unfold character phase
    fun_prop
  · simp [norm_mul, character_norm]

theorem F_point_bound (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) (y : ℝ) :
    ‖F h f y‖ ≤ h * (∑' n : ℤ, ‖f n‖) := by
  unfold F
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply tsum_of_norm_bounded ((l1_iff_summable h hh f).mp hf).hasSum
  intro n
  simp [norm_mul, character_norm]

theorem F_integrable (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    Integrable (F h f) (frequencyMeasure h) := by
  letI : IsFiniteMeasure (frequencyMeasure h) := ⟨by rw [frequency_mass h hh]; simp⟩
  exact (integrable_const (h * ∑' n : ℤ, ‖f n‖)).mono'
    (F_continuous h hh f hf).aestronglyMeasurable
    (ae_of_all _ (F_point_bound h hh f hf))

theorem cas_exp (x : ℝ) : cas x =
    (1-Complex.I)/2 * Complex.exp (Complex.I * (x : ℂ)) +
    (1+Complex.I)/2 * Complex.exp (-Complex.I * (x : ℂ)) := by
  have he : Complex.exp (Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [he, ← character, character_euler]
  simp [cas]
  ring_nf
  simp [Complex.I_sq]

theorem inverseH_as_Jinv (V : Spectrum) (hV : Integrable V (frequencyMeasure h)) :
    inverseH h V = Jinv (inverseF h V) := by
  funext n
  let A : Spectrum := fun y => V y * Complex.exp (Complex.I * (phase h y n : ℂ))
  let B : Spectrum := fun y => V y * Complex.exp (-Complex.I * (phase h y n : ℂ))
  have hA : Integrable A (frequencyMeasure h) := by
    have hC : Continuous (fun y : ℝ => Complex.exp (Complex.I * (phase h y n : ℂ))) := by
      unfold phase; fun_prop
    simpa [A, mul_comm] using hV.bdd_mul hC.aestronglyMeasurable
      ⟨1, fun y => by simp [Complex.norm_exp, Complex.mul_re]⟩
  have hB : Integrable B (frequencyMeasure h) := by
    have hC : Continuous (fun y : ℝ => Complex.exp (-Complex.I * (phase h y n : ℂ))) := by
      unfold phase; fun_prop
    simpa [B, mul_comm] using hV.bdd_mul hC.aestronglyMeasurable
      ⟨1, fun y => by simp [Complex.norm_exp, Complex.mul_re]⟩
  have h1 : inverseF h V n = ∫ y, A y ∂(frequencyMeasure h) := rfl
  have h2 : inverseF h V (-n) = ∫ y, B y ∂(frequencyMeasure h) := by
    unfold inverseF
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp [B, phase, neg_mul, mul_neg]
  have he : (fun y => V y * cas (phase h y n)) =
      fun y => ((1-Complex.I)/2)*A y + ((1+Complex.I)/2)*B y := by
    funext y
    rw [cas_exp]
    simp [A, B]
    ring
  simp only [inverseH, Jinv, evenPart, oddPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul,
    integral_const_mul, h1, h2]
  ring

theorem inverse_hartley (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) :
    inverseH h (H h f) = f := by
  rw [hartley_as_fourier_J h hh f hf,
      inverseH_as_Jinv h _ (F_integrable h hh _ (J_mem h 1 f hf)),
      inverse_fourier h hh _ (J_mem h 1 f hf), Jinv_J]

/-- The exponential identity of Remark 1. -/
theorem character_cas (x : ℝ) :
    character x = (1-Complex.I)/2 * cas x + (1+Complex.I)/2 * cas (-x) := by
  rw [character_euler]
  simp only [cas, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Proposition 2.1 and Remark 1: isometric extensions onto L², with a.e.
uniqueness (surjectivity is stated using representatives). -/
def Plancherel (T : Seq → Spectrum) : Prop :=
  (∀ f, InSeq h 2 f → ∃ V, Extension h T 2 f V ∧ freqNorm h 2 V = seqNorm h 2 f) ∧
  (∀ V, InFreq h 2 V → ∃ f, InSeq h 2 f ∧ Extension h T 2 f V) ∧
  (∀ f V W, Extension h T 2 f V → Extension h T 2 f W →
    V =ᵐ[frequencyMeasure h] W)

end

end HFLean
