/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Equations.Multipliers
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# A Titchmarsh-type theorem

The convolution has no zero divisors in the exponentially weighted space (Property 2). A pair of
smooth spectra with disjoint supports shows that the weight cannot be omitted.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

def strip : Set ℂ := {z | |z.im| < 1}

def complexF (f : Seq) (z : ℂ) : ℂ :=
  (h : ℂ) * ∑' n : ℤ, f n * Complex.exp (-Complex.I * (n : ℂ) * (h : ℂ) * z)

def complexH (f : Seq) (z : ℂ) : ℂ :=
  (h : ℂ) * ∑' n : ℤ, f n *
    (Complex.cos ((n : ℂ) * (h : ℂ) * z) + Complex.sin ((n : ℂ) * (h : ℂ) * z))

theorem weighted_in_l1 (hh : 0 < h) (f : Seq) (hf : weighted h f) : InSeq h 1 f := by
  apply (l1_iff_summable h hh f).mpr
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hf
  intro n
  have he : 1 ≤ Real.exp (|(n : ℝ)| * h) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (abs_nonneg _) hh.le)
  calc
    ‖f n‖ = 1 * ‖f n‖ := by ring
    _ ≤ Real.exp (|(n : ℝ)| * h) * ‖f n‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem strip_open : IsOpen strip := isOpen_lt (Complex.continuous_im.abs) continuous_const

theorem strip_preconnected : IsPreconnected strip := by
  have he : strip = Complex.imLm ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext z
    simp [strip, abs_lt]
  rw [he]
  exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected

theorem exp_strip_bound (hh : 0 < h) (n : ℤ) (z : ℂ) (hz : z ∈ strip) :
    ‖Complex.exp (-Complex.I * (n : ℂ) * (h : ℂ) * z)‖ ≤
      Real.exp (|(n : ℝ)| * h) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hz' : |z.im| ≤ 1 := le_of_lt hz
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, zero_sub, sub_zero,
    zero_add, add_zero, neg_neg, one_mul]
  have he : -0 * (n : ℝ) * h * z.re - -1 * (n : ℝ) * h * z.im = (n : ℝ) * h * z.im := by ring
  rw [he]
  calc
    _ ≤ |(n : ℝ) * h * z.im| := le_abs_self _
    _ = |(n : ℝ)| * h * |z.im| := by rw [abs_mul, abs_mul, abs_of_pos hh]
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hh.le) hz'

theorem trig_exp_bound (w : ℂ) :
    ‖Complex.cos w + Complex.sin w‖ ≤ 2 * Real.exp |w.im| := by
  have h₁ : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp, Complex.mul_re]
    simp
    exact neg_le_abs _
  have h₂ : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp, Complex.mul_re]
    simp
    exact le_abs_self _
  rw [neg_mul] at h₂
  calc
    _ ≤ ‖Complex.cos w‖ + ‖Complex.sin w‖ := norm_add_le _ _
    _ ≤ Real.exp |w.im| + Real.exp |w.im| := by
      apply add_le_add
      · rw [Complex.cos, norm_div]
        norm_num
        linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-(w * Complex.I)))]
      · rw [Complex.sin, norm_div, norm_mul, Complex.norm_I]
        norm_num
        linarith [norm_sub_le (Complex.exp (-(w * Complex.I))) (Complex.exp (w * Complex.I))]
    _ = _ := by ring

theorem weighted_holomorphic (hh : 0 < h) (f : Seq) (hf : weighted h f) :
    DifferentiableOn ℂ (complexF h f) strip ∧ DifferentiableOn ℂ (complexH h f) strip := by
  constructor
  · unfold complexF
    apply DifferentiableOn.const_mul
    refine Complex.differentiableOn_tsum_of_summable_norm hf (fun n => ?_) strip_open
        (fun n z hz => ?_)
    · apply Differentiable.differentiableOn
      fun_prop
    · rw [norm_mul]
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (exp_strip_bound h hh n z hz) (norm_nonneg _)
  · unfold complexH
    apply DifferentiableOn.const_mul
    refine Complex.differentiableOn_tsum_of_summable_norm (hf.mul_left (2 : ℝ)) (fun n => ?_)
        strip_open (fun n z hz => ?_)
    · apply Differentiable.differentiableOn
      fun_prop
    · rw [norm_mul]
      have hIm : |((n : ℂ) * (h : ℂ) * z).im| ≤ |(n : ℝ)| * h := by
        simp only [Complex.mul_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
          abs_mul, abs_of_pos hh]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hh.le) (le_of_lt hz)
      calc
        _ ≤ ‖f n‖ * (2 * Real.exp |((n : ℂ) * (h : ℂ) * z).im|) :=
          mul_le_mul_of_nonneg_left (trig_exp_bound _) (norm_nonneg _)
        _ ≤ ‖f n‖ * (2 * Real.exp (|(n : ℝ)| * h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hIm)
              (by norm_num)) (norm_nonneg _)
        _ = _ := by ring

theorem complexF_real (f : Seq) (y : ℝ) : complexF h f y = F h f y := by
  unfold complexF F
  congr 1
  apply tsum_congr
  intro n
  congr 2
  simp [character, phase]
  ring

theorem complexH_real (f : Seq) (y : ℝ) : complexH h f y = H h f y := by
  unfold complexH H
  congr 1
  apply tsum_congr
  intro n
  simp [cas, phase, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_cos, Complex.ofReal_sin]

/-- Property 2. -/
theorem titchmarsh (hh : 0 < h) (f g : Seq) (hf : weighted h f) (hg : weighted h g)
    (hz : star h f g = 0) : f = 0 ∨ g = 0 := by
  have hf1 := weighted_in_l1 h hh f hf
  have hg1 := weighted_in_l1 h hh g hg
  have hFa := (weighted_holomorphic h hh f hf).1.analyticOnNhd strip_open
  have hHa := (weighted_holomorphic h hh g hg).2.analyticOnNhd strip_open
  have hreal : ∀ y : ℝ, complexF h f y * complexH h g y = 0 := by
    intro y
    rw [complexF_real, complexH_real]
    change (F h f * H h g) y = 0
    rw [← factorization h hh f g hf1 hg1, hz]
    simp [H]
  let P : ℂ → ℂ := fun z => complexF h f z * complexH h g z
  have hPa : AnalyticOnNhd ℂ P strip := hFa.mul hHa
  have h0 : (0 : ℂ) ∈ strip := by simp [strip]
  have hcl : (0 : ℂ) ∈ closure ({z | P z = 0} \ {0}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    refine ⟨((ε/2 : ℝ) : ℂ), ?_, ?_⟩
    · exact ⟨hreal _, by simpa using (show (ε/2 : ℝ) ≠ 0 by positivity)⟩
    · rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
  have hzero := hPa.eqOn_zero_of_preconnected_of_mem_closure strip_preconnected h0 hcl
  have hsplit := hFa.eq_zero_or_eq_zero_of_mul_eq_zero hHa (fun z hz => hzero hz) strip_preconnected
  rcases hsplit with hF | hH
  · left
    have hFz : F h f = 0 := by
      funext y
      rw [← complexF_real]
      exact hF _ (by simp [strip])
    rw [← inverse_fourier h hh f hf1, hFz]
    funext n
    simp [inverseF]
  · right
    have hHz : H h g = 0 := by
      funext y
      rw [← complexH_real]
      exact hH _ (by simp [strip])
    rw [← inverse_hartley h hh g hg1, hHz]
    funext n
    simp [inverseH]

/-- Smooth periodic nonnegative bump spectra: `expNegInvGlue (±cos (h y))`. -/
def bump (σ : ℝ) : Spectrum := fun y => (expNegInvGlue (σ * Real.cos (h*y)) : ℂ)

theorem bump_contDiff (σ : ℝ) : ContDiff ℝ 2 (bump h σ) := by
  have h1 : ContDiff ℝ 2 (fun y : ℝ => expNegInvGlue (σ * Real.cos (h*y))) :=
    expNegInvGlue.contDiff.comp
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  exact Complex.ofRealCLM.contDiff.comp h1

theorem bump_periodic (hh : 0 < h) (σ : ℝ) :
    Function.Periodic (bump h σ) (2*Real.pi/h) := by
  intro y
  unfold bump
  rw [show h*(y+2*Real.pi/h) = h*y + 2*Real.pi by field_simp; ring, Real.cos_add_two_pi]

theorem bump_mul : bump h 1 * bump h (-1) = 0 := by
  funext y
  simp only [bump, Pi.mul_apply, Pi.zero_apply]
  rcases le_total (Real.cos (h*y)) 0 with hc | hc
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 * Real.cos (h*y) ≤ 0)]; simp
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : -1 * Real.cos (h*y) ≤ 0)]; simp

theorem bump_mem (σ : ℝ) (p : Exponent) : InFreq h p (bump h σ) := by
  apply MemLp.of_bound (bump_contDiff h σ).continuous.aestronglyMeasurable 1
  apply ae_of_all
  intro y
  unfold bump
  rw [Complex.norm_real, Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
  unfold expNegInvGlue
  split_ifs with hx
  · norm_num
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (not_le.mp hx).le))

/-- A nonzero continuous spectrum positive at an interior point is not a.e. zero. -/
theorem bump_not_ae_zero (_hh : 0 < h) (σ : ℝ) (y₀ : ℝ) (hy : y₀ ∈ Set.Ioo (-Real.pi/h) (Real.pi/h))
    (hpos : 0 < σ * Real.cos (h*y₀)) : ¬ bump h σ =ᵐ[frequencyMeasure h] 0 := by
  intro hz
  have hne : ENNReal.ofReal (1/(2*Real.pi)) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h1 := (Measure.ae_smul_measure_iff hne).mp hz
  have h2 := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Icc_self :
    Set.Ioo (-Real.pi/h) (Real.pi/h) ⊆ band h) h1
  have h3 := MeasureTheory.Measure.eqOn_open_of_ae_eq h2 isOpen_Ioo
    (bump_contDiff h σ).continuous.continuousOn continuousOn_const hy
  have h4 := expNegInvGlue.pos_of_pos hpos
  simp only [bump, Pi.zero_apply, Complex.ofReal_eq_zero] at h3
  exact h4.ne' h3

/-- The unweighted assertion is false: a separate existential counterexample. -/
theorem unweighted_zero_divisors (hh : 0 < h) :
    ∃ f g, InSeq h 1 f ∧ InSeq h 1 g ∧ f ≠ 0 ∧ g ≠ 0 ∧ star h f g = 0 := by
  have hl (σ : ℝ) : InSeq h 1 (inverseF h (bump h σ)) :=
    smooth_periodic_inverse_l1 h hh _ (bump_contDiff h σ) (bump_periodic h hh σ)
  have hF (σ : ℝ) : F h (inverseF h (bump h σ)) =ᵐ[frequencyMeasure h] bump h σ := by
    have hm := (F_frequency_bound h hh 2 _ (hl σ)).1
    have hz := ae_zero_of_inverseF_zero h hh _ (hm.sub (bump_mem h σ 2)) (by
      rw [inverseF_sub h _ _ (F_integrable h hh _ (hl σ))
          ((bump_mem h σ 2).integrable (by norm_num)),
        inverse_fourier h hh _ (hl σ), sub_self])
    filter_upwards [hz] with y hy
    exact sub_eq_zero.mp hy
  have hzero (σ : ℝ) (he : inverseF h (bump h σ) = 0) : bump h σ =ᵐ[frequencyMeasure h] 0 :=
    ae_zero_of_inverseF_zero h hh _ (bump_mem h σ 2) he
  refine ⟨inverseF h (bump h 1), Jinv (inverseF h (bump h (-1))), hl 1,
    Jinv_mem h 1 _ (hl (-1)), ?_, ?_, ?_⟩
  · intro he
    refine bump_not_ae_zero h hh 1 0 ⟨?_,?_⟩ (by simp) (hzero 1 he)
    · exact div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hh
    · exact div_pos Real.pi_pos hh
  · intro he
    have he' : inverseF h (bump h (-1)) = 0 := by
      rw [← J_Jinv (inverseF h (bump h (-1))), he]
      funext n; simp [J, evenPart, oddPart]
    refine bump_not_ae_zero h hh (-1) (2*Real.pi/(3*h)) ⟨?_,?_⟩ ?_ (hzero (-1) he')
    · have : 0 < 2*Real.pi/(3*h) := by positivity
      exact (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hh).trans this
    · rw [div_lt_div_iff₀ (by positivity) hh]; nlinarith [Real.pi_pos, mul_pos Real.pi_pos hh]
    · have e : h*(2*Real.pi/(3*h)) = Real.pi - Real.pi/3 := by field_simp; ring
      rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [convolution_inversion h hh _ _ (hl 1) (Jinv_mem h 1 _ (hl (-1))),
      hartley_as_fourier_J h hh _ (Jinv_mem h 1 _ (hl (-1))), J_Jinv]
    funext n
    have hz : F h (inverseF h (bump h 1)) * F h (inverseF h (bump h (-1)))
        =ᵐ[frequencyMeasure h] 0 := by
      filter_upwards [hF 1, hF (-1)] with y h1 h2
      rw [Pi.mul_apply, h1, h2]
      exact congrFun (bump_mul h) y
    unfold inverseH
    rw [integral_congr_ae (g := fun _ => (0 : ℂ)) (by
      filter_upwards [hz] with y hy
      rw [hy]; simp)]
    simp

end

end HFLean
