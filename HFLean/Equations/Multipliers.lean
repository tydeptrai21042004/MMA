/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Fourier.HausdorffYoung
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The discrete Laplacian and the spectral multipliers

The Laplacian on `T_h`, the kernels of the wave and heat equations, the initial value problems,
and the decay of Fourier coefficients of smooth periodic multipliers.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

abbrev Path := ℝ → Seq

def laplacian (f : Seq) : Seq := fun n =>
  (f (n+1) - 2*f n + f (n-1)) / (h : ℂ)^2

def w (y : ℝ) : ℝ := 2/h * Real.sin (y*h/2)

def waveCos (c t : ℝ) : Spectrum := fun y =>
  (Real.cos (c * w h y * t) : ℂ)

def waveSin (c t : ℝ) : Spectrum := fun y =>
  if c * w h y = 0 then (t : ℂ)
  else (Real.sin (c * w h y * t) / (c * w h y) : ℝ)

def heatMultiplier (κ t : ℝ) : Spectrum := fun y =>
  (Real.exp (-κ * t * (w h y)^2) : ℂ)

def K (c t : ℝ) : Seq := inverseF h (waveCos h c t)

def waveJ (c t : ℝ) : Seq := inverseF h (waveSin h c t)

def G (κ t : ℝ) : Seq := inverseF h (heatMultiplier h κ t)

def waveSolution (c : ℝ) (f g : Seq) : Path := fun t =>
  star h (K h c t) f + star h (waveJ h c t) g

def heatSolution (κ : ℝ) (f : Seq) : Path := fun t => star h (G h κ t) f

/-- These definitions encode a norm-continuous Banach-space path and derivative
using difference quotients in the actual sequence norm. The endpoints use
the corresponding one-sided filter. -/
def normContinuous (p : Exponent) (T : ℝ) (u : Path) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, InSeq h p (u t)) ∧
  ∀ t ∈ Icc (0 : ℝ) T,
    Tendsto (fun s : ℝ => seqNorm h p (u s - u t)) (𝓝[Icc (0 : ℝ) T] t) (𝓝 0)

def normDerivative (p : Exponent) (T : ℝ) (u v : Path) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T,
    Tendsto (fun s : ℝ =>
      seqNorm h p (((((s-t) : ℝ) : ℂ)⁻¹ • (u s-u t)) - v t))
      (𝓝[Icc (0 : ℝ) T \ {t}] t) (𝓝 0)

def C1Path (p : Exponent) (T : ℝ) (u v : Path) : Prop :=
  normContinuous h p T u ∧ normContinuous h p T v ∧ normDerivative h p T u v

def C2Path (p : Exponent) (T : ℝ) (u v a : Path) : Prop :=
  C1Path h p T u v ∧ C1Path h p T v a

def WaveIVP (p : Exponent) (T c : ℝ) (f g : Seq) (u : Path) : Prop :=
  ∃ v a, C2Path h p T u v a ∧ u 0 = f ∧ v 0 = g ∧
    ∀ t ∈ Icc (0 : ℝ) T, a t = ((c^2 : ℝ) : ℂ) • laplacian h (u t)

def HeatIVP (p : Exponent) (T κ : ℝ) (f : Seq) (u : Path) : Prop :=
  ∃ v, C1Path h p T u v ∧ u 0 = f ∧
    ∀ t ∈ Icc (0 : ℝ) T, v t = (κ : ℂ) • laplacian h (u t)

theorem laplacian_bound (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p)
    (f : Seq) (hf : InSeq h p f) :
    InSeq h p (laplacian h f) ∧
    seqNorm h p (laplacian h f) ≤ ENNReal.ofReal (4/h^2) * seqNorm h p f := by
  let a : Seq := f ∘ (Equiv.addRight (1 : ℤ))
  let b : Seq := f ∘ (Equiv.addRight (-1 : ℤ))
  have ha : InSeq h p a := InSeq_perm h p f _ hf
  have hb : InSeq h p b := InSeq_perm h p f _ hf
  have han : seqNorm h p a = seqNorm h p f := seqNorm_perm h p f _
  have hbn : seqNorm h p b = seqNorm h p f := seqNorm_perm h p f _
  have he : laplacian h f = ((h : ℂ)^2)⁻¹ • (a - (2 : ℂ) • f + b) := by
    funext n
    change (f (n+1)-2*f n+f (n-1))/(h : ℂ)^2 =
      ((h : ℂ)^2)⁻¹ * (f (n+1)-2*f n+f (n + -1))
    rw [sub_eq_add_neg (f (n+1)), div_eq_mul_inv, sub_eq_add_neg, mul_comm]
  rw [he]
  have hm := (ha.sub (hf.const_smul (2 : ℂ))).add hb
  refine ⟨hm.const_smul _, ?_⟩
  have h2 : seqNorm h p ((2 : ℂ) • f) = 2 * seqNorm h p f := by
    simp [seqNorm, eLpNorm_const_smul, ← ofReal_norm_eq_enorm]
  have hsub : seqNorm h p (a - (2 : ℂ) • f) ≤ seqNorm h p a + seqNorm h p ((2 : ℂ) • f) := by
    rw [sub_eq_add_neg]
    exact (eLpNorm_add_le (seq_measurable h a) (seq_measurable h _) hp).trans_eq
      (by simp [seqNorm])
  have hadd : seqNorm h p (a - (2 : ℂ) • f + b) ≤
      seqNorm h p (a - (2 : ℂ) • f) + seqNorm h p b :=
    eLpNorm_add_le (seq_measurable h _) (seq_measurable h _) hp
  have hnorm : ‖((h : ℂ)^2)⁻¹‖ₑ = ENNReal.ofReal (1/h^2) := by
    rw [← ofReal_norm_eq_enorm, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hh.le, one_div]
  calc
    _ = ENNReal.ofReal (1/h^2) * seqNorm h p (a - (2 : ℂ) • f + b) := by
      rw [seqNorm, eLpNorm_const_smul, hnorm]
      rfl
    _ ≤ ENNReal.ofReal (1/h^2) * (4 * seqNorm h p f) := by
      apply mul_le_mul_left'
      apply hadd.trans
      rw [hbn]
      calc
        _ ≤ (seqNorm h p a + seqNorm h p ((2 : ℂ) • f)) + seqNorm h p f :=
          add_le_add_right hsub _
        _ = _ := by rw [han, h2]; ring
    _ = _ := by
      have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [← mul_assoc, h4, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

/-- The Laplacian is ordinary convolution with a finitely supported kernel. -/
theorem laplacian_kernel (hh : 0 < h) :
    ∃ a : Seq, InSeq h 1 a ∧ ∀ f, conv h a f = laplacian h f := by
  let a : Seq := fun m => if m = 1 ∨ m = -1 then ((h : ℂ)^3)⁻¹ else
    if m = 0 then -2 * ((h : ℂ)^3)⁻¹ else 0
  have hzero (m : ℤ) (hm : m ∉ ({1,-1,0} : Finset ℤ)) : a m = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
    simp [a,hm.1,hm.2.1,hm.2.2]
  refine ⟨a, (l1_iff_summable h hh a).mpr (by
    apply summable_of_ne_finset_zero (s := ({1,-1,0} : Finset ℤ))
    intro m hm
    simp [hzero m hm]), fun f => ?_⟩
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  funext n
  unfold conv laplacian
  rw [tsum_eq_sum (s := ({1,-1,0} : Finset ℤ)) (fun m hm => by simp [hzero m hm])]
  norm_num [a, Finset.sum_insert, Finset.sum_singleton]
  field_simp
  ring

theorem hartley_laplacian (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) (y : ℝ) :
    H h (laplacian h f) y = -((w h y : ℝ) : ℂ)^2 * H h f y := by
  let a : Seq := fun m => if m = 1 ∨ m = -1 then ((h : ℂ)^3)⁻¹ else
    if m = 0 then -2 * ((h : ℂ)^3)⁻¹ else 0
  have hzero (m : ℤ) (hm : m ∉ ({1,-1,0} : Finset ℤ)) : a m = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hm
    simp [a,hm.1,hm.2.1,hm.2.2]
  have ha : InSeq h 1 a := (l1_iff_summable h hh a).mpr (by
    apply summable_of_ne_finset_zero (s := ({1,-1,0} : Finset ℤ))
    intro m hm
    simp [hzero m hm])
  have hae : evenSeq a := by
    intro m
    have e1 : -m = 1 ↔ m = -1 := by omega
    have e2 : -m = -1 ↔ m = 1 := by omega
    have e3 : -m = 0 ↔ m = 0 := by omega
    simp [a,e1,e2,e3,or_comm]
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hconv : conv h a f = laplacian h f := by
    funext n
    unfold conv laplacian
    rw [tsum_eq_sum (s := ({1,-1,0} : Finset ℤ)) (fun m hm => by simp [hzero m hm])]
    norm_num [a, Finset.sum_insert, Finset.sum_singleton]
    field_simp
    ring
  have hF : F h a y = -((w h y : ℝ) : ℂ)^2 := by
    unfold F
    rw [tsum_eq_sum (s := ({1,-1,0} : Finset ℤ)) (fun m hm => by simp [hzero m hm])]
    norm_num [a, Finset.sum_insert, Finset.sum_singleton, phase, character_euler, Real.cos_neg,
        Real.sin_neg]
    have ec : Real.cos (h*y) = 1 - 2*(Real.sin (y*h/2))^2 := by
      rw [show h*y = 2*(y*h/2) by ring, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (y*h/2)]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ec]
    unfold w
    push_cast
    field_simp
    ring
  have he : youngExponents 1 1 1 := by simp [youngExponents,recip]
  rw [← hconv, ← even_kernel h hh 1 1 1 he a f ha hf hae, factorization h hh a f ha hf]
  simp only [Pi.mul_apply, hF]

/-- Integration by parts bound for smooth periodic spectral multipliers. -/
theorem inverse_decay (hh : 0 < h) (V : Spectrum)
    (hs : ContDiff ℝ 2 V) (hp : Function.Periodic V (2 * Real.pi / h))
    (n : ℤ) (hn : n ≠ 0) :
    ‖inverseF h V n‖ ≤
      (∫ y in band h, ‖deriv (deriv V) y‖) / (2 * Real.pi * ((n : ℝ)*h)^2) := by
  let a : ℝ := -Real.pi/h
  let b : ℝ := Real.pi/h
  have hab : a < b := div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hh
  have hab' : b = a + 2*Real.pi/h := by dsimp [a,b]; ring
  have hV : V b = V a := by rw [hab']; exact hp a
  have hp' : Function.Periodic (deriv V) (2*Real.pi/h) := by
    intro x
    rw [← deriv_comp_add_const]
    congr 1
    exact funext hp
  have hV' : deriv V b = deriv V a := by rw [hab']; exact hp' a
  have hd : ContDiff ℝ 1 (deriv V) := (contDiff_succ_iff_deriv.mp hs).2.2
  have hd₂ : Continuous (deriv (deriv V)) :=
    ((contDiff_one_iff_deriv.mp hd).2)
  have hn' : -n ≠ 0 := neg_ne_zero.mpr hn
  have h1 := fourierCoeffOn_of_hasDerivAt hab hn'
    (fun x _ => (hs.differentiable (by norm_num) x).hasDerivAt)
    (hd.continuous.intervalIntegrable a b)
  have h2 := fourierCoeffOn_of_hasDerivAt hab hn'
    (fun x _ => (hd.differentiable (by norm_num) x).hasDerivAt)
    (hd₂.intervalIntegrable a b)
  rw [hV, sub_self, mul_zero, zero_sub] at h1
  rw [hV', sub_self, mul_zero, zero_sub] at h2
  have hc : inverseF h V n =
      ((Complex.I * (n : ℂ) * (h : ℂ))⁻¹)^2 *
        inverseF h (deriv (deriv V)) n := by
    rw [inverseF_eq_circleCoeff h hh V n,
      inverseF_eq_circleCoeff h hh (deriv (deriv V)) n]
    change (h : ℂ)⁻¹ * fourierCoeffOn hab V (-n) = _
    rw [h1,h2]
    dsimp [a,b]
    push_cast
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have e2 : (Real.pi : ℂ)/h - -Real.pi/h = 2*Real.pi/h := by ring
    rw [e2]
    have e3 : (1 : ℂ) / (-2 * Real.pi * Complex.I * -(n : ℂ)) * -(2*Real.pi/h) =
        -(Complex.I * n * h)⁻¹ := by
      have hd : 2 * (Real.pi : ℂ) * Complex.I * n * h ≠ 0 := by simp [hpC, hhC, hnC]
      field_simp
      ring
    have e4 (X : ℂ) : (h : ℂ)⁻¹ * (1 / (-2 * Real.pi * Complex.I * -(n : ℂ)) *
        -(2*Real.pi/h * (1 / (-2 * Real.pi * Complex.I * -(n : ℂ)) * -(2*Real.pi/h * X)))) =
        (h : ℂ)⁻¹ * ((1 / (-2 * Real.pi * Complex.I * -(n : ℂ)) * -(2*Real.pi/h)) *
          ((1 / (-2 * Real.pi * Complex.I * -(n : ℂ)) * -(2*Real.pi/h)) * X)) := by ring
    rw [e4, e3]
    ring
  rw [hc,norm_mul,norm_pow,norm_inv,norm_mul,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_intCast,Complex.norm_real,Real.norm_of_nonneg hh.le]
  have hbound : ‖inverseF h (deriv (deriv V)) n‖ ≤
      (1/(2*Real.pi)) * ∫ y in band h, ‖deriv (deriv V) y‖ := by
    unfold inverseF frequencyMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 1/(2*Real.pi)), norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1/(2*Real.pi))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [norm_mul, Complex.norm_exp, Complex.mul_re] using
      (norm_integral_le_integral_norm (μ := volume.restrict (band h))
        (fun y => deriv (deriv V) y * Complex.exp (Complex.I * (phase h y n : ℂ))))
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  rw [inv_pow, mul_pow, sq_abs]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hpR := Real.pi_pos.ne'
  have hhR := hh.ne'
  generalize (∫ y in band h, ‖deriv (deriv V) y‖) = X
  field_simp
  left; ring

/-- Bound for the zero coefficient used in the kernel estimates. -/
theorem inverse_zero_bound (V : Spectrum) :
    ‖inverseF h V 0‖ ≤ (1/(2*Real.pi)) * ∫ y in band h, ‖V y‖ := by
  unfold inverseF frequencyMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*Real.pi)),
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1/(2*Real.pi))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [phase] using norm_integral_le_integral_norm (μ := volume.restrict (band h)) V

theorem smooth_periodic_inverse_l1 (hh : 0 < h) (V : Spectrum)
    (hs : ContDiff ℝ 2 V) (hp : Function.Periodic V (2*Real.pi/h)) :
    InSeq h 1 (inverseF h V) := by
  let C : ℝ := (∫ y in band h, ‖deriv (deriv V) y‖) /
    (2*Real.pi*h^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsum : Summable (fun n : ℤ => C * (1/(n : ℝ)^2) +
      if n = 0 then ‖inverseF h V 0‖ else 0) := by
    apply (((Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)).mul_left C).add
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp at hn
    simp [hn]
  apply (l1_iff_summable h hh _).mpr
  apply hsum.of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  by_cases hn : n = 0
  · subst n; simp
  · simp only [if_neg hn, add_zero]
    refine (inverse_decay h hh V hs hp n hn).trans_eq ?_
    dsimp [C]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hpR := Real.pi_pos.ne'
    have hhR := hh.ne'
    generalize (∫ y in band h, ‖deriv (deriv V) y‖) = X
    field_simp
    left; ring

theorem inverseF_even (hh : 0 < h) (V : Spectrum) (he : ∀ y, V (-y) = V y) :
    evenSeq (inverseF h V) := by
  intro n
  simp only [inverseF,frequencyMeasure,integral_smul_measure,band,integral_Icc_eq_integral_Ioc]
  have hband : -Real.pi/h ≤ Real.pi/h :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hh.le
  rw [← intervalIntegral.integral_of_le hband, ← intervalIntegral.integral_of_le hband]
  have e : (fun y : ℝ => V y * Complex.exp (Complex.I * (phase h y (-n) : ℂ))) =
      fun y => (fun x : ℝ => V x * Complex.exp (Complex.I * (phase h x n : ℂ))) (-y) := by
    funext y
    simp only [he]
    congr 3
    simp [phase]
  rw [e]
  congr 1
  simpa only [neg_div, neg_neg] using
    (intervalIntegral.integral_comp_neg (f := fun x : ℝ =>
        V x * Complex.exp (Complex.I * (phase h x n : ℂ)))
      (a := -Real.pi/h) (b := Real.pi/h))

theorem w_neg (y : ℝ) : w h (-y) = -w h y := by
  unfold w
  rw [show -y*h/2 = -(y*h/2) by ring,Real.sin_neg]
  ring

theorem waveK_even (hh : 0 < h) (c t : ℝ) : evenSeq (K h c t) := by
  apply inverseF_even h hh
  intro y
  simp [waveCos,w_neg]

theorem waveJ_even (hh : 0 < h) (c t : ℝ) : evenSeq (waveJ h c t) := by
  apply inverseF_even h hh
  intro y
  simp [waveSin,w_neg]

theorem heatG_even (hh : 0 < h) (κ t : ℝ) : evenSeq (G h κ t) := by
  apply inverseF_even h hh
  intro y
  simp [heatMultiplier,w_neg]

theorem w_shift (hh : 0 < h) (y : ℝ) : w h (y+2*Real.pi/h) = -w h y := by
  unfold w
  rw [show (y+2*Real.pi/h)*h/2 = y*h/2 + Real.pi by
    field_simp [hh.ne']; ring,Real.sin_add_pi]
  ring

theorem w_contDiff : ContDiff ℝ 2 (w h) := by
  unfold w
  exact contDiff_const.mul (Real.contDiff_sin.comp
    ((contDiff_id.mul contDiff_const).div_const _))

/-- The removable singularity of sin(z)/z is treated using dslope rather
than differentiating a piecewise expression at its singular points. -/
theorem waveSin_contDiff (c t : ℝ) : ContDiff ℝ 2 (waveSin h c t) := by
  let s : ℂ → ℂ := dslope Complex.sin 0
  have hs : Differentiable ℂ s := by
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope (s := Set.univ) (c := (0 : ℂ))
      univ_mem).mpr Complex.differentiable_sin.differentiableOn
  have hs' : ContDiff ℝ 2 s := (hs.contDiff (n := 2)).restrict_scalars ℝ
  have hw : ContDiff ℝ 2 (fun y : ℝ => ((c*w h y*t : ℝ) : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (w_contDiff h)).mul contDiff_const)
  have he : waveSin h c t = fun y => (t : ℂ) * s (↑(c*w h y*t) : ℂ) := by
    funext y
    by_cases ht : t = 0
    · subst t; simp [waveSin]
    by_cases hy : c*w h y = 0
    · simp [waveSin,hy,s,Complex.deriv_sin]
    · have hz : (↑(c*w h y*t) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hy ht
      simp only [waveSin, if_neg hy,s,dslope_of_ne _ hz,slope_def_field,
        Complex.sin_zero,sub_zero]
      rw [← Complex.ofReal_sin]
      push_cast
      have hyC : (↑(c*w h y) : ℂ) ≠ 0 := by exact_mod_cast hy
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      push_cast at hyC
      field_simp
      ring
  rw [he]
  exact contDiff_const.mul (hs'.comp hw)

theorem waveCos_periodic (hh : 0 < h) (c t : ℝ) :
    Function.Periodic (waveCos h c t) (2*Real.pi/h) := by
  intro y
  simp [waveCos,w_shift h hh,mul_neg,neg_mul]

theorem waveSin_periodic (hh : 0 < h) (c t : ℝ) :
    Function.Periodic (waveSin h c t) (2*Real.pi/h) := by
  intro y
  simp [waveSin,w_shift h hh,mul_neg,neg_mul]

theorem heatMultiplier_periodic (hh : 0 < h) (κ t : ℝ) :
    Function.Periodic (heatMultiplier h κ t) (2*Real.pi/h) := by
  intro y
  simp [heatMultiplier,w_shift h hh]

theorem heatMultiplier_contDiff (κ t : ℝ) : ContDiff ℝ 2 (heatMultiplier h κ t) := by
  exact Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul ((w_contDiff h).pow 2)))

theorem kernel_even_and_l1 (hh : 0 < h) (c κ t : ℝ) (_hc : 0 < c) :
    evenSeq (K h c t) ∧ evenSeq (waveJ h c t) ∧ evenSeq (G h κ t) ∧
    InSeq h 1 (K h c t) ∧ InSeq h 1 (waveJ h c t) ∧ InSeq h 1 (G h κ t) := by
  refine ⟨waveK_even h hh c t,waveJ_even h hh c t,heatG_even h hh κ t,?_,?_,?_⟩
  · apply smooth_periodic_inverse_l1 h hh
    · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
        ((contDiff_const.mul (w_contDiff h)).mul contDiff_const))
    · exact waveCos_periodic h hh c t
  · exact smooth_periodic_inverse_l1 h hh _ (waveSin_contDiff h c t)
      (waveSin_periodic h hh c t)
  · exact smooth_periodic_inverse_l1 h hh _ (heatMultiplier_contDiff h κ t)
      (heatMultiplier_periodic h hh κ t)

end

end HFLean
