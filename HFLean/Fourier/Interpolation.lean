/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Fourier.Extension
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Interpolation for the Fourier transform

The Hausdorff-Young inequality on finitely supported sequences for `1 < p < 2`. It is deduced from
Hadamard's three-lines theorem, applied to a test function built from the transform itself, so no
general Riesz-Thorin theorem is needed.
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

theorem norm_cpow_nonneg_base (c : ℝ) (hc : 0 ≤ c) (w : ℂ) (hw : 0 < w.re) :
    ‖(c : ℂ) ^ w‖ = c ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_nonneg hc hw.ne'

theorem exponent_re (Q : ℝ) (z : ℂ) : ((Q : ℂ) * (1 - z/2)).re = Q * (1 - z.re/2) := by
  simp [Complex.mul_re, Complex.sub_re, Complex.div_re]

/-- Holomorphic dependence of the test integral on the interpolation parameter. -/
theorem param_diff {μ : Measure ℝ} [IsFiniteMeasure μ] (b : ℝ → ℂ) (hb : Measurable b)
    (hb1 : ∀ y, ‖b y‖ ≤ 1) (c : ℝ → ℝ) (hc : Measurable c) (h0 : ∀ y, 0 ≤ c y)
    (h1 : ∀ y, c y ≤ 1) (Q : ℝ) (hQ : 0 < Q) (z₀ : ℂ) (hz : z₀.re < 3/2) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ y, b y * (c y : ℂ) ^ ((Q : ℂ) * (1 - z/2)) ∂μ) z₀ := by
  have hcC : Measurable (fun y => (c y : ℂ)) := Complex.measurable_ofReal.comp hc
  have hm (z : ℂ) : AEStronglyMeasurable (fun y => b y * (c y : ℂ) ^ ((Q : ℂ) * (1 - z/2))) μ :=
    (hb.mul (hcC.pow_const _)).aestronglyMeasurable
  have hre (z : ℂ) (hz : z.re < 3/2) : Q/4 ≤ ((Q : ℂ) * (1 - z/2)).re := by
    rw [exponent_re]; nlinarith
  have hbd (z : ℂ) (hz : z.re < 3/2) (y : ℝ) :
      ‖b y * (c y : ℂ) ^ ((Q : ℂ) * (1 - z/2))‖ ≤ 1 := by
    have hr := hre z hz
    rw [norm_mul, norm_cpow_nonneg_base _ (h0 y) _ (by linarith)]
    exact mul_le_one₀ (hb1 y) (Real.rpow_nonneg (h0 y) _)
      (Real.rpow_le_one (h0 y) (h1 y) (by linarith))
  let D : ℂ → ℝ → ℂ := fun z y => b y * ((c y : ℂ) ^ ((Q : ℂ) * (1 - z/2)) *
    Complex.log (c y) * ((Q : ℂ) * (-(1/2))))
  have hball (z : ℂ) (hz' : z ∈ Metric.ball z₀ (3/2 - z₀.re)) : z.re < 3/2 := by
    have h2 := (Complex.abs_re_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.mp hz')
    rw [Complex.sub_re] at h2
    linarith [(abs_lt.mp h2).2]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := μ)
    (F := fun z y => b y * (c y : ℂ) ^ ((Q : ℂ) * (1 - z/2))) (F' := D) (x₀ := z₀)
    (bound := fun _ => 4/Q * (Q * (1/2))) (sub_pos.mpr hz)
    (Eventually.of_forall hm)
    ((integrable_const (1 : ℝ)).mono' (hm z₀) (ae_of_all _ (hbd z₀ hz)))
    ((hb.mul (((hcC.pow_const _).mul (Complex.measurable_log.comp hcC)).mul_const
        _)).aestronglyMeasurable)
    (ae_of_all _ fun y z hz' => ?_) (integrable_const _) (ae_of_all _ fun y z hz' => ?_)
  · exact key.2.differentiableAt
  · have hr := hre z (hball z hz')
    have hlog : ‖(c y : ℂ) ^ ((Q : ℂ) * (1 - z/2)) * Complex.log (c y)‖ ≤ 4/Q := by
      by_cases hc0 : c y = 0
      · rw [hc0]; simp; positivity
      have hcp : 0 < c y := lt_of_le_of_ne (h0 y) (Ne.symm hc0)
      rw [norm_mul, norm_cpow_nonneg_base _ (h0 y) _ (by linarith), ← Complex.ofReal_log (h0 y),
        Complex.norm_real, Real.norm_eq_abs]
      have hl := Real.abs_log_mul_self_rpow_lt (c y) (Q/4) hcp (h1 y) (by positivity)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (h0 y) _)] at hl
      calc
        _ ≤ c y ^ (Q/4) * |Real.log (c y)| :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hcp (h1 y) hr) (abs_nonneg _)
        _ = |Real.log (c y)| * c y ^ (Q/4) := mul_comm _ _
        _ ≤ 1/(Q/4) := hl.le
        _ = 4/Q := by field_simp
    have hk : ‖((Q : ℂ) * (-(1/2)))‖ = Q * (1/2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ.le]; norm_num
    dsimp only [D]
    rw [norm_mul, norm_mul, hk]
    calc
      _ ≤ 1 * (4/Q * (Q * (1/2))) := by
        apply mul_le_mul (hb1 y) _ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := one_mul _
  · have hr := hre z (hball z hz')
    have hne : (Q : ℂ) * (1 - z/2) ≠ 0 := by
      intro he; rw [he] at hr; simp at hr; linarith
    have hd : HasDerivAt (fun z : ℂ => (Q : ℂ) * (1 - z/2)) ((Q : ℂ) * (-(1/2))) z :=
      (((hasDerivAt_id z).div_const 2).const_sub 1).const_mul _
    exact (hd.const_cpow (Or.inr hne)).const_mul _

/-- Real Cauchy–Schwarz for bounded measurable functions on a finite measure space. -/
theorem cs_bound {μ : Measure ℝ} [IsFiniteMeasure μ] (f g : ℝ → ℂ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ‖∫ y, f y * g y ∂μ‖ ≤ (∫ y, ‖f y‖ ^ 2 ∂μ) ^ (1/2 : ℝ) * (∫ y, ‖g y‖ ^ 2 ∂μ) ^ (1/2 : ℝ) := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun y => ‖f y‖) (g := fun y => ‖g y‖) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => norm_nonneg _) (by simpa using hf.norm) (by simpa using hg.norm)
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  simpa only [Real.rpow_two] using hh

theorem fourier_HY_finite_interior (hh : 0 < h) (p q : Exponent) (hp1 : 1 < p) (hp2 : p < 2)
    (he : conjugate p q) (a : Seq) (ha : finSupp a) :
    freqNorm h q (F h a) ≤ seqNorm h p a := by
  have hpt : p ≠ ⊤ := (hp2.trans (by norm_num)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le he.2.1).ne'
  set P := p.toReal with hPdef
  set Q := q.toReal with hQdef
  have hP1 : 1 < P := by
    have := (ENNReal.toReal_lt_toReal (by norm_num) hpt).mpr hp1
    simpa using this
  have hP2 : P < 2 := by
    have := (ENNReal.toReal_lt_toReal hpt (by norm_num)).mpr hp2
    simpa using this
  have hP0 : 0 < P := by linarith
  have hrec : P⁻¹ + Q⁻¹ = 1 := he.2.2
  have hPi : P⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP1
  have hPi2 : 1/2 < P⁻¹ := by rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hP0).mpr hP2
  have hQi : 0 < Q⁻¹ := by linarith
  have hQ0 : 0 < Q := inv_pos.mp hQi
  have hqt : q ≠ ⊤ := by intro hq; rw [hQdef, hq] at hQ0; simp at hQ0
  have hQP : Q * P⁻¹ = Q - 1 := by
    have : Q * (P⁻¹ + Q⁻¹) = Q := by rw [hrec, mul_one]
    rw [mul_add, mul_inv_cancel₀ hQ0.ne'] at this; linarith
  have ha1 := finSupp_l1 h hh a ha
  have hsum := (l1_iff_summable h hh a).mp ha1
  let μ := frequencyMeasure h
  let u := F h a
  have huc : Continuous u := F_continuous h hh a ha1
  let B : ℝ := h * ∑' n, ‖a n‖ + 1
  have hB : 0 < B := by
    have : 0 ≤ h * ∑' n, ‖a n‖ := mul_nonneg hh.le (tsum_nonneg fun _ => norm_nonneg _)
    dsimp [B]; linarith
  have huB (y : ℝ) : ‖u y‖ ≤ B := by
    have := F_point_bound h hh a ha1 y; dsimp [B]; linarith
  let c : ℝ → ℝ := fun y => ‖u y‖ / B
  have hc0 (y : ℝ) : 0 ≤ c y := div_nonneg (norm_nonneg _) hB.le
  have hc1 (y : ℝ) : c y ≤ 1 := (div_le_one hB).mpr (huB y)
  have hcc : Continuous c := huc.norm.div_const _
  let φ : ℝ → ℂ := fun y => (starRingEnd ℂ) (u y) / (‖u y‖ : ℂ)
  have hφm : Measurable φ :=
    (Complex.continuous_conj.comp huc).measurable.div
      (Complex.continuous_ofReal.comp huc.norm).measurable
  have hφ1 (y : ℝ) : ‖φ y‖ ≤ 1 := by
    simp only [φ, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  let s := ha.toFinset
  have hs (n : ℤ) (hn : n ∉ s) : a n = 0 := by simpa [s] using hn
  let α : ℂ → Seq := fun z n => (a n / (‖a n‖ : ℂ)) * (‖a n‖ : ℂ) ^ ((P : ℂ) * (1 - z/2))
  let g : ℂ → ℝ → ℂ := fun z y => φ y * (c y : ℂ) ^ ((Q : ℂ) * (1 - z/2))
  have hα0 (z : ℂ) (n : ℤ) (hn : n ∉ s) : α z n = 0 := by simp [α, hs n hn]
  have hαfin (z : ℂ) : finSupp (α z) := s.finite_toSet.subset fun n hn => by
    by_contra hc; exact hn (hα0 z n hc)
  have hα1 (z : ℂ) := finSupp_l1 h hh _ (hαfin z)
  have hgm (z : ℂ) : AEStronglyMeasurable (g z) μ :=
    (hφm.mul ((Complex.measurable_ofReal.comp hcc.measurable).pow_const _)).aestronglyMeasurable
  have hgn (z : ℂ) (hz : z.re ≤ 1) (y : ℝ) : ‖g z y‖ ≤ c y ^ (Q * (1 - z.re/2)) := by
    have hr : 0 < ((Q : ℂ) * (1 - z/2)).re := by rw [exponent_re]; nlinarith
    simp only [g]
    rw [norm_mul, norm_cpow_nonneg_base _ (hc0 y) _ hr, exponent_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hc0 y) _) (hφ1 y)
  have hg1 (z : ℂ) (hz : z.re ≤ 1) (y : ℝ) : ‖g z y‖ ≤ 1 :=
    (hgn z hz y).trans (Real.rpow_le_one (hc0 y) (hc1 y) (by nlinarith))
  have hαn (z : ℂ) (hz : z.re ≤ 1) (n : ℤ) : ‖α z n‖ ≤ ‖a n‖ ^ (P * (1 - z.re/2)) := by
    have hr : 0 < ((P : ℂ) * (1 - z/2)).re := by rw [exponent_re]; nlinarith
    simp only [α]
    rw [norm_mul, norm_cpow_nonneg_base _ (norm_nonneg _) _ hr, exponent_re]
    apply mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  let Φ : ℂ → ℂ := fun z => ∫ y, F h (α z) y * g z y ∂μ
  have hFsum (z : ℂ) (y : ℝ) : F h (α z) y =
      (h : ℂ) * ∑ n ∈ s, α z n * character (phase h y n) := by
    unfold F
    rw [tsum_eq_sum (s := s) (fun n hn => by rw [hα0 z n hn, zero_mul])]
  have hchi (n : ℤ) : Continuous (fun y => character (phase h y n)) := by
    unfold character phase; fun_prop
  have hint (z : ℂ) (hz : z.re ≤ 1) (n : ℤ) :
      Integrable (fun y => character (phase h y n) * g z y) μ := by
    apply (integrable_const (1 : ℝ)).mono' ((hchi n).aestronglyMeasurable.mul (hgm z))
    exact ae_of_all _ fun y => by
      rw [Pi.mul_apply, norm_mul, character_norm, one_mul]; exact hg1 z hz y
  have hΦsum (z : ℂ) (hz : z.re ≤ 1) : Φ z = (h : ℂ) * ∑ n ∈ s, α z n *
      ∫ y, (character (phase h y n) * φ y) * (c y : ℂ) ^ ((Q : ℂ) * (1 - z/2)) ∂μ := by
    have e1 : (fun y => F h (α z) y * g z y) = fun y =>
        (h : ℂ) * ∑ n ∈ s, α z n * (character (phase h y n) * g z y) := by
      funext y
      rw [hFsum, mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun n _ => by ring
    change ∫ y, F h (α z) y * g z y ∂μ = _
    rw [e1, integral_const_mul, integral_finset_sum _ (fun n _ => (hint z hz n).const_mul _)]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [g]; ring)
  -- holomorphy of the finite-sum representative
  let Ψ : ℂ → ℂ := fun z => (h : ℂ) * ∑ n ∈ s, α z n *
      ∫ y, (character (phase h y n) * φ y) * (c y : ℂ) ^ ((Q : ℂ) * (1 - z/2)) ∂μ
  have hΨd (z : ℂ) (hz : z.re < 3/2) : DifferentiableAt ℂ Ψ z := by
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.sum
    intro n _
    apply DifferentiableAt.mul
    · simp only [α]
      apply DifferentiableAt.const_mul
      have hne : (P : ℂ) * (1 - z/2) ≠ 0 := by
        intro h0
        have h1 := exponent_re P z
        rw [h0, Complex.zero_re] at h1; nlinarith
      have hd : HasDerivAt (fun z : ℂ => (P : ℂ) * (1 - z/2)) ((P : ℂ) * (-(1/2))) z :=
        (((hasDerivAt_id z).div_const 2).const_sub 1).const_mul _
      exact (hd.const_cpow (Or.inr hne)).differentiableAt
    · exact param_diff _ ((hchi n).measurable.mul hφm)
        (fun y => by rw [norm_mul, character_norm, one_mul]; exact hφ1 y)
        c hcc.measurable hc0 hc1 Q hQ0 z hz
  let A : ℝ := h * ∑' n, ‖a n‖ ^ P
  let G : ℝ := ∫ y, c y ^ Q ∂μ
  have hAs : A = h * ∑ n ∈ s, ‖a n‖ ^ P := by
    dsimp only [A]
    rw [tsum_eq_sum (s := s) (fun n hn => by rw [hs n hn, norm_zero, Real.zero_rpow hP0.ne'])]
  have hA0 : 0 ≤ A := mul_nonneg hh.le (tsum_nonneg fun _ => by positivity)
  have hG0 : 0 ≤ G := integral_nonneg fun y => Real.rpow_nonneg (hc0 y) _
  have hcQ : Integrable (fun y => c y ^ Q) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hcc.rpow_const fun _ =>
        Or.inr hQ0.le).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hc0 y) _)]
      exact Real.rpow_le_one (hc0 y) (hc1 y) hQ0.le
  have hFb (z : ℂ) (y : ℝ) : ‖F h (α z) y‖ ≤ h * ∑ n ∈ s, ‖α z n‖ := by
    rw [hFsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    apply mul_le_mul_of_nonneg_left _ hh.le
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, character_norm, mul_one]
  -- global bound on the closed strip
  let K : ℝ := (h * ∑ n ∈ s, (1 + ‖a n‖) ^ P) * μ.real univ
  have hK (z : ℂ) (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) : ‖Φ z‖ ≤ K := by
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun y => by
      rw [norm_mul]
      calc
        _ ≤ (h * ∑ n ∈ s, ‖α z n‖) * 1 :=
          mul_le_mul (hFb z y) (hg1 z hz1 y) (norm_nonneg _)
            (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        _ ≤ _ := by
          rw [mul_one]
          apply mul_le_mul_of_nonneg_left _ hh.le
          apply Finset.sum_le_sum
          intro n _
          refine (hαn z hz1 n).trans ?_
          have hn := norm_nonneg (a n)
          calc
            _ ≤ (1 + ‖a n‖) ^ (P * (1 - z.re/2)) :=
              Real.rpow_le_rpow hn (by linarith) (by nlinarith)
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  -- left edge
  have hleft (z : ℂ) (hz : z.re = 0) : ‖Φ z‖ ≤ A * G := by
    have hb (y : ℝ) : ‖F h (α z) y * g z y‖ ≤ A * c y ^ Q := by
      rw [norm_mul]
      apply mul_le_mul
      · refine (hFb z y).trans ?_
        rw [hAs]
        apply mul_le_mul_of_nonneg_left _ hh.le
        apply Finset.sum_le_sum
        intro n _
        simpa [hz] using hαn z (by linarith) n
      · simpa [hz] using hgn z (by linarith) y
      · exact norm_nonneg _
      · exact hA0
    calc
      _ ≤ ∫ y, A * c y ^ Q ∂μ := norm_integral_le_of_norm_le (hcQ.const_mul A) (ae_of_all _ hb)
      _ = _ := integral_const_mul _ _
  -- right edge
  have hright (z : ℂ) (hz : z.re = 1) : ‖Φ z‖ ≤ A ^ (1/2 : ℝ) * G ^ (1/2 : ℝ) := by
    have hFm : MemLp (F h (α z)) 2 μ := (F_frequency_bound h hh 2 _ (hα1 z)).1
    have hgmem : MemLp (g z) 2 μ := MemLp.of_bound (hgm z) 1 (ae_of_all _ (hg1 z hz.le))
    refine (cs_bound _ _ hFm hgmem).trans ?_
    have hsq (x : ℝ) (hx : 0 ≤ x) (R : ℝ) : (x ^ (R * (1 - 1/2))) ^ 2 = x ^ R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring
    apply mul_le_mul
    · apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (by norm_num)
      have hn := congrArg ENNReal.toReal (fourier_two h hh (α z) (hα1 z))
      have hz2 := finSupp_mem h hh 2 (by norm_num) (α z) (hαfin z)
      have e1 : ∫ y, ‖F h (α z) y‖ ^ 2 ∂μ = h * ∑' n, ‖α z n‖ ^ 2 := by
        have hs2 : (seqNorm h 2 (α z)).toReal = Real.rpow (h * ∑' n, ‖α z n‖ ^ 2) (1/2) := by
          have := seq_norm_finite h hh 2 (by norm_num) (by norm_num) (α z) hz2
          simpa [recip] using this
        have hf2 : (freqNorm h 2 (F h (α z))).toReal =
            Real.rpow (∫ y, ‖F h (α z) y‖ ^ 2 ∂μ) (1/2) := by
          rw [freqNorm, hFm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
            ENNReal.toReal_ofReal (by positivity)]
          simp
        rw [hs2, hf2] at hn
        exact (Real.rpow_left_inj (integral_nonneg fun _ => by positivity)
          (mul_nonneg hh.le (tsum_nonneg fun _ => by positivity)) (by norm_num)).mp hn
      rw [e1, tsum_eq_sum (s := s) (fun n hn => by rw [hα0 z n hn]; simp), hAs]
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Finset.sum_le_sum
      intro n _
      have := pow_le_pow_left₀ (norm_nonneg _) (hαn z hz.le n) 2
      rwa [hz, hsq _ (norm_nonneg _)] at this
    · apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (by norm_num)
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hcQ
      exact ae_of_all _ fun y => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hgn z hz.le y) 2
        rwa [hz, hsq _ (hc0 y)] at this
    · exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
    · exact Real.rpow_nonneg hA0 _
  -- interpolation
  let θ : ℝ := 2 - 2 * P⁻¹
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hθe : 1 - (θ : ℂ)/2 = ((P⁻¹ : ℝ) : ℂ) := by dsimp [θ]; push_cast; ring
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Ψ
    (z := (θ : ℂ)) (a := A * G) (b := A ^ (1/2 : ℝ) * G ^ (1/2 : ℝ))
    (by simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0, hθ1])
    (by
      apply DifferentiableOn.diffContOnCl
      intro z hz
      have hz' : z.re ≤ 1 := by
        have hsub : closure (Complex.HadamardThreeLines.verticalStrip 0 1) ⊆ {z : ℂ | z.re ≤ 1} :=
          closure_minimal (fun w hw => hw.2.le) (isClosed_le Complex.continuous_re continuous_const)
        exact hsub hz
      exact (hΨd z (by linarith)).differentiableWithinAt)
    (by
      refine ⟨K, ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      change ‖Ψ z‖ ≤ K
      rw [show Ψ z = Φ z from (hΦsum z hz.2).symm]
      exact hK z hz.1 hz.2)
    (fun z hz => by
      have hz0 : z.re = 0 := hz
      rw [show Ψ z = Φ z from (hΦsum z (by linarith)).symm]; exact hleft z hz0)
    (fun z hz => by
      have hz1 : z.re = 1 := hz
      rw [show Ψ z = Φ z from (hΦsum z hz1.le).symm]; exact hright z hz1)
  rw [show Ψ (θ : ℂ) = Φ θ from (hΦsum _ (by simpa using hθ1)).symm, Complex.ofReal_re] at h3
  have hαθ : α (θ : ℂ) = a := by
    funext n
    simp only [α]
    rw [hθe, ← Complex.ofReal_mul, mul_inv_cancel₀ hP0.ne', Complex.ofReal_one, Complex.cpow_one]
    by_cases hn : a n = 0
    · simp [hn]
    · exact div_mul_cancel₀ _ (by simpa using hn)
  have hval : Φ (θ : ℂ) = ((B * G : ℝ) : ℂ) := by
    change ∫ y, F h (α θ) y * g θ y ∂μ = _
    have e : (fun y => F h (α θ) y * g θ y) = fun y => ((B * c y ^ Q : ℝ) : ℂ) := by
      funext y
      rw [hαθ]
      simp only [g]
      rw [hθe, ← Complex.ofReal_mul, hQP, ← Complex.ofReal_cpow (hc0 y)]
      by_cases hy : u y = 0
      · have : c y = 0 := by simp [c, hy]
        rw [this, Real.zero_rpow hQ0.ne']
        change u y * _ = _
        rw [hy]; simp
      · have hup : 0 < ‖u y‖ := norm_pos_iff.mpr hy
        have hcp : 0 < c y := div_pos hup hB
        have e1 : u y * φ y = (‖u y‖ : ℂ) := by
          simp only [φ]
          rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have : (‖u y‖ : ℂ) ≠ 0 := by exact_mod_cast hup.ne'
          push_cast; field_simp; ring
        have e2 : ‖u y‖ = B * c y := by dsimp [c]; field_simp
        change u y * (φ y * _) = _
        rw [← mul_assoc, e1, ← Complex.ofReal_mul]
        congr 1
        rw [e2, mul_assoc]
        congr 1
        nth_rewrite 1 [← Real.rpow_one (c y)]
        rw [← Real.rpow_add hcp]; congr 1; ring
    rw [e, integral_complex_ofReal, integral_const_mul]
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hB.le hG0)] at h3
  have hAG : (A*G) ^ (1-θ) * (A ^ (1/2 : ℝ) * G ^ (1/2 : ℝ)) ^ θ = A ^ P⁻¹ * G ^ P⁻¹ := by
    rw [← Real.mul_rpow hA0 hG0, ← Real.rpow_mul (mul_nonneg hA0 hG0),
      ← Real.rpow_add_of_nonneg (mul_nonneg hA0 hG0) (by linarith) (by linarith),
      ← Real.mul_rpow hA0 hG0]
    congr 1; dsimp [θ]; ring
  rw [hAG] at h3
  have hfinal : B * G ^ Q⁻¹ ≤ A ^ P⁻¹ := by
    by_cases hGz : G = 0
    · rw [hGz, Real.zero_rpow hQi.ne', mul_zero]; exact Real.rpow_nonneg hA0 _
    have hGp : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hGz)
    have hGP : 0 < G ^ P⁻¹ := Real.rpow_pos_of_pos hGp _
    apply le_of_mul_le_mul_right _ hGP
    rw [mul_assoc, ← Real.rpow_add hGp, add_comm Q⁻¹, hrec, Real.rpow_one]
    exact h3
  -- translate back to the norms
  have hum : MemLp u q μ := (F_frequency_bound h hh q a ha1).1
  have hap := finSupp_mem h hh p hp1.le a ha
  apply (ENNReal.toReal_le_toReal hum.2.ne hap.2.ne).mp
  have hsn := seq_norm_finite h hh p hp1.le hpt a hap
  change (seqNorm h p a).toReal = A ^ P⁻¹ at hsn
  change (freqNorm h q u).toReal ≤ (seqNorm h p a).toReal
  rw [hsn, freqNorm, hum.eLpNorm_eq_integral_rpow_norm hq0 hqt,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  have e : ∫ y, ‖u y‖ ^ Q ∂μ = B ^ Q * G := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [← Real.mul_rpow hB.le (hc0 y)]
      congr 1; dsimp [c]; field_simp
  change (∫ y, ‖u y‖ ^ Q ∂μ) ^ Q⁻¹ ≤ _
  rw [e, Real.mul_rpow (by positivity) hG0, ← Real.rpow_mul hB.le, mul_inv_cancel₀ hQ0.ne',
    Real.rpow_one]
  exact hfinal

end

end HFLean
