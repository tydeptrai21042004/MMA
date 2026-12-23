/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Equations.Multipliers
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Regularity in time of the kernels

The kernels `K_t`, `J_t` and `G_t` are inverse Fourier transforms of multipliers that are smooth and
`2π/h`-periodic in `y`. As in the proof of Theorem 5.1 of the paper, two integrations by parts give
the bound `O(n⁻²)` for their coefficients, uniformly on compact time intervals and also for the time
derivatives, and dominated convergence gives differentiability in time in the norm of `ℓ¹(T_h)`.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

/-! ### Uniform bounds for the coefficients -/

/-- The partial derivative in `y` of a function of `(t, y)`. -/
theorem partial_deriv (N : ℝ × ℝ → ℂ) (n : ℕ∞) (hN : ContDiff ℝ (n + 1) N) :
    ∃ D : ℝ × ℝ → ℂ, ContDiff ℝ n D ∧ ∀ t y, HasDerivAt (fun x => N (t, x)) (D (t, y)) y := by
  refine ⟨fun z => fderiv ℝ N z (0, 1), (hN.fderiv_right le_rfl).clm_apply contDiff_const,
    fun t y => ?_⟩
  have h1 : HasFDerivAt N (fderiv ℝ N (t, y)) (t, y) :=
    (hN.differentiable (by simp) _).hasFDerivAt
  exact h1.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))

theorem second_partial_continuous (N : ℝ × ℝ → ℂ) (hN : ContDiff ℝ 2 N) :
    Continuous (fun z : ℝ × ℝ => deriv (deriv (fun x => N (z.1, x))) z.2) := by
  obtain ⟨D, hD, h1⟩ := partial_deriv N 1 (by simpa [one_add_one_eq_two] using hN)
  obtain ⟨E, hE, h2⟩ := partial_deriv D 0 (by simpa using hD)
  have e (z : ℝ × ℝ) : deriv (deriv (fun x => N (z.1, x))) z.2 = E z := by
    have e1 : deriv (fun x => N (z.1, x)) = fun x => D (z.1, x) := funext fun y => (h1 z.1 y).deriv
    rw [e1, (h2 z.1 z.2).deriv]
  simp_rw [e]
  exact hE.continuous

theorem slice_contDiff (N : ℝ × ℝ → ℂ) (hN : ContDiff ℝ 2 N) (t : ℝ) :
    ContDiff ℝ 2 (fun y => N (t, y)) := hN.comp (contDiff_const.prodMk contDiff_id)

/-- Integration by parts gives a summable bound for the coefficients, uniformly for `t` in a compact
interval. -/
theorem coefficient_bound (hh : 0 < h) (N : ℝ × ℝ → ℂ) (hN : ContDiff ℝ 2 N)
    (hp : ∀ t, Function.Periodic (fun y => N (t, y)) (2 * Real.pi / h)) (T : ℝ) :
    ∃ b : ℤ → ℝ, Summable b ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ n, ‖inverseF h (fun y => N (t, y)) n‖ ≤ b n := by
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ band h) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hcomp.exists_bound_of_continuousOn hN.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hcomp.exists_bound_of_continuousOn
    (second_partial_continuous N hN).continuousOn
  let L : ℝ := (volume (band h)).toReal
  have hfin : volume (band h) < ⊤ := isCompact_Icc.measure_lt_top
  have hint (f : ℝ → ℂ) (C : ℝ) (hf : ∀ y ∈ band h, ‖f y‖ ≤ C) :
      ∫ y in band h, ‖f y‖ ≤ C * L := by
    have := norm_setIntegral_le_of_norm_le_const (f := fun y => ‖f y‖) hfin
      (fun y hy => by simpa using hf y hy)
    exact (le_abs_self _).trans this
  let c : ℝ := C₂ * L / (2 * Real.pi * h ^ 2)
  refine ⟨fun n => c * (1 / (n : ℝ) ^ 2) + if n = 0 then 1 / (2 * Real.pi) * (C₀ * L) else 0,
    ?_, fun t ht n => ?_⟩
  · apply (((Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)).mul_left c).add
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [hn]
  · by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        mul_zero, if_true, zero_add]
      refine (inverse_zero_bound h _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact hint _ C₀ fun y hy => hC₀ (t, y) ⟨ht, hy⟩
    · simp only [if_neg hn, add_zero]
      refine (inverse_decay h hh _ (slice_contDiff N hN t) (hp t) n hn).trans ?_
      have h1 := hint _ C₂ fun y hy => hC₂ (t, y) ⟨ht, hy⟩
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      calc
        _ ≤ C₂ * L / (2 * Real.pi * ((n : ℝ) * h) ^ 2) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        _ = _ := by simp only [c]; field_simp; left; ring

/-! ### Dominated convergence -/

/-- Dominated convergence in `ℓ¹(T_h)`. -/
theorem l1_dominated (hh : 0 < h) {l : Filter ℝ} (x : ℝ → Seq) (b : ℤ → ℝ) (hb : Summable b)
    (hx : ∀ n, Tendsto (fun s => x s n) l (𝓝 0)) (hbd : ∀ᶠ s in l, ∀ n, ‖x s n‖ ≤ b n) :
    Tendsto (fun s => seqNorm h 1 (x s)) l (𝓝 0) := by
  have h1 : Tendsto (fun s => ∑' n, ‖x s n‖) l (𝓝 (∑' _ : ℤ, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence hb (fun n => by simpa using (hx n).norm)
      (by filter_upwards [hbd] with s hs n; simpa using hs n)
  rw [tsum_zero] at h1
  have h2 := ENNReal.tendsto_ofReal (h1.const_mul h)
  rw [mul_zero, ENNReal.ofReal_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hbd] with s hs
  have hsum : Summable (fun n => ‖x s n‖) := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hs
  rw [seqNorm_one, ENNReal.ofReal_mul hh.le,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]

theorem continuous_integrable (V : Spectrum) (hV : Continuous V) :
    Integrable V (frequencyMeasure h) :=
  Integrable.smul_measure (hV.continuousOn.integrableOn_compact isCompact_Icc)
    ENNReal.ofReal_ne_top

/-- The coefficients depend continuously on time. -/
theorem coefficient_continuous (N : ℝ × ℝ → ℂ) (hN : Continuous N) (n : ℤ) :
    Continuous (fun t => inverseF h (fun y => N (t, y)) n) := by
  unfold inverseF frequencyMeasure
  simp_rw [integral_smul_measure]
  apply Continuous.const_smul
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  unfold phase
  have h1 : Continuous (fun z : ℝ × ℝ => N (z.1, z.2)) := hN
  exact h1.mul (by fun_prop)

/-- Differentiation of the coefficients under the integral sign. -/
theorem coefficient_deriv (N N' : ℝ × ℝ → ℂ) (hN : Continuous N) (hN' : Continuous N')
    (hd : ∀ t y, HasDerivAt (fun s => N (s, y)) (N' (t, y)) t) (t : ℝ) (n : ℤ) :
    HasDerivAt (fun s => inverseF h (fun y => N (s, y)) n) (inverseF h (fun y => N' (t, y)) n)
      t := by
  have hE : Continuous (fun y : ℝ => Complex.exp (Complex.I * (phase h y n : ℂ))) := by
    unfold phase; fun_prop
  have hEn (y : ℝ) : ‖Complex.exp (Complex.I * (phase h y n : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  have hs (s : ℝ) : Continuous (fun y => N (s, y)) := hN.comp (by fun_prop)
  have hs' (s : ℝ) : Continuous (fun y => N' (s, y)) := hN'.comp (by fun_prop)
  have hcomp : IsCompact (Icc (t - 1) (t + 1) ×ˢ band h) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hN'.continuousOn
  have hband : ∀ᵐ y ∂frequencyMeasure h, y ∈ band h :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := frequencyMeasure h)
    (F := fun s y => N (s, y) * Complex.exp (Complex.I * (phase h y n : ℂ)))
    (F' := fun s y => N' (s, y) * Complex.exp (Complex.I * (phase h y n : ℂ)))
    (x₀ := t) (bound := fun _ => C) (ε := 1) one_pos
    (Eventually.of_forall fun s => ((hs s).mul hE).aestronglyMeasurable)
    (continuous_integrable h _ ((hs t).mul hE)) ((hs' t).mul hE).aestronglyMeasurable
    (by
      filter_upwards [hband] with y hy s hsb
      rw [norm_mul, hEn, mul_one]
      apply hC (s, y)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hsb
      exact ⟨⟨by linarith [hsb.1], by linarith [hsb.2]⟩, hy⟩)
    (integrable_const C)
    (ae_of_all _ fun y s _ => (hd s y).mul_const _)
  exact this.2

/-- Continuity in time of the kernel, in the norm of `ℓ¹(T_h)`. -/
theorem kernel_continuous (hh : 0 < h) (N : ℝ × ℝ → ℂ) (hN : ContDiff ℝ 2 N)
    (hp : ∀ t, Function.Periodic (fun y => N (t, y)) (2 * Real.pi / h)) (T : ℝ) :
    normContinuous h 1 T (fun t => inverseF h (fun y => N (t, y))) := by
  obtain ⟨b, hb, hbd⟩ := coefficient_bound h hh N hN hp T
  refine ⟨fun t _ => smooth_periodic_inverse_l1 h hh _ (slice_contDiff N hN t) (hp t),
    fun t ht => l1_dominated h hh _ (fun n => 2 * b n) (hb.mul_left 2) (fun n => ?_) ?_⟩
  · have h1 := ((coefficient_continuous h N hN.continuous n).tendsto t).sub_const
      (inverseF h (fun y => N (t, y)) n)
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs n
    rw [Pi.sub_apply]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ b n + b n := add_le_add (hbd s hs n) (hbd t ht n)
      _ = _ := by ring

/-- Differentiability in time of the kernel, in the norm of `ℓ¹(T_h)`. -/
theorem kernel_C1 (hh : 0 < h) (N N' : ℝ × ℝ → ℂ) (hN : ContDiff ℝ 2 N) (hN' : ContDiff ℝ 2 N')
    (hp : ∀ t, Function.Periodic (fun y => N (t, y)) (2 * Real.pi / h))
    (hp' : ∀ t, Function.Periodic (fun y => N' (t, y)) (2 * Real.pi / h))
    (hd : ∀ t y, HasDerivAt (fun s => N (s, y)) (N' (t, y)) t) (T : ℝ) :
    C1Path h 1 T (fun t => inverseF h (fun y => N (t, y)))
      (fun t => inverseF h (fun y => N' (t, y))) := by
  refine ⟨kernel_continuous h hh N hN hp T, kernel_continuous h hh N' hN' hp' T, fun t ht => ?_⟩
  obtain ⟨b, hb, hbd⟩ := coefficient_bound h hh N' hN' hp' T
  have hderiv := coefficient_deriv h N N' hN.continuous hN'.continuous hd
  refine l1_dominated h hh _ (fun n => 2 * b n) (hb.mul_left 2) (fun n => ?_) ?_
  · have h1 := (hasDerivAt_iff_tendsto_slope.mp (hderiv t n)).sub_const
      (inverseF h (fun y => N' (t, y)) n)
    rw [sub_self] at h1
    refine (h1.mono_left (nhdsWithin_mono _ fun s hs => hs.2)).congr fun s => ?_
    simp only [slope_def_module, Complex.real_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_inv]
  · filter_upwards [self_mem_nhdsWithin] with s hs n
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => inverseF h (fun y => N (s, y)) n)
      (f' := fun s => inverseF h (fun y => N' (s, y)) n) (C := b n)
      (fun s _ => (hderiv s n).hasDerivWithinAt) (fun s hs => hbd s hs n) (convex_Icc 0 T) ht hs.1
    have hst : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs.2)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ ≤ ‖(((s - t : ℝ) : ℂ))⁻¹ * (inverseF h (fun y => N (s, y)) n -
          inverseF h (fun y => N (t, y)) n)‖ + ‖inverseF h (fun y => N' (t, y)) n‖ :=
        norm_sub_le _ _
      _ ≤ b n + b n := by
        apply add_le_add _ (hbd t ht n)
        rw [norm_mul, norm_inv, Complex.norm_real, inv_mul_le_iff₀ hst, mul_comm]
        exact hmv
      _ = _ := by ring

/-! ### The kernels and the discrete Laplacian -/

/-- The Laplacian corresponds to the multiplier `-w²`. -/
theorem laplacian_inverseF (hh : 0 < h) (V : Spectrum) (hV : Continuous V) :
    laplacian h (inverseF h V) = inverseF h (fun y => -((w h y : ℝ) : ℂ) ^ 2 * V y) := by
  have hE (n : ℤ) : Continuous (fun y : ℝ => Complex.exp (Complex.I * (phase h y n : ℂ))) := by
    unfold phase; fun_prop
  have hI (n : ℤ) : Integrable (fun y => V y * Complex.exp (Complex.I * (phase h y n : ℂ)))
      (frequencyMeasure h) := continuous_integrable h _ (hV.mul (hE n))
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  funext n
  unfold laplacian
  simp only [inverseF]
  have s1 := integral_sub (hI (n+1)) ((hI n).const_mul 2)
  have s2 := integral_add ((hI (n+1)).sub ((hI n).const_mul 2)) (hI (n-1))
  simp only [Pi.sub_apply] at s2
  rw [← integral_const_mul, ← s1, ← s2, ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  have e1 : Complex.exp (Complex.I * (phase h y (n+1) : ℂ)) =
      Complex.exp (Complex.I * (phase h y n : ℂ)) * Complex.exp (((h*y : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [phase]; push_cast; ring
  have e2 : Complex.exp (Complex.I * (phase h y (n-1) : ℂ)) =
      Complex.exp (Complex.I * (phase h y n : ℂ)) *
        Complex.exp (((-(h*y) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [phase]; push_cast; ring
  have ec : Real.cos (h*y) = 1 - 2*(Real.sin (y*h/2))^2 := by
    rw [show h*y = 2*(y*h/2) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (y*h/2)]
  have e3 : Complex.exp (((h*y : ℝ) : ℂ) * Complex.I) - 2 +
      Complex.exp (((-(h*y) : ℝ) : ℂ) * Complex.I) = -((h : ℂ)^2 * ((w h y : ℝ) : ℂ)^2) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, ec]
    unfold w
    push_cast
    field_simp
    ring
  rw [e1, e2, div_eq_iff (pow_ne_zero 2 hhC)]
  linear_combination (V y * Complex.exp (Complex.I * (phase h y n : ℂ))) * e3

/-- Fourier inversion for smooth periodic multipliers. -/
theorem F_inverseF (hh : 0 < h) (V : Spectrum) (hs : ContDiff ℝ 2 V)
    (hp : Function.Periodic V (2 * Real.pi / h)) : F h (inverseF h V) = V := by
  have hk := smooth_periodic_inverse_l1 h hh V hs hp
  have hUc := F_continuous h hh _ hk
  let D : Spectrum := F h (inverseF h V) - V
  have hDc : Continuous D := hUc.sub hs.continuous
  have hDp : Function.Periodic D (2 * Real.pi / h) := by
    intro y
    have e : F h (inverseF h V) (y + 2 * Real.pi / h) = F h (inverseF h V) y := by
      unfold F
      congr 1
      apply tsum_congr
      intro n
      congr 1
      unfold character
      have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      have e' : -Complex.I * (phase h (y + 2 * Real.pi / h) n : ℂ) =
          -Complex.I * (phase h y n : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [phase]; push_cast; field_simp; ring
      rw [e', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [D, Pi.sub_apply, e, hp y]
  have hband : ∀ᵐ y ∂frequencyMeasure h, y ∈ band h :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := band h) hDc.continuousOn
  have hDm : InFreq h 2 D := MemLp.of_bound hDc.aestronglyMeasurable C
    (by filter_upwards [hband] with y hy using hC y hy)
  have hz : inverseF h D = 0 := by
    rw [inverseF_sub h _ _ (continuous_integrable h _ hUc) (continuous_integrable h _ hs.continuous),
      inverse_fourier h hh _ hk, sub_self]
  have hae := ae_zero_of_inverseF_zero h hh D hDm hz
  have haev : ∀ᵐ y ∂volume.restrict (band h), D y = 0 :=
    (Measure.ae_smul_measure_iff (by positivity :
      ENNReal.ofReal (1/(2*Real.pi)) ≠ 0)).mp hae
  have hI : EqOn D (fun _ => 0) (Ioo (-Real.pi/h) (Real.pi/h)) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self haev)
      isOpen_Ioo hDc.continuousOn continuous_const.continuousOn
  have hlt : -Real.pi/h < Real.pi/h := band_lt h hh
  have hcl : ∀ y ∈ Icc (-Real.pi/h) (Real.pi/h), D y = 0 := by
    intro y hy
    rw [← closure_Ioo hlt.ne] at hy
    exact closure_minimal (fun y hy => hI hy) (isClosed_eq hDc continuous_const) hy
  funext y
  obtain ⟨z, hz, e⟩ := hDp.exists_mem_Ico (by positivity) y (-Real.pi/h)
  have h1 : D y = 0 := by
    rw [e]
    refine hcl z ⟨hz.1, hz.2.le.trans_eq ?_⟩
    ring
  exact sub_eq_zero.mp h1

/-! ### Joint smoothness and time derivatives of the multipliers -/

theorem w_contDiff_joint : ContDiff ℝ 2 (fun z : ℝ × ℝ => w h z.2) :=
  (w_contDiff h).comp contDiff_snd

theorem w_sq_contDiff_joint : ContDiff ℝ 2 (fun z : ℝ × ℝ => -((w h z.2 : ℝ) : ℂ) ^ 2) :=
  ((Complex.ofRealCLM.contDiff.comp (w_contDiff_joint h)).pow 2).neg

theorem heat_contDiff_joint (κ : ℝ) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => heatMultiplier h κ z.1 z.2) := by
  unfold heatMultiplier
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
    ((contDiff_const.mul contDiff_fst).mul ((w_contDiff_joint h).pow 2)))

theorem waveCos_contDiff_joint (c : ℝ) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => waveCos h c z.1 z.2) := by
  unfold waveCos
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
    ((contDiff_const.mul (w_contDiff_joint h)).mul contDiff_fst))

theorem waveSin_contDiff_joint (c : ℝ) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => waveSin h c z.1 z.2) := by
  let s : ℂ → ℂ := dslope Complex.sin 0
  have hs : Differentiable ℂ s := by
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope (s := Set.univ) (c := (0 : ℂ))
      univ_mem).mpr Complex.differentiable_sin.differentiableOn
  have hs' : ContDiff ℝ 2 s := (hs.contDiff (n := 2)).restrict_scalars ℝ
  have he : (fun z : ℝ × ℝ => waveSin h c z.1 z.2) =
      fun z => (z.1 : ℂ) * s ((c * w h z.2 * z.1 : ℝ) : ℂ) :=
    funext fun z => congrFun (waveSin_eq h c z.1) z.2
  rw [he]
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hs'.comp
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (w_contDiff_joint h)).mul contDiff_fst)))

theorem heatMultiplier_deriv (κ y s : ℝ) :
    HasDerivAt (fun s => heatMultiplier h κ s y)
      ((κ : ℂ) * (-((w h y : ℝ) : ℂ) ^ 2 * heatMultiplier h κ s y)) s := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-κ * s * (w h y)^2))
      (Real.exp (-κ * s * (w h y)^2) * (-κ * 1 * (w h y)^2)) s :=
    (((hasDerivAt_id s).const_mul (-κ)).mul_const _).exp
  convert hd.ofReal_comp using 1
  simp only [heatMultiplier]
  push_cast; ring

theorem waveSin_deriv (c y s : ℝ) :
    HasDerivAt (fun s => waveSin h c s y) (waveCos h c s y) s := by
  by_cases hy : c * w h y = 0
  · have e : (fun s => waveSin h c s y) = fun s : ℝ => (s : ℂ) := by
      funext s; simp [waveSin, hy]
    rw [e]
    have := (hasDerivAt_id s).ofReal_comp
    simpa [waveCos, hy] using this
  · have e : (fun s => waveSin h c s y) =
        fun s : ℝ => ((Real.sin (c * w h y * s) / (c * w h y) : ℝ) : ℂ) := by
      funext s; simp [waveSin, hy]
    rw [e]
    have hd := ((((hasDerivAt_id s).const_mul (c * w h y)).sin).div_const (c * w h y)).ofReal_comp
    convert hd using 1
    simp only [waveCos, id]
    congr 1
    field_simp

theorem waveCos_deriv (c y s : ℝ) :
    HasDerivAt (fun s => waveCos h c s y) (-((c * w h y : ℝ) : ℂ)^2 * waveSin h c s y) s := by
  have hd := (((hasDerivAt_id s).const_mul (c * w h y)).cos).ofReal_comp
  convert hd using 1
  by_cases hy : c * w h y = 0
  · simp [waveSin, hy]
  · simp only [waveSin, if_neg hy, id]
    have hyC : ((c * w h y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy
    push_cast at hyC ⊢
    field_simp
    ring

theorem inverseF_const_mul (z : ℂ) (V : Spectrum) :
    inverseF h (fun y => z * V y) = z • inverseF h V := by
  funext n
  simp only [inverseF, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem w_sq_periodic (hh : 0 < h) (V : Spectrum) (hV : Function.Periodic V (2 * Real.pi / h)) :
    Function.Periodic (fun y => -((w h y : ℝ) : ℂ) ^ 2 * V y) (2 * Real.pi / h) := by
  intro y
  simp only [w_shift h hh, hV y]
  push_cast; ring

end

end HFLean
