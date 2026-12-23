/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Equations.Wave

/-!
# The heat equation on `T_h`

Theorem 5.2 and Remark 7.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

/-- The Fourier transform of the heat kernel. -/
theorem heat_kernel_transform (hh : 0 < h) (κ t : ℝ) : F h (G h κ t) = heatMultiplier h κ t :=
  F_inverseF h hh _ (heatMultiplier_contDiff h κ t) (heatMultiplier_periodic h hh κ t)

/-- The integration-by-parts argument for the wave kernels, applied to the heat kernel. -/
theorem heat_kernel_norm_derivative (hh : 0 < h) (T κ : ℝ) (_hT : 0 < T) (_hk : 0 < κ) :
    C1Path h 1 T (G h κ) (fun t => (κ : ℂ) • laplacian h (G h κ t)) := by
  let N : ℝ × ℝ → ℂ := fun z => heatMultiplier h κ z.1 z.2
  let N' : ℝ × ℝ → ℂ := fun z => (κ : ℂ) * (-((w h z.2 : ℝ) : ℂ) ^ 2 * N z)
  have hN : ContDiff ℝ 2 N := heat_contDiff_joint h κ
  have hN' : ContDiff ℝ 2 N' := contDiff_const.mul ((w_sq_contDiff_joint h).mul hN)
  have pN (t : ℝ) : Function.Periodic (fun y => N (t, y)) (2 * Real.pi / h) :=
    heatMultiplier_periodic h hh κ t
  have pN' (t : ℝ) : Function.Periodic (fun y => N' (t, y)) (2 * Real.pi / h) := fun y =>
    congrArg ((κ : ℂ) * ·) (w_sq_periodic h hh _ (pN t) y)
  have key := kernel_C1 h hh N N' hN hN' pN pN' (fun t y => heatMultiplier_deriv h κ y t) T
  have e : (fun t => inverseF h (fun y => N' (t, y))) =
      fun t => (κ : ℂ) • laplacian h (G h κ t) := by
    funext t
    simp only [N', inverseF_const_mul]
    rw [G, laplacian_inverseF h hh _ (slice_contDiff _ hN t).continuous]
  rw [e] at key
  exact key

theorem heat_exists (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p)
    (T κ : ℝ) (hT : 0 < T) (hk : 0 < κ) (f : Seq) (hf : InSeq h p f) :
    HeatIVP h p T κ f (heatSolution h κ f) := by
  have hG := heat_kernel_norm_derivative h hh T κ hT hk
  have hker := fun t => kernel_even_and_l1 h hh 1 κ t one_pos
  refine ⟨_, star_C1Path h hh p hp T _ _ hG f hf, ?_, ?_⟩
  · unfold heatSolution
    rw [(kernel_initial h hh 1 κ one_pos).2.2, left_identity h hh]
  · intro t _
    rw [star_smul_left, heatSolution,
      laplacian_star h hh p hp _ f (hker t).2.2.2.2.2 (hker t).2.2.1 hf]

theorem heat_unique (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (T κ : ℝ) (hT : 0 < T)
    (f : Seq) (u u' : Path) (hu : HeatIVP h p T κ f u) (hu' : HeatIVP h p T κ f u') :
    Set.EqOn u u' (Icc 0 T) := by
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl,hT.le⟩
  have key (w : Path) (hw : HeatIVP h p T κ f w) :
      ∃ x : ℝ → LE h p, (∀ t ∈ Icc (0 : ℝ) T, (⇑(x t) : Seq) = w t) ∧ (⇑(x 0) : Seq) = f ∧
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x ((κ • lapOp h hh p) (x t)) (Icc 0 T) t := by
    obtain ⟨v,hC,hw0,hode⟩ := hw
    obtain ⟨x,hx⟩ := lift_path h hh p T w hC.1.1
    have d := hasDeriv_of_C1 h hh p T w v hC x (fun t => κ • lapOp h hh p (x t)) hx
      (fun t ht => by dsimp only; rw [coe_LE_smul h hh, coe_lapOp h hh, hx t ht, hode t ht])
    exact ⟨x, hx, by rw [← hw0]; exact hx 0 h0, d⟩
  obtain ⟨x,hx,hx0,hxd⟩ := key u hu
  obtain ⟨y,hy,hy0,hyd⟩ := key u' hu'
  have hE := linear_unique (κ • lapOp h hh p) T x y hxd hyd (LE_ext h hh p (hx0.trans hy0.symm))
  intro t ht
  rw [← hx t ht, ← hy t ht, hE ht]

/-- Theorem 5.2 and its all-p extension. -/
theorem heat_exists_unique (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p)
    (T κ : ℝ) (hT : 0 < T) (hk : 0 < κ) (f : Seq) (hf : InSeq h p f) :
    HeatIVP h p T κ f (heatSolution h κ f) ∧
    ∀ u, HeatIVP h p T κ f u → Set.EqOn u (heatSolution h κ f) (Icc 0 T) := by
  have hex := heat_exists h hh p hp T κ hT hk f hf
  exact ⟨hex, fun u hu => heat_unique h hh p hp T κ hT f _ _ hu hex⟩

def besselI (n : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (z/2)^(2*k+n) / ((Nat.factorial k : ℝ) * (Nat.factorial (k+n) : ℝ))

theorem heat_bessel_nat (hh : 0 < h) (κ t : ℝ) (n : ℕ) :
    G h κ t (n : ℤ) = ((h⁻¹ * Real.exp (-(2*κ*t/h^2)) *
      besselI n (2*κ*t/h^2)) : ℝ) := by
  set z : ℝ := 2*κ*t/h^2 with hz
  let r : ℕ → ℂ := fun k => ((z/2 : ℝ) : ℂ)^k / (Nat.factorial k : ℂ)
  have hexp (x : ℂ) : HasSum (fun k : ℕ => x^k / (Nat.factorial k : ℂ)) (Complex.exp x) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp ℂ x
  have hexpn (x : ℂ) : Summable (fun k : ℕ => ‖x^k / (Nat.factorial k : ℂ)‖) :=
    NormedSpace.norm_expSeries_div_summable (𝕂 := ℂ) x
  let A : ℕ × ℕ → ℝ → ℂ := fun q y =>
    r q.1 * r q.2 * Complex.exp (Complex.I * (phase h y ((q.1 : ℤ) - q.2 + n) : ℂ))
  have hpt (y : ℝ) : heatMultiplier h κ t y * Complex.exp (Complex.I * (phase h y n : ℂ)) =
      (Real.exp (-z) : ℂ) * ∑' q, A q y := by
    let e₁ : ℂ := Complex.exp (Complex.I * ((h*y : ℝ) : ℂ))
    let e₂ : ℂ := Complex.exp (-(Complex.I * ((h*y : ℝ) : ℂ)))
    have hw : -κ * t * (w h y)^2 = -z + z * Real.cos (h*y) := by
      have ec : Real.cos (h*y) = 1 - 2*(Real.sin (y*h/2))^2 := by
        rw [show h*y = 2*(y*h/2) by ring, Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq (y*h/2)]
      rw [ec, hz]; unfold w; field_simp; ring
    have hcos : ((z * Real.cos (h*y) : ℝ) : ℂ) =
        ((z/2 : ℝ) : ℂ) * e₁ + ((z/2 : ℝ) : ℂ) * e₂ := by
      have := Complex.two_cos ((h*y : ℝ) : ℂ)
      have e : e₁ + e₂ = 2 * Complex.cos ((h*y : ℝ) : ℂ) := by
        rw [this]; simp only [e₁,e₂]
        congr 1 <;> congr 1 <;> ring
      rw [← mul_add, e]; push_cast; ring
    have hprod : Complex.exp (((z * Real.cos (h*y) : ℝ) : ℂ)) =
        ∑' q : ℕ × ℕ, (((z/2 : ℝ) : ℂ) * e₁)^q.1 / (Nat.factorial q.1 : ℂ) *
          ((((z/2 : ℝ) : ℂ) * e₂)^q.2 / (Nat.factorial q.2 : ℂ)) := by
      rw [hcos, Complex.exp_add, ← (hexp _).tsum_eq, ← (hexp (_ * e₂)).tsum_eq]
      exact tsum_mul_tsum_of_summable_norm (hexpn _) (hexpn _)
    unfold heatMultiplier
    rw [hw, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp (z * Real.cos (h*y)), hprod,
      mul_assoc, ← tsum_mul_right]
    congr 1
    apply tsum_congr
    intro q
    simp only [A, r, e₁, e₂, mul_pow, ← Complex.exp_nat_mul]
    have he : Complex.exp (Complex.I * (phase h y ((q.1 : ℤ) - q.2 + n) : ℂ)) =
        Complex.exp ((q.1 : ℂ) * (Complex.I * ((h*y : ℝ) : ℂ))) *
        Complex.exp ((q.2 : ℂ) * -(Complex.I * ((h*y : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (phase h y n : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; unfold phase; push_cast; ring
    rw [he]; ring
  have hrn : Summable (fun k => ‖r k‖) := hexpn _
  have hrr : Summable (fun q : ℕ × ℕ => ‖r q.1 * r q.2‖) := by
    simpa only [norm_mul] using hrn.mul_of_nonneg hrn (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)
  have hAm (q : ℕ × ℕ) : AEStronglyMeasurable (A q) (frequencyMeasure h) := by
    apply Continuous.aestronglyMeasurable
    unfold A phase; fun_prop
  have hAn (q : ℕ × ℕ) (y : ℝ) : ‖A q y‖ₑ = ‖r q.1 * r q.2‖ₑ := by
    have : ‖Complex.exp (Complex.I * (phase h y ((q.1 : ℤ) - q.2 + n) : ℂ))‖ₑ = 1 := by
      rw [← ofReal_norm_eq_enorm]; simp [Complex.norm_exp, Complex.mul_re]
    simp only [A]; rw [enorm_mul, this, mul_one]
  have hAs : (∑' q, ∫⁻ y, ‖A q y‖ₑ ∂(frequencyMeasure h)) ≠ ⊤ := by
    simp_rw [hAn, lintegral_const, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ (measure_ne_top _ _)
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun q : ℕ × ℕ => ‖r q.1 * r q.2‖₊)).mpr
        hrr
  unfold G inverseF
  simp_rw [hpt]
  rw [integral_const_mul, integral_tsum hAm hAs]
  simp only [A, integral_const_mul, frequency_character_orthogonal h hh]
  let j : ℕ → ℕ × ℕ := fun k => (k, k+n)
  have hj : Function.Injective j := fun a b hab => congrArg Prod.fst hab
  rw [← hj.tsum_eq (by
    intro q hq
    by_contra hc
    refine hq ?_
    have : (q.1 : ℤ) - q.2 + n ≠ 0 := by
      intro h0; apply hc; exact ⟨q.1, Prod.ext rfl (by simp only [j]; omega)⟩
    simp only [if_neg this, mul_zero])]
  have hterm (k : ℕ) : r (j k).1 * r (j k).2 *
      (if (((j k).1 : ℤ) - (j k).2 + n) = 0 then (h : ℂ)⁻¹ else 0) =
      (h : ℂ)⁻¹ * (((z/2)^(2*k+n) / ((Nat.factorial k : ℝ) * (Nat.factorial (k+n) : ℝ)) : ℝ) : ℂ)
          := by
    rw [if_pos (by simp only [j]; push_cast; ring)]
    simp only [r, j]; push_cast
    rw [show 2*k+n = k+(k+n) by ring, pow_add]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  unfold besselI
  push_cast; ring

theorem heat_bessel (hh : 0 < h) (κ t : ℝ) (_hk : 0 < κ) (_ht : 0 ≤ t) (n : ℤ) :
    G h κ t n = ((h⁻¹ * Real.exp (-(2*κ*t/h^2)) *
      besselI n.natAbs (2*κ*t/h^2)) : ℝ) := by
  have hn : G h κ t n = G h κ t (n.natAbs : ℤ) := by
    rcases Int.natAbs_eq n with hn | hn
    · rw [← hn]
    · nth_rewrite 1 [hn]; exact heatG_even h hh κ t _
  rw [hn]; exact heat_bessel_nat h hh κ t n.natAbs

theorem heat_mass_positive (hh : 0 < h) (κ t : ℝ) (hk : 0 < κ) (ht : 0 ≤ t) :
    (∀ n, (G h κ t n).im = 0 ∧ 0 ≤ (G h κ t n).re) ∧
    pairing h (G h κ t) (fun _ => 1) = 1 ∧ seqNorm h 1 (G h κ t) = 1 := by
  have hpos (n : ℤ) : (G h κ t n).im = 0 ∧ 0 ≤ (G h κ t n).re := by
    rw [heat_bessel h hh κ t hk ht n]
    simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
    unfold besselI
    apply mul_nonneg (by positivity)
    apply tsum_nonneg
    intro k
    positivity
  refine ⟨hpos,?_⟩
  have hG : InSeq h 1 (G h κ t) := smooth_periodic_inverse_l1 h hh (heatMultiplier h κ t)
    (heatMultiplier_contDiff h κ t) (heatMultiplier_periodic h hh κ t)
  have hmass : pairing h (G h κ t) (fun _ => 1) = 1 := by
    have hF := congrFun (heat_kernel_transform h hh κ t) 0
    simpa [F, pairing, phase, character, heatMultiplier, w] using hF
  refine ⟨hmass,?_⟩
  have hn (n : ℤ) : ‖G h κ t n‖ = (G h κ t n).re := by
    have he : G h κ t n = ((G h κ t n).re : ℂ) := by
      apply Complex.ext <;> simp [(hpos n).1]
    calc
      ‖G h κ t n‖ = ‖((G h κ t n).re : ℂ)‖ := by rw [← he]
      _ = (G h κ t n).re := by rw [Complex.norm_real,Real.norm_of_nonneg (hpos n).2]
  have hs := (l1_iff_summable h hh _).mp hG
  have hre : h * ∑' n : ℤ, (G h κ t n).re = 1 := by
    have he := congrArg Complex.re hmass
    have hs' : Summable (G h κ t) := hs.of_norm
    rw [pairing, Complex.re_ofReal_mul, Complex.one_re] at he
    simp only [mul_one] at he
    rwa [Complex.re_tsum hs'] at he
  rw [seqNorm_one,← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs,
    ← ENNReal.ofReal_mul hh.le]
  simp_rw [hn]
  rw [hre]
  norm_num

/-- Remark 7 includes q=1, p=1, r=∞ and the two ℓ² endpoints. -/
theorem heat_mixed_bound (hh : 0 < h) (κ t : ℝ) (_hk : 0 < κ) (_ht : 0 ≤ t)
    (p q r : Exponent) (he : youngExponents p q r)
    (f : Seq) (hf : InSeq h q f) (hG : InSeq h p (G h κ t)) :
    InSeq h r (heatSolution h κ f t) ∧
    seqNorm h r (heatSolution h κ f t) ≤
      seqNorm h p (G h κ t) * seqNorm h q f := by
  unfold heatSolution
  rw [even_kernel h hh p q r he _ f hG hf (heatG_even h hh κ t)]
  exact (ordinary_young h hh p q r he (G h κ t) f hG hf).2

theorem heat_contractivity (hh : 0 < h) (κ t : ℝ) (hk : 0 < κ) (ht : 0 ≤ t)
    (p : Exponent) (hp : 1 ≤ p) (f : Seq) (hf : InSeq h p f) :
    InSeq h p (heatSolution h κ f t) ∧
    seqNorm h p (heatSolution h κ f t) ≤ seqNorm h p f := by
  have hnorm := (heat_mass_positive h hh κ t hk ht).2.2
  have hG : InSeq h 1 (G h κ t) := ⟨seq_measurable h _, by
    change seqNorm h 1 (G h κ t) < ⊤
    rw [hnorm]; norm_num⟩
  have he : youngExponents 1 p p := by simp [youngExponents,recip,hp]
  simpa [hnorm] using heat_mixed_bound h hh κ t hk ht 1 p p he f hf hG

theorem heat_stability (hh : 0 < h) (κ t : ℝ) (hk : 0 < κ) (ht : 0 ≤ t)
    (p : Exponent) (hp : 1 ≤ p) (f g : Seq) (hf : InSeq h p f) (hg : InSeq h p g) :
    seqNorm h p (heatSolution h κ f t - heatSolution h κ g t) ≤ seqNorm h p (f-g) := by
  have hnorm := (heat_mass_positive h hh κ t hk ht).2.2
  have hG : InSeq h 1 (G h κ t) := ⟨seq_measurable h _, by
    change seqNorm h 1 (G h κ t) < ⊤
    rw [hnorm]; norm_num⟩
  have he : youngExponents 1 p p := by simp [youngExponents,recip,hp]
  have hE := (star_bilinear h hh 1 p p he (G h κ t) (G h κ t) f g
    hG hG hf hg 1 (-1)).2
  simp only [one_smul,neg_one_smul,← sub_eq_add_neg] at hE
  unfold heatSolution
  rw [← hE]
  exact (heat_contractivity h hh κ t hk ht p hp (f-g) (hf.sub hg)).2

/-- Remark 7 with the kernel membership discharged. -/
theorem heat_mixed_bound' (hh : 0 < h) (κ t : ℝ) (hk : 0 < κ) (ht : 0 ≤ t) (p q r : Exponent)
    (he : youngExponents p q r) (f : Seq) (hf : InSeq h q f) :
    InSeq h r (heatSolution h κ f t) ∧
    seqNorm h r (heatSolution h κ f t) ≤ seqNorm h p (G h κ t) * seqNorm h q f ∧
    seqNorm h p (G h κ t) * seqNorm h q f < ⊤ := by
  have hG := l1_subset_lp h hh p he.1 _ (kernel_even_and_l1 h hh 1 κ t one_pos).2.2.2.2.2
  obtain ⟨h1,h2⟩ := heat_mixed_bound h hh κ t hk ht p q r he f hf hG
  exact ⟨h1,h2,ENNReal.mul_lt_top hG.2 hf.2⟩

/-- Transform-side solution of the heat problem. -/
theorem heat_spectral (hh : 0 < h) (κ t : ℝ) (f : Seq) (hf : InSeq h 1 f) :
    H h (heatSolution h κ f t) = heatMultiplier h κ t * H h f := by
  have hG := (kernel_even_and_l1 h hh 1 κ t one_pos).2.2.2.2.2
  rw [heatSolution, factorization h hh _ _ hG hf, heat_kernel_transform h hh]

end

end HFLean
