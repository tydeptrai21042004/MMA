/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Convolution.OrdinaryYoung
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# The Riesz-Thorin interpolation theorem

The Riesz-Thorin theorem for a linear operator defined on the simple functions with support of
finite measure. It is the interpolation theorem used in the proofs of Lemma 3.3 and Lemma 4.1 of
the paper. The proof is the classical one, based on Hadamard's three-lines theorem.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

theorem recip_nonneg (p : Exponent) : 0 ≤ recip p := inv_nonneg.mpr ENNReal.toReal_nonneg

theorem recip_le_one (p : Exponent) (hp : 1 ≤ p) : recip p ≤ 1 := by
  by_cases ht : p = ⊤
  · simp [recip, ht]
  · have h1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
    exact inv_le_one_of_one_le₀ h1

theorem cancel_power {S C : ℝ≥0∞} {a b : ℝ} (hS : S ≠ ⊤) (hb : 0 < b) (hab : a + b = 1)
    (hle : S ≤ C * S ^ a) : S ^ b ≤ C := by
  by_cases h0 : S = 0
  · subst h0; rw [ENNReal.zero_rpow_of_pos hb]; exact bot_le
  have h1 : S ^ a ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, hS]
  have h2 : S ^ a ≠ ⊤ := by simp [ENNReal.rpow_eq_top_iff, h0, hS]
  apply (ENNReal.mul_le_mul_right h1 h2).mp
  rw [← ENNReal.rpow_add _ _ h0 hS, add_comm b a, hab, ENNReal.rpow_one]
  exact hle

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Simple functions whose support has finite measure. -/
def SimpleFin (μ : Measure X) (a : X → ℂ) : Prop :=
  ∃ s : SimpleFunc X ℂ, ⇑s = a ∧ s.FinMeasSupp μ

theorem SimpleFin.zero (μ : Measure X) : SimpleFin μ (0 : X → ℂ) :=
  ⟨0, rfl, by rw [SimpleFunc.finMeasSupp_iff_support]; simp⟩

theorem SimpleFin.add {μ : Measure X} {a b : X → ℂ} (ha : SimpleFin μ a) (hb : SimpleFin μ b) :
    SimpleFin μ (a + b) := by
  obtain ⟨s, rfl, hs⟩ := ha
  obtain ⟨t, rfl, ht⟩ := hb
  exact ⟨s + t, rfl, hs.add ht⟩

theorem SimpleFin.comp {μ : Measure X} {a : X → ℂ} (ha : SimpleFin μ a) (g : ℂ → ℂ)
    (hg : g 0 = 0) : SimpleFin μ (fun x => g (a x)) := by
  obtain ⟨s, rfl, hs⟩ := ha
  exact ⟨s.map g, rfl, hs.map hg⟩

theorem SimpleFin.smul {μ : Measure X} {a : X → ℂ} (ha : SimpleFin μ a) (c : ℂ) :
    SimpleFin μ (c • a) := ha.comp (fun v => c * v) (mul_zero c)

theorem SimpleFin.memLp {μ : Measure X} {a : X → ℂ} (ha : SimpleFin μ a) (p : ℝ≥0∞) :
    MemLp a p μ := by
  obtain ⟨s, rfl, hs⟩ := ha
  exact SimpleFunc.memLp_of_finite_measure_preimage p (SimpleFunc.finMeasSupp_iff.mp hs)

/-- Linearity on the simple functions with support of finite measure. -/
structure SimpleLinear (μ : Measure X) (T : (X → ℂ) → Y → ℂ) : Prop where
  add : ∀ a b, SimpleFin μ a → SimpleFin μ b → T (a + b) = T a + T b
  smul : ∀ (c : ℂ) a, SimpleFin μ a → T (c • a) = c • T a

omit [MeasurableSpace Y] in
theorem SimpleLinear.sum {μ : Measure X} {T : (X → ℂ) → Y → ℂ} (hT : SimpleLinear μ T)
    {ι : Type*} (t : Finset ι) (c : ι → ℂ) (e : ι → X → ℂ) (he : ∀ i ∈ t, SimpleFin μ (e i)) :
    SimpleFin μ (∑ i ∈ t, c i • e i) ∧ T (∑ i ∈ t, c i • e i) = ∑ i ∈ t, c i • T (e i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using SimpleFin.zero μ, ?_⟩
    have := hT.smul 0 0 (SimpleFin.zero μ)
    simpa using this
  | insert i t hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => he j (Finset.mem_insert_of_mem hj)
    have h3 := he i (Finset.mem_insert_self i t)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨(h3.smul _).add h1, by rw [hT.add _ _ (h3.smul _) h1, hT.smul _ _ h3, h2]⟩

/-- Norm of a function that is dominated by a power of a density. -/
theorem eLpNorm_le_density {ν : Measure Y} (r : ℝ≥0∞) (hr : 1 ≤ r) (f : Y → ℂ) (w : Y → ℝ≥0∞)
    (hf : ∀ y, ‖f y‖ₑ ≤ w y ^ recip r) : eLpNorm f r ν ≤ (∫⁻ y, w y ∂ν) ^ recip r := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  by_cases ht : r = ⊤
  · subst ht
    simp only [recip, ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero] at hf ⊢
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ hf)
  · have hR := ENNReal.toReal_pos hr0 ht
    rw [eLpNorm_eq_lintegral_rpow_enorm hr0 ht, one_div]
    apply ENNReal.rpow_le_rpow _ (recip_nonneg r)
    apply lintegral_mono
    intro y
    have := ENNReal.rpow_le_rpow (hf y) hR.le
    rwa [← ENNReal.rpow_mul, recip, inv_mul_cancel₀ hR.ne', ENNReal.rpow_one] at this

/-- The interpolated exponent `(1-z) u + z v`. -/
def lineExp (u v : ℝ) (z : ℂ) : ℂ := (1 - z) * u + z * v

theorem lineExp_re (u v : ℝ) (z : ℂ) : (lineExp u v z).re = (1 - z.re) * u + z.re * v := by
  simp [lineExp, Complex.add_re, Complex.mul_re]

/-- The analytic power `c ^ ((1-z) u + z v)`, with value `0` at `c = 0`. -/
def linePow (u v : ℝ) (z : ℂ) (c : ℝ) : ℂ := if c = 0 then 0 else (c : ℂ) ^ lineExp u v z

theorem linePow_diff (u v c : ℝ) : Differentiable ℂ (fun z => linePow u v z c) := by
  unfold linePow
  by_cases hc : c = 0
  · simp [hc]
  · simp only [if_neg hc]
    have hd : Differentiable ℂ (lineExp u v) := by unfold lineExp; fun_prop
    exact hd.const_cpow (Or.inl (by exact_mod_cast hc))

theorem linePow_norm (u v : ℝ) (z : ℂ) (c : ℝ) (hc : 0 < c) :
    ‖linePow u v z c‖ = c ^ ((1 - z.re) * u + z.re * v) := by
  rw [linePow, if_neg hc.ne', Complex.norm_cpow_eq_rpow_re_of_pos hc, lineExp_re]

theorem linePow_bound (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (z : ℂ)
    (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) (c : ℝ) (hc : 0 ≤ c) : ‖linePow u v z c‖ ≤ 1 + c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [linePow]
  · rw [linePow_norm u v z c hc]
    have h0 : 0 ≤ (1 - z.re) * u + z.re * v := by
      have := mul_nonneg (sub_nonneg.mpr hz1) hu0
      have := mul_nonneg hz0 hv0
      linarith
    have h1 : (1 - z.re) * u + z.re * v ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu1 (sub_nonneg.mpr hz1)
      have := mul_le_mul_of_nonneg_left hv1 hz0
      linarith
    calc
      _ ≤ (1 + c) ^ ((1 - z.re) * u + z.re * v) := Real.rpow_le_rpow hc.le (by linarith) h0
      _ ≤ (1 + c) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
      _ = 1 + c := Real.rpow_one _

theorem linePow_enorm (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (z : ℂ) (hz0 : 0 ≤ z.re)
    (hz1 : z.re ≤ 1) (c : ℝ≥0) :
    ‖linePow u v z c‖ₑ ≤ (c : ℝ≥0∞) ^ ((1 - z.re) * u + z.re * v) := by
  have h0 : 0 ≤ (1 - z.re) * u + z.re * v := by
    have := mul_nonneg (sub_nonneg.mpr hz1) hu
    have := mul_nonneg hz0 hv
    linarith
  by_cases hc : c = 0
  · simp [linePow, hc]
  · have hc' : (0 : ℝ) < c := by positivity
    rw [← ofReal_norm_eq_enorm, linePow_norm u v z c hc',
      ← ENNReal.ofReal_rpow_of_nonneg hc'.le h0, ENNReal.ofReal_coe_nnreal]

/-- The unimodular factor `v / |v|`. -/
def unit (v : ℂ) : ℂ := v / (‖v‖ : ℂ)

theorem unit_norm (v : ℂ) : ‖unit v‖ ≤ 1 := by
  rw [unit, norm_div, Complex.norm_real, norm_norm]
  exact div_self_le_one _

/-- **Riesz-Thorin interpolation theorem.** Let `T` be linear on the simple functions with support
of finite measure and bounded from `L^{p₀}` to `L^{q₀}` with constant `M₀` and from `L^{p₁}` to
`L^{q₁}` with constant `M₁`. Then it is bounded from `L^p` to `L^q` with constant
`M₀^{1-θ} M₁^θ`, where `1/p = (1-θ)/p₀ + θ/p₁` and `1/q = (1-θ)/q₀ + θ/q₁`. -/
theorem riesz_thorin {μ : Measure X} {ν : Measure Y} (T : (X → ℂ) → Y → ℂ)
    (hT : SimpleLinear μ T) (p₀ p₁ q₀ q₁ p q : ℝ≥0∞) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hp : 1 ≤ p) (hpt : p ≠ ⊤) (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpθ : recip p = (1 - θ) * recip p₀ + θ * recip p₁)
    (hqθ : recip q = (1 - θ) * recip q₀ + θ * recip q₁)
    (M₀ M₁ : ℝ≥0∞) (hM₀ : M₀ ≠ ⊤) (hM₁ : M₁ ≠ ⊤)
    (hm : ∀ a, SimpleFin μ a → AEStronglyMeasurable (T a) ν)
    (h₀ : ∀ a, SimpleFin μ a → eLpNorm (T a) q₀ ν ≤ M₀ * eLpNorm a p₀ μ)
    (h₁ : ∀ a, SimpleFin μ a → eLpNorm (T a) q₁ ν ≤ M₁ * eLpNorm a p₁ μ)
    (a : X → ℂ) (ha : SimpleFin μ a) :
    eLpNorm (T a) q ν ≤ M₀ ^ (1 - θ) * M₁ ^ θ * eLpNorm a p μ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hP := ENNReal.toReal_pos hp0 hpt
  have hQ := ENNReal.toReal_pos hq0 hqt
  have hθ1' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  -- the dual exponents
  have hdual (r : ℝ≥0∞) (hr : 1 ≤ r) : ∃ r', conjugate r r' ∧ recip r' = 1 - recip r := by
    have h1 := recip_le_one r hr
    have h2 := recip_nonneg r
    let r' : ℝ≥0∞ := (ENNReal.ofReal (1 - recip r))⁻¹
    have e : recip r' = 1 - recip r := by
      rw [recip_toReal_inv]
      simp [r', ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
    have h3 : 1 ≤ r' := by
      dsimp [r']
      rw [← ENNReal.inv_le_inv, inv_inv, inv_one]
      simpa using ENNReal.ofReal_le_ofReal (show 1 - recip r ≤ 1 by linarith)
    exact ⟨r', ⟨hr, h3, by rw [e]; ring⟩, e⟩
  obtain ⟨q₀', hc₀, he₀⟩ := hdual q₀ hq₀
  obtain ⟨q₁', hc₁, he₁⟩ := hdual q₁ hq₁
  obtain ⟨s, hsa, hs⟩ := id ha
  have hsupp (v : ℂ) (hv : v ≠ 0) : SimpleFin μ (fun x => if a x = v then (1 : ℂ) else 0) :=
    ha.comp (fun w => if w = v then 1 else 0) (if_neg hv.symm)
  let u : Y → ℂ := T a
  have hu : AEStronglyMeasurable u ν := hm a ha
  have hu0 : MemLp u q₀ ν :=
    ⟨hu, (h₀ a ha).trans_lt (ENNReal.mul_lt_top hM₀.lt_top (ha.memLp p₀).2)⟩
  have hu1 : MemLp u q₁ ν :=
    ⟨hu, (h₁ a ha).trans_lt (ENNReal.mul_lt_top hM₁.lt_top (ha.memLp p₁).2)⟩
  -- the density of the input
  let b : X → ℝ≥0 := fun x => ‖a x‖₊ ^ p.toReal
  let A : ℝ≥0∞ := ∫⁻ x, (b x : ℝ≥0∞) ∂μ
  have hbe (x : X) : (b x : ℝ≥0∞) = ‖a x‖ₑ ^ p.toReal := ENNReal.coe_rpow_of_nonneg _ hP.le
  have hA : eLpNorm a p μ = A ^ recip p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, one_div]
    congr 1
    exact lintegral_congr fun x => (hbe x).symm
  have hAt : A ≠ ⊤ := by
    intro h
    have h2 := (ha.memLp p).2
    rw [hA, h, ENNReal.top_rpow_of_pos (show 0 < recip p from inv_pos.mpr hP)] at h2
    exact lt_irrefl _ h2
  -- the analytic family of inputs
  let G : ℂ → ℂ → ℂ := fun z v => unit v * linePow (recip p₀) (recip p₁) z (‖v‖ ^ p.toReal)
  have hG0 (z : ℂ) : G z 0 = 0 := by simp [G, unit]
  let α : ℂ → X → ℂ := fun z x => G z (a x)
  have hαs (z : ℂ) : SimpleFin μ (α z) := ha.comp (G z) (hG0 z)
  let t : Finset ℂ := s.range.erase 0
  let e : ℂ → X → ℂ := fun v x => if a x = v then (1 : ℂ) else 0
  have het (v : ℂ) (hv : v ∈ t) : SimpleFin μ (e v) := hsupp v (Finset.ne_of_mem_erase hv)
  have hαsum (z : ℂ) : α z = ∑ v ∈ t, G z v • e v := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, t,
      Finset.mem_erase, α]
    split_ifs with hx
    · rfl
    · have : a x = 0 := by
        by_contra hax
        exact hx ⟨hax, by rw [← hsa]; exact s.mem_range_self x⟩
      rw [this, hG0]
  have hTα (z : ℂ) : T (α z) = ∑ v ∈ t, G z v • T (e v) := by
    rw [hαsum z]; exact (hT.sum t (G z) e het).2
  -- the unimodular factor of the output
  let ψ : Y → ℂ := fun y => unit ((starRingEnd ℂ) (u y))
  have hψm : AEStronglyMeasurable ψ ν := by
    have h1 : AEMeasurable (fun y => (starRingEnd ℂ) (u y)) ν :=
      Complex.continuous_conj.measurable.comp_aemeasurable hu.aemeasurable
    exact (h1.div (Complex.measurable_ofReal.comp_aemeasurable h1.norm)).aestronglyMeasurable
  have hψ1 (y : Y) : ‖ψ y‖ ≤ 1 := unit_norm _
  have huψ (y : Y) : u y * ψ y = (‖u y‖ : ℂ) := by
    by_cases hy : u y = 0
    · simp [hy]
    · have hn : (‖u y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hy).ne'
      simp only [ψ, unit, RCLike.norm_conj]
      rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff hn]
      push_cast; ring
  -- it suffices to test with simple densities below `|u|^q`
  let M : ℝ≥0∞ := M₀ ^ (1 - θ) * M₁ ^ θ
  suffices key : ∀ φ : SimpleFunc Y ℝ≥0, (∀ y, (φ y : ℝ≥0∞) ≤ ‖u y‖ₑ ^ q.toReal) →
      (∫⁻ y, (φ y : ℝ≥0∞) ∂ν) ^ recip q ≤ M * A ^ recip p by
    change eLpNorm u q ν ≤ M * eLpNorm a p μ
    rw [hA, eLpNorm_eq_lintegral_rpow_enorm hq0 hqt, one_div]
    apply (ENNReal.rpow_le_rpow_iff hQ).mp
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hQ.ne', ENNReal.rpow_one, lintegral_eq_nnreal]
    refine iSup₂_le fun φ hφ => ?_
    have h2 := ENNReal.rpow_le_rpow (key φ hφ) hQ.le
    rw [← ENNReal.rpow_mul, recip, inv_mul_cancel₀ hQ.ne', ENNReal.rpow_one] at h2
    rwa [← SimpleFunc.lintegral_eq_lintegral]
  intro φ hφ
  let S : ℝ≥0∞ := ∫⁻ y, (φ y : ℝ≥0∞) ∂ν
  -- level sets have finite measure
  have hlevel (c : ℝ≥0) (hc : c ≠ 0) : ν (φ ⁻¹' {c}) < ⊤ := by
    let ε : ℝ≥0∞ := (c : ℝ≥0∞) ^ recip q
    have hε : ε ≠ 0 := by simp [ε, ENNReal.rpow_eq_zero_iff, hc]
    have hsub : φ ⁻¹' {c} ⊆ {y | ε ≤ ‖u y‖₊} := by
      intro y hy
      have h1 := hφ y
      rw [show φ y = c from hy] at h1
      have h2 := ENNReal.rpow_le_rpow h1 (recip_nonneg q)
      rwa [← ENNReal.rpow_mul, recip, mul_inv_cancel₀ hQ.ne', ENNReal.rpow_one] at h2
    have hfin (r : ℝ≥0∞) (hr : 1 ≤ r) (hrt : r ≠ ⊤) (hur : MemLp u r ν) : ν (φ ⁻¹' {c}) < ⊤ :=
      (measure_mono hsub).trans_lt
        (hur.meas_ge_lt_top' (zero_lt_one.trans_le hr).ne' hrt hε)
    by_cases h : q₀ = ⊤
    · by_cases h' : q₁ = ⊤
      · exfalso
        have : recip q = 0 := by rw [hqθ, h, h']; simp [recip]
        exact (inv_pos.mpr hQ).ne' this
      · exact hfin q₁ hq₁ h' hu1
    · exact hfin q₀ hq₀ h hu0
  have hSt : S ≠ ⊤ := by
    have h1 : (φ.map ((↑) : ℝ≥0 → ℝ≥0∞)).FinMeasSupp ν := by
      apply SimpleFunc.FinMeasSupp.map _ ENNReal.coe_zero
      exact SimpleFunc.finMeasSupp_iff.mpr hlevel
    have h2 := h1.lintegral_lt_top (ae_of_all _ fun y => ENNReal.coe_ne_top)
    rw [← SimpleFunc.lintegral_eq_lintegral] at h2
    exact h2.ne
  -- the analytic family of test functions
  let K : ℂ → ℝ≥0 → ℂ := fun z c => linePow (recip q₀') (recip q₁') z c
  have hK0 (z : ℂ) : K z 0 = 0 := by simp [K, linePow]
  let g : ℂ → Y → ℂ := fun z y => ψ y * K z (φ y)
  have hgm (z : ℂ) : AEStronglyMeasurable (g z) ν :=
    hψm.mul (φ.map (K z)).aestronglyMeasurable
  let r : Finset ℝ≥0 := φ.range.erase 0
  let I : ℂ → ℝ≥0 → Y → ℂ := fun v c => (φ ⁻¹' {c}).indicator (fun y => T (e v) y * ψ y)
  have hI (v : ℂ) (hv : v ∈ t) (c : ℝ≥0) (hc : c ∈ r) : Integrable (I v c) ν := by
    have hms : MeasurableSet (φ ⁻¹' {c}) := φ.measurableSet_fiber c
    rw [integrable_indicator_iff hms]
    haveI : IsFiniteMeasure (ν.restrict (φ ⁻¹' {c})) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hlevel c (Finset.ne_of_mem_erase hc)⟩
    have hmem : MemLp (T (e v)) q₀ ν := ⟨hm _ (het v hv), (h₀ _ (het v hv)).trans_lt
      (ENNReal.mul_lt_top hM₀.lt_top ((het v hv).memLp p₀).2)⟩
    have h1 : Integrable (T (e v)) (ν.restrict (φ ⁻¹' {c})) := (hmem.restrict _).integrable hq₀
    refine h1.mono (h1.1.mul hψm.restrict) (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hψ1 y)
  let Φ : ℂ → ℂ := fun z => ∫ y, T (α z) y * g z y ∂ν
  have hpoint (z : ℂ) (y : Y) :
      T (α z) y * g z y = ∑ v ∈ t, ∑ c ∈ r, (G z v * K z c) * I v c y := by
    have h1 (v : ℂ) : ∑ c ∈ r, (G z v * K z c) * I v c y =
        G z v * T (e v) y * (ψ y * K z (φ y)) := by
      by_cases hy : φ y = 0
      · rw [hy, hK0, mul_zero, mul_zero]
        apply Finset.sum_eq_zero
        intro c hc
        have : y ∉ φ ⁻¹' {c} := fun hyc =>
          Finset.ne_of_mem_erase hc (by rw [← show φ y = c from hyc, hy])
        simp only [I, indicator_of_not_mem this, mul_zero]
      · rw [Finset.sum_eq_single_of_mem (φ y)
          (Finset.mem_erase.mpr ⟨hy, φ.mem_range_self y⟩)]
        · have : y ∈ φ ⁻¹' {φ y} := rfl
          simp only [I, indicator_of_mem this]; ring
        · intro c _ hne
          have : y ∉ φ ⁻¹' {c} := fun hyc => hne (show φ y = c from hyc).symm
          simp only [I, indicator_of_not_mem this, mul_zero]
    simp_rw [h1]
    rw [hTα z, Finset.sum_apply, Finset.sum_mul]
    rfl
  have hint (z : ℂ) : Integrable (fun y => T (α z) y * g z y) ν := by
    simp_rw [hpoint z]
    exact integrable_finset_sum _ fun v hv => integrable_finset_sum _ fun c hc =>
      (hI v hv c hc).const_mul _
  have hΦ (z : ℂ) : Φ z = ∑ v ∈ t, ∑ c ∈ r, (G z v * K z c) * ∫ y, I v c y ∂ν := by
    simp only [Φ]
    simp_rw [hpoint z]
    rw [integral_finset_sum _ fun v hv => integrable_finset_sum _ fun c hc =>
      (hI v hv c hc).const_mul _]
    apply Finset.sum_congr rfl
    intro v hv
    rw [integral_finset_sum _ fun c hc => (hI v hv c hc).const_mul _]
    exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
  have hΦd : Differentiable ℂ Φ := by
    rw [funext hΦ]
    apply Differentiable.sum
    intro v _
    apply Differentiable.sum
    intro c _
    exact (((linePow_diff _ _ _).const_mul _).mul (linePow_diff _ _ _)).mul_const _
  -- boundedness on the strip
  let B : ℝ := ∑ v ∈ t, ∑ c ∈ r, ((1 + ‖v‖ ^ p.toReal) * (1 + (c : ℝ))) * ‖∫ y, I v c y ∂ν‖
  have hB (z : ℂ) (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) : ‖Φ z‖ ≤ B := by
    rw [hΦ z]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hv : (0 : ℝ) ≤ ‖v‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg _) _
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · simp only [G]
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖linePow (recip p₀) (recip p₁) z (‖v‖ ^ p.toReal)‖ :=
          mul_le_mul_of_nonneg_right (unit_norm v) (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact linePow_bound _ _ (recip_nonneg _) (recip_le_one _ hp₀) (recip_nonneg _)
            (recip_le_one _ hp₁) z hz0 hz1 _ hv
    · exact linePow_bound _ _ (recip_nonneg _) (recip_le_one _ hc₀.2.1) (recip_nonneg _)
        (recip_le_one _ hc₁.2.1) z hz0 hz1 _ c.2
  -- the two edges
  have hedge (z : ℂ) (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) (p' q' q'' : ℝ≥0∞) (hp' : 1 ≤ p')
      (hc : conjugate q' q'') (M' : ℝ≥0∞)
      (hb : ∀ a, SimpleFin μ a → eLpNorm (T a) q' ν ≤ M' * eLpNorm a p' μ)
      (e1 : (1 - z.re) * recip p₀ + z.re * recip p₁ = recip p')
      (e2 : (1 - z.re) * recip q₀' + z.re * recip q₁' = recip q'') :
      ‖Φ z‖ₑ ≤ M' * A ^ recip p' * S ^ recip q'' := by
    letI : ENNReal.HolderConjugate q' q'' := conjugate_holder q' q'' hc
    have n1 : eLpNorm (α z) p' μ ≤ A ^ recip p' := by
      apply eLpNorm_le_density p' hp'
      intro x
      simp only [α, G]
      rw [enorm_mul]
      have hun : ‖unit (a x)‖ₑ ≤ 1 := by
        rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_one.mpr (unit_norm _)
      have hl := linePow_enorm (recip p₀) (recip p₁) (recip_nonneg _) (recip_nonneg _) z hz0 hz1
        (b x)
      rw [e1] at hl
      calc
        _ ≤ 1 * ‖linePow (recip p₀) (recip p₁) z (‖a x‖ ^ p.toReal)‖ₑ := mul_le_mul_right' hun _
        _ ≤ _ := by
          rw [one_mul]
          convert hl using 3
    have n2 : eLpNorm (g z) q'' ν ≤ S ^ recip q'' := by
      apply eLpNorm_le_density q'' hc.2.1
      intro y
      simp only [g, K]
      rw [enorm_mul]
      have hun : ‖ψ y‖ₑ ≤ 1 := by
        rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_one.mpr (hψ1 y)
      have hl := linePow_enorm (recip q₀') (recip q₁') (recip_nonneg _) (recip_nonneg _) z hz0 hz1
        (φ y)
      rw [e2] at hl
      calc
        _ ≤ 1 * ‖linePow (recip q₀') (recip q₁') z (φ y)‖ₑ := mul_le_mul_right' hun _
        _ ≤ _ := by rw [one_mul]; exact hl
    have hH : eLpNorm (T (α z) • g z) 1 ν ≤ eLpNorm (T (α z)) q' ν * eLpNorm (g z) q'' ν :=
      eLpNorm_smul_le_mul_eLpNorm (p := q') (q := q'') (r := 1) (hgm z) (hm _ (hαs z))
    calc
      _ ≤ ∫⁻ y, ‖T (α z) y * g z y‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (T (α z) • g z) 1 ν := by rw [eLpNorm_one_eq_lintegral_enorm]; rfl
      _ ≤ (M' * eLpNorm (α z) p' μ) * eLpNorm (g z) q'' ν :=
        hH.trans (mul_le_mul_right' (hb _ (hαs z)) _)
      _ ≤ _ := mul_le_mul' (mul_le_mul_left' n1 _) n2
  let E₀ : ℝ≥0∞ := M₀ * A ^ recip p₀ * S ^ recip q₀'
  let E₁ : ℝ≥0∞ := M₁ * A ^ recip p₁ * S ^ recip q₁'
  have hE₀ : E₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hM₀
    (ENNReal.rpow_ne_top_of_nonneg (recip_nonneg _) hAt))
    (ENNReal.rpow_ne_top_of_nonneg (recip_nonneg _) hSt)
  have hE₁ : E₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hM₁
    (ENNReal.rpow_ne_top_of_nonneg (recip_nonneg _) hAt))
    (ENNReal.rpow_ne_top_of_nonneg (recip_nonneg _) hSt)
  have hreal (z : ℂ) (E : ℝ≥0∞) (hE : E ≠ ⊤) (hz : ‖Φ z‖ₑ ≤ E) : ‖Φ z‖ ≤ E.toReal := by
    rw [← ofReal_norm_eq_enorm] at hz
    exact (ENNReal.ofReal_le_iff_le_toReal hE).mp hz
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
    (z := (θ : ℂ)) (a := E₀.toReal) (b := E₁.toReal)
    (by simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0, hθ1])
    hΦd.diffContOnCl
    (by
      refine ⟨B, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hB z hz.1 hz.2)
    (fun z hz => by
      have hz' : z.re = 0 := hz
      exact hreal z E₀ hE₀ (hedge z (by rw [hz']) (by rw [hz']; norm_num) p₀ q₀ q₀' hp₀ hc₀ M₀ h₀
        (by rw [hz']; ring) (by rw [hz']; ring)))
    (fun z hz => by
      have hz' : z.re = 1 := hz
      exact hreal z E₁ hE₁ (hedge z (by rw [hz']; norm_num) (by rw [hz']) p₁ q₁ q₁' hp₁ hc₁ M₁ h₁
        (by rw [hz']; ring) (by rw [hz']; ring)))
  rw [Complex.ofReal_re] at h3
  -- the value at `θ`
  have hαθ : α (θ : ℂ) = a := by
    funext x
    simp only [α, G]
    by_cases hx : a x = 0
    · simp [hx, unit]
    · have hxp : 0 < ‖a x‖ := norm_pos_iff.mpr hx
      have hl : lineExp (recip p₀) (recip p₁) θ = ((recip p : ℝ) : ℂ) := by
        rw [hpθ]; simp only [lineExp]; push_cast; ring
      rw [linePow, if_neg (Real.rpow_pos_of_pos hxp _).ne', hl,
        ← Complex.ofReal_cpow (Real.rpow_nonneg hxp.le _), ← Real.rpow_mul hxp.le, recip,
        mul_inv_cancel₀ hP.ne', Real.rpow_one, unit]
      exact div_mul_cancel₀ _ (by exact_mod_cast hxp.ne')
  have hqd : (1 - θ) * recip q₀' + θ * recip q₁' = 1 - recip q := by
    rw [he₀, he₁, hqθ]; ring
  have hq1 : 0 ≤ 1 - recip q := sub_nonneg.mpr (recip_le_one q hq)
  have hval (y : Y) : T (α θ) y * g θ y =
      ((‖u y‖ * (if φ y = 0 then 0 else (φ y : ℝ) ^ (1 - recip q)) : ℝ) : ℂ) := by
    rw [hαθ]
    change u y * (ψ y * K θ (φ y)) = _
    rw [← mul_assoc, huψ, Complex.ofReal_mul]
    congr 1
    simp only [K, linePow, NNReal.coe_eq_zero]
    split_ifs with hy
    · simp
    · have hl : lineExp (recip q₀') (recip q₁') θ = ((1 - recip q : ℝ) : ℂ) := by
        rw [← hqd]; simp only [lineExp]; push_cast; ring
      rw [hl, ← Complex.ofReal_cpow (NNReal.coe_nonneg _)]
  let f : Y → ℝ := fun y => ‖u y‖ * (if φ y = 0 then 0 else (φ y : ℝ) ^ (1 - recip q))
  have hf0 (y : Y) : 0 ≤ f y := by
    apply mul_nonneg (norm_nonneg _)
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (φ y).2 _
  have hfi : Integrable f ν := by
    have h1 := (hint (θ : ℂ)).re
    refine h1.congr (ae_of_all _ fun y => ?_)
    change (T (α θ) y * g θ y).re = f y
    rw [hval y]; rfl
  have hlow : S ≤ ‖Φ (θ : ℂ)‖ₑ := by
    have h1 : Φ (θ : ℂ) = ((∫ y, f y ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ hval)
    rw [h1, ← ofReal_norm_eq_enorm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg hf0),
      ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)]
    apply lintegral_mono
    intro y
    simp only [f]
    split_ifs with hy
    · simp [hy]
    · have hy' : (φ y : ℝ≥0∞) ≠ 0 := by exact_mod_cast hy
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm_eq_enorm,
        ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hq1, ENNReal.ofReal_coe_nnreal]
      have h2 := ENNReal.rpow_le_rpow (hφ y) (recip_nonneg q)
      rw [← ENNReal.rpow_mul, recip, mul_inv_cancel₀ hQ.ne', ENNReal.rpow_one] at h2
      calc
        (φ y : ℝ≥0∞) = (φ y : ℝ≥0∞) ^ recip q * (φ y : ℝ≥0∞) ^ (1 - recip q) := by
          rw [← ENNReal.rpow_add _ _ hy' ENNReal.coe_ne_top, add_sub_cancel, ENNReal.rpow_one]
        _ ≤ _ := mul_le_mul_right' h2 _
  have hup : ‖Φ (θ : ℂ)‖ₑ ≤ E₀ ^ (1 - θ) * E₁ ^ θ := by
    rw [← ofReal_norm_eq_enorm]
    refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ1',
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ0,
      ENNReal.ofReal_toReal hE₀, ENNReal.ofReal_toReal hE₁]
  have hE : E₀ ^ (1 - θ) * E₁ ^ θ = (M * A ^ recip p) * S ^ (1 - recip q) := by
    have n (x : ℝ≥0∞) (u : ℝ) (hu : 0 ≤ u) (w : ℝ) (hw : 0 ≤ w) :
        (x ^ u) ^ (1 - θ) * (x ^ w) ^ θ = x ^ ((1 - θ) * u + θ * w) := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hu hθ1') (mul_nonneg hw hθ0)]
      congr 1; ring
    dsimp only [E₀, E₁, M]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ1', ENNReal.mul_rpow_of_nonneg _ _ hθ1',
      ENNReal.mul_rpow_of_nonneg _ _ hθ0, ENNReal.mul_rpow_of_nonneg _ _ hθ0, hpθ, ← hqd,
      ← n A _ (recip_nonneg p₀) _ (recip_nonneg p₁),
      ← n S _ (recip_nonneg q₀') _ (recip_nonneg q₁')]
    ring
  refine cancel_power (a := 1 - recip q) hSt (inv_pos.mpr hQ) (sub_add_cancel 1 (recip q)) ?_
  rw [← hE]
  exact hlow.trans hup

end

end HFLean
