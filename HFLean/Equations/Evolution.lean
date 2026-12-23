/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Equations.Multipliers
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Linear evolution equations in `ℓp(T_h)`

The spaces `ℓp(T_h)` as Banach spaces, the Laplacian as a bounded operator, uniqueness by Gronwall's
inequality, and the transfer of differentiability in time from a kernel in `ℓ¹(T_h)` to its
convolution with data in `ℓp(T_h)`.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

/-- The Banach space of p-summable lattice functions, as a mathlib Lp space. -/
abbrev LE (p : Exponent) := Lp ℂ p (latticeMeasure h)

theorem lattice_ae_eq (hh : 0 < h) {f g : Seq} (he : f =ᵐ[latticeMeasure h] g) : f = g := by
  funext n
  have hne : ENNReal.ofReal h ≠ 0 := by simp [hh]
  exact (Measure.ae_count_iff.mp ((Measure.ae_smul_measure_iff hne).mp he)) n

theorem coe_toLE (hh : 0 < h) (p : Exponent) (f : Seq) (hf : InSeq h p f) :
    (⇑(hf.toLp f) : Seq) = f := lattice_ae_eq h hh hf.coeFn_toLp

theorem coe_LE_add (hh : 0 < h) (p : Exponent) (x y : LE h p) :
    (⇑(x+y) : Seq) = ⇑x + ⇑y := lattice_ae_eq h hh (Lp.coeFn_add x y)

theorem coe_LE_sub (hh : 0 < h) (p : Exponent) (x y : LE h p) :
    (⇑(x-y) : Seq) = ⇑x - ⇑y := lattice_ae_eq h hh (Lp.coeFn_sub x y)

theorem coe_LE_smul (hh : 0 < h) (p : Exponent) (a : ℝ) (x : LE h p) :
    (⇑(a • x) : Seq) = (a : ℂ) • ⇑x := by
  have := lattice_ae_eq h hh (Lp.coeFn_smul a x)
  rw [this]
  funext n
  simp [Pi.smul_apply]

theorem LE_ext (_hh : 0 < h) (p : Exponent) {x y : LE h p} (he : (⇑x : Seq) = ⇑y) : x = y :=
  Lp.ext (by rw [he])

theorem edist_LE (p : Exponent) (x y : LE h p) :
    edist x y = seqNorm h p (⇑x - ⇑y) := Lp.edist_def x y

/-- The lattice Laplacian as a bounded real-linear operator. -/
def lapOp (hh : 0 < h) (p : Exponent) [Fact (1 ≤ p)] : LE h p →L[ℝ] LE h p :=
  LinearMap.mkContinuous
    { toFun := fun x => (laplacian_bound h hh p Fact.out x (Lp.memLp x)).1.toLp (laplacian h x)
      map_add' := by
        intro x y
        apply LE_ext h hh
        rw [coe_toLE h hh, coe_LE_add h hh, coe_LE_add h hh, coe_toLE h hh, coe_toLE h hh]
        funext n
        simp only [laplacian, Pi.add_apply]; ring
      map_smul' := by
        intro a x
        apply LE_ext h hh
        rw [RingHom.id_apply, coe_toLE h hh, coe_LE_smul h hh, coe_LE_smul h hh, coe_toLE h hh]
        funext n
        simp only [laplacian, Pi.smul_apply, smul_eq_mul]; ring }
    (4/h^2) (by
      intro x
      have hb := (laplacian_bound h hh p Fact.out x (Lp.memLp x)).2
      have hx : seqNorm h p x = ENNReal.ofReal ‖x‖ := by
        rw [ofReal_norm_eq_enorm, Lp.enorm_def]; rfl
      rw [hx, ← ENNReal.ofReal_mul (by positivity)] at hb
      have hy : ENNReal.ofReal ‖(laplacian_bound h hh p Fact.out x (Lp.memLp x)).1.toLp
          (laplacian h x)‖ = seqNorm h p (laplacian h x) := by
        rw [ofReal_norm_eq_enorm, Lp.enorm_toLp]; rfl
      rw [← hy] at hb
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb)

theorem coe_lapOp (hh : 0 < h) (p : Exponent) [Fact (1 ≤ p)] (x : LE h p) :
    (⇑(lapOp h hh p x) : Seq) = laplacian h x :=
  coe_toLE h hh p _ (laplacian_bound h hh p Fact.out x (Lp.memLp x)).1

section LinearFlow

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniqueness on a compact interval via Gronwall. -/
theorem linear_unique (B : X →L[ℝ] X) (T : ℝ) (x y : ℝ → X)
    (hx : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (B (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (B (y t)) (Icc 0 T) t)
    (h0 : x 0 = y 0) : EqOn x y (Icc 0 T) := by
  have hloc (z : ℝ → X) (hz : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z (B (z t)) (Icc 0 T) t) :
      ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt z (B (z t)) (Ici t) t := by
    intro t ht
    exact (hz t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  exact ODE_solution_unique (v := fun _ => B) (K := ‖B‖₊) (fun _ => B.lipschitz)
    (fun t ht => (hx t ht).continuousWithinAt) (hloc x hx)
    (fun t ht => (hy t ht).continuousWithinAt) (hloc y hy) h0

end LinearFlow

/-- A norm-differentiable path is differentiable in the Banach space. -/
theorem hasDeriv_of_C1 (hh : 0 < h) (p : Exponent) [Fact (1 ≤ p)] (T : ℝ)
    (u v : Path) (hC : C1Path h p T u v) (x y : ℝ → LE h p)
    (hx : ∀ t ∈ Icc (0 : ℝ) T, (⇑(x t) : Seq) = u t)
    (hy : ∀ t ∈ Icc (0 : ℝ) T, (⇑(y t) : Seq) = v t) :
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (y t) (Icc 0 T) t := by
  intro t ht
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_edist_tendsto_0]
  refine (hC.2.2 t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [edist_LE, slope_def_module, coe_LE_smul h hh, coe_LE_sub h hh, Complex.ofReal_inv,
    hx t ht, hy t ht, hx s hs.1]

/-- Lift a path of members to the Banach space. -/
theorem lift_path (hh : 0 < h) (p : Exponent) (T : ℝ) (u : Path)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, InSeq h p (u t)) :
    ∃ x : ℝ → LE h p, ∀ t ∈ Icc (0 : ℝ) T, (⇑(x t) : Seq) = u t := by
  classical
  refine ⟨fun t => if ht : InSeq h p (u t) then ht.toLp (u t) else 0, fun t ht => ?_⟩
  simp only [dif_pos (hu t ht)]
  exact coe_toLE h hh p _ _

theorem C1Path_congr (p : Exponent) (T : ℝ) (u v u' v' : Path) (hC : C1Path h p T u v)
    (hu : EqOn u u' (Icc 0 T)) (hv : EqOn v v' (Icc 0 T)) : C1Path h p T u' v' := by
  have hc (a b : Path) (ha : normContinuous h p T a) (he : EqOn a b (Icc 0 T)) :
      normContinuous h p T b := by
    refine ⟨fun t ht => he ht ▸ ha.1 t ht, fun t ht => (ha.2 t ht).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he hs, he ht]
  refine ⟨hc u u' hC.1 hu, hc v v' hC.2.1 hv, fun t ht => (hC.2.2 t ht).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hu hs.1, hu ht, hv ht]

theorem C1Path_add (p : Exponent) (hp : 1 ≤ p) (T : ℝ) (u v u' v' : Path)
    (hC : C1Path h p T u v) (hC' : C1Path h p T u' v') :
    C1Path h p T (fun t => u t + u' t) (fun t => v t + v' t) := by
  have hsq {l : Filter ℝ} (a b : ℝ → Seq) (ha : Tendsto (fun s => seqNorm h p (a s)) l (𝓝 0))
      (hb : Tendsto (fun s => seqNorm h p (b s)) l (𝓝 0)) (c : ℝ → Seq)
      (he : ∀ s, c s = a s + b s) : Tendsto (fun s => seqNorm h p (c s)) l (𝓝 0) := by
    have hl := ha.add hb
    rw [add_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
      fun s => ?_
    dsimp only
    rw [he s]
    exact eLpNorm_add_le (seq_measurable h _) (seq_measurable h _) hp
  have hc (a b : Path) (ha : normContinuous h p T a) (hb : normContinuous h p T b) :
      normContinuous h p T (fun t => a t + b t) :=
    ⟨fun t ht => (ha.1 t ht).add (hb.1 t ht), fun t ht =>
      hsq _ _ (ha.2 t ht) (hb.2 t ht) _ fun s => by
        funext n; simp only [Pi.sub_apply, Pi.add_apply]; ring⟩
  refine ⟨hc _ _ hC.1 hC'.1, hc _ _ hC.2.1 hC'.2.1, fun t ht =>
    hsq _ _ (hC.2.2 t ht) (hC'.2.2 t ht) _ fun s => ?_⟩
  funext n
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Convolution of an ℓ¹-differentiable kernel with fixed ℓp data. -/
theorem star_C1Path (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (T : ℝ) (k k' : Path)
    (hC : C1Path h 1 T k k') (f : Seq) (hf : InSeq h p f) :
    C1Path h p T (fun t => star h (k t) f) (fun t => star h (k' t) f) := by
  have hy : youngExponents 1 p p := by simp [youngExponents,recip,hp]
  have hb (a : Seq) (ha : InSeq h 1 a) := (young h hh 1 p p hy a f ha hf).2
  have hsub (a b : Seq) (ha : InSeq h 1 a) (hb : InSeq h 1 b) :
      star h (a-b) f = star h a f - star h b f := by
    have := (star_bilinear h hh 1 p p hy a b f f ha hb hf hf 1 (-1)).1
    simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using this
  have hsmul (z : ℂ) (a : Seq) (ha : InSeq h 1 a) : star h (z • a) f = z • star h a f := by
    have := (star_bilinear h hh 1 p p hy a a f f ha ha hf hf z 0).1
    simpa only [zero_smul, add_zero] using this
  have hlim {l : Filter ℝ} (a : ℝ → Seq)
      (ha : Tendsto (fun s => seqNorm h 1 (a s)) l (𝓝 0)) (hm : ∀ᶠ s in l, InSeq h 1 (a s))
      (b : ℝ → Seq) (he : ∀ᶠ s in l, b s = star h (a s) f) :
      Tendsto (fun s => seqNorm h p (b s)) l (𝓝 0) := by
    have hl := ENNReal.Tendsto.mul_const (b := seqNorm h p f)
      (ENNReal.Tendsto.const_mul (a := 2) ha (Or.inr (by norm_num))) (Or.inr hf.2.ne)
    simp only [mul_zero, zero_mul] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hm, he] with s h1 h2
    rw [h2]; exact (hb _ h1).2
  have hc (a : Path) (ha : normContinuous h 1 T a) :
      normContinuous h p T (fun t => star h (a t) f) := by
    refine ⟨fun t ht => (hb _ (ha.1 t ht)).1, fun t ht => hlim _ (ha.2 t ht) ?_ _ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs using (ha.1 s hs).sub (ha.1 t ht)
    · filter_upwards [self_mem_nhdsWithin] with s hs using
        (hsub _ _ (ha.1 s hs) (ha.1 t ht)).symm
  refine ⟨hc k hC.1, hc k' hC.2.1, fun t ht => hlim _ (hC.2.2 t ht) ?_ _ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using
      (((hC.1.1 s hs.1).sub (hC.1.1 t ht)).const_smul _).sub (hC.2.1.1 t ht)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := (hC.1.1 s hs.1).sub (hC.1.1 t ht)
    rw [hsub _ _ (h1.const_smul _) (hC.2.1.1 t ht), hsmul _ _ h1,
      hsub _ _ (hC.1.1 s hs.1) (hC.1.1 t ht)]

/-- The Laplacian acts on the kernel of an ordinary convolution. -/
theorem laplacian_conv (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (k f : Seq)
    (hk : InSeq h 1 k) (hf : InSeq h p f) :
    laplacian h (conv h k f) = conv h (laplacian h k) f := by
  obtain ⟨a,ha,hac⟩ := laplacian_kernel h hh
  rw [← hac, ← hac, conv_assoc_l1_l1 h hh p hp a k f ha hk hf]

theorem laplacian_even (k : Seq) (hk : evenSeq k) : evenSeq (laplacian h k) := by
  intro n
  unfold laplacian
  rw [show -n+1 = -(n-1) by ring, show -n-1 = -(n+1) by ring, hk, hk, hk]
  ring

theorem laplacian_star (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (k f : Seq)
    (hk : InSeq h 1 k) (hke : evenSeq k) (hf : InSeq h p f) :
    laplacian h (star h k f) = star h (laplacian h k) f := by
  have hy : youngExponents 1 p p := by simp [youngExponents,recip,hp]
  have hl := (laplacian_bound h hh 1 le_rfl k hk).1
  rw [even_kernel h hh 1 p p hy k f hk hf hke,
    even_kernel h hh 1 p p hy _ f hl hf (laplacian_even h k hke),
    laplacian_conv h hh p hp k f hk hf]

/-- The first-order wave operator on pairs (displacement, velocity). -/
def waveOp (hh : 0 < h) (p : Exponent) [Fact (1 ≤ p)] (c : ℝ) :
    (LE h p × LE h p) →L[ℝ] (LE h p × LE h p) :=
  (ContinuousLinearMap.snd ℝ _ _).prod
    ((c^2 : ℝ) • (lapOp h hh p).comp (ContinuousLinearMap.fst ℝ _ _))

theorem waveOp_apply (hh : 0 < h) (p : Exponent) [Fact (1 ≤ p)] (c : ℝ) (x : LE h p × LE h p) :
    waveOp h hh p c x = (x.2, (c^2 : ℝ) • lapOp h hh p x.1) := rfl

theorem normContinuous_bounded (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (T : ℝ) (u : Path)
    (hu : normContinuous h p T u) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc (0 : ℝ) T, seqNorm h p (u t) ≤ C := by
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨x,hx⟩ := lift_path h hh p T u hu.1
  have hc : ContinuousOn x (Icc 0 T) := by
    intro t ht
    rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
    refine (hu.2 t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [edist_LE, hx s hs, hx t ht]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun t ht => ?_⟩
  have := ENNReal.ofReal_le_ofReal (hC t ht)
  rwa [ofReal_norm_eq_enorm, Lp.enorm_def, hx t ht] at this

theorem star_smul_left (z : ℂ) (k f : Seq) : star h (z • k) f = z • star h k f := by
  funext n
  simp only [star, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  ring

theorem star_zero_left (f : Seq) : star h 0 f = 0 := by
  funext n; simp [star]

theorem laplacian_add (u v : Seq) : laplacian h (u+v) = laplacian h u + laplacian h v := by
  funext n; simp only [laplacian, Pi.add_apply]; ring

end

end HFLean
