/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Equations.Evolution
import HFLean.Equations.Kernels

/-!
# The wave equation on `T_h`

Theorem 5.1 and Remark 6.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

theorem kernel_initial (hh : 0 < h) (c κ : ℝ) (_hc : 0 < c) :
    K h c 0 = identitySeq h ∧ waveJ h c 0 = 0 ∧ G h κ 0 = identitySeq h := by
  have hK : waveCos h c 0 = fun _ => 1 := by funext y; simp [waveCos]
  have hJ : waveSin h c 0 = 0 := by
    funext y
    simp [waveSin]
  have hG : heatMultiplier h κ 0 = fun _ => 1 := by funext y; simp [heatMultiplier]
  have hI : inverseF h (fun _ => 1) = identitySeq h := by
    funext n
    simp only [inverseF, one_mul, frequency_character_orthogonal h hh, identitySeq, delta]
    split <;> simp_all
  constructor
  · simpa [K, hK] using hI
  constructor
  · funext n
    simp [waveJ, hJ, inverseF]
  · simpa [G, hG] using hI

/-- The Fourier transforms of the wave kernels are the prescribed multipliers. -/
theorem wave_kernel_transforms (hh : 0 < h) (c t : ℝ) :
    F h (K h c t) = waveCos h c t ∧ F h (waveJ h c t) = waveSin h c t :=
  ⟨F_inverseF h hh _ (slice_contDiff _ (waveCos_contDiff_joint h c) t) (waveCos_periodic h hh c t),
    F_inverseF h hh _ (waveSin_contDiff h c t) (waveSin_periodic h hh c t)⟩

/-- The wave kernels are twice continuously differentiable in time in the norm of `ℓ¹`, and they
satisfy the wave equation. The bounds come from two integrations by parts in `y`. -/
theorem wave_kernel_norm_derivatives (hh : 0 < h) (T c : ℝ) (_hT : 0 < T) (_hc : 0 < c) :
    ∃ v a v' a', C2Path h 1 T (K h c) v a ∧ C2Path h 1 T (waveJ h c) v' a' ∧
      v 0 = 0 ∧ v' 0 = identitySeq h ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        a t = ((c^2 : ℝ) : ℂ) • laplacian h (K h c t) ∧
        a' t = ((c^2 : ℝ) : ℂ) • laplacian h (waveJ h c t) := by
  -- the multipliers and their time derivatives
  let C : ℝ × ℝ → ℂ := fun z => waveCos h c z.1 z.2
  let S : ℝ × ℝ → ℂ := fun z => waveSin h c z.1 z.2
  let q : ℂ := ((c^2 : ℝ) : ℂ)
  let C' : ℝ × ℝ → ℂ := fun z => q * (-((w h z.2 : ℝ) : ℂ) ^ 2 * C z)
  let S' : ℝ × ℝ → ℂ := fun z => q * (-((w h z.2 : ℝ) : ℂ) ^ 2 * S z)
  have hC : ContDiff ℝ 2 C := waveCos_contDiff_joint h c
  have hS : ContDiff ℝ 2 S := waveSin_contDiff_joint h c
  have hC' : ContDiff ℝ 2 C' := contDiff_const.mul ((w_sq_contDiff_joint h).mul hC)
  have hS' : ContDiff ℝ 2 S' := contDiff_const.mul ((w_sq_contDiff_joint h).mul hS)
  have pC (t : ℝ) : Function.Periodic (fun y => C (t, y)) (2 * Real.pi / h) :=
    waveCos_periodic h hh c t
  have pS (t : ℝ) : Function.Periodic (fun y => S (t, y)) (2 * Real.pi / h) :=
    waveSin_periodic h hh c t
  have pC' (t : ℝ) : Function.Periodic (fun y => C' (t, y)) (2 * Real.pi / h) := fun y =>
    congrArg (q * ·) (w_sq_periodic h hh _ (pC t) y)
  have pS' (t : ℝ) : Function.Periodic (fun y => S' (t, y)) (2 * Real.pi / h) := fun y =>
    congrArg (q * ·) (w_sq_periodic h hh _ (pS t) y)
  have dS (t y : ℝ) : HasDerivAt (fun s => S (s, y)) (C (t, y)) t := waveSin_deriv h c y t
  have hsq (y : ℝ) : -((c * w h y : ℝ) : ℂ)^2 = q * (-((w h y : ℝ) : ℂ) ^ 2) := by
    simp only [q]; push_cast; ring
  have dC (t y : ℝ) : HasDerivAt (fun s => C (s, y)) (S' (t, y)) t := by
    have h1 := waveCos_deriv h c y t
    rw [hsq y, mul_assoc] at h1
    exact h1
  have dS' (t y : ℝ) : HasDerivAt (fun s => S' (s, y)) (C' (t, y)) t :=
    ((dS t y).const_mul (-((w h y : ℝ) : ℂ) ^ 2)).const_mul q
  have k1 := kernel_C1 h hh C S' hC hS' pC pS' dC T
  have k2 := kernel_C1 h hh S' C' hS' hC' pS' pC' dS' T
  have k3 := kernel_C1 h hh S C hS hC pS pC dS T
  refine ⟨fun t => inverseF h (fun y => S' (t, y)), fun t => inverseF h (fun y => C' (t, y)),
    K h c, fun t => inverseF h (fun y => S' (t, y)), ⟨k1, k2⟩, ⟨k3, k1⟩, ?_,
    (kernel_initial h hh c 1 _hc).1, fun t _ => ⟨?_, ?_⟩⟩
  · have e : (fun y => S' (0, y)) = 0 := by
      funext y; simp [S', S, waveSin]
    funext n
    simp only [e]
    simp [inverseF]
  · simp only [C', inverseF_const_mul]
    rw [K, laplacian_inverseF h hh _ (slice_contDiff _ hC t).continuous]
  · simp only [S', inverseF_const_mul]
    rw [waveJ, laplacian_inverseF h hh _ (slice_contDiff _ hS t).continuous]

theorem wave_exists (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p)
    (T c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h p g) :
    WaveIVP h p T c f g (waveSolution h c f g) := by
  obtain ⟨v,a,v',a',hK,hJ,hv0,hv0',ha⟩ := wave_kernel_norm_derivatives h hh T c hT hc
  have hker := fun t => kernel_even_and_l1 h hh c 1 t hc
  have hin := kernel_initial h hh c 1 hc
  refine ⟨fun t => star h (v t) f + star h (v' t) g,
    fun t => star h (a t) f + star h (a' t) g,
    ⟨C1Path_add h p hp T _ _ _ _ (star_C1Path h hh p hp T _ _ hK.1 f hf)
        (star_C1Path h hh p hp T _ _ hJ.1 g hg),
      C1Path_add h p hp T _ _ _ _ (star_C1Path h hh p hp T _ _ hK.2 f hf)
        (star_C1Path h hh p hp T _ _ hJ.2 g hg)⟩, ?_, ?_, ?_⟩
  · unfold waveSolution
    rw [hin.1, hin.2.1, left_identity h hh, star_zero_left, add_zero]
  · dsimp only
    rw [hv0, hv0', left_identity h hh, star_zero_left, zero_add]
  · intro t ht
    dsimp only
    rw [(ha t ht).1, (ha t ht).2, star_smul_left, star_smul_left, waveSolution, laplacian_add,
      laplacian_star h hh p hp _ f (hker t).2.2.2.1 (hker t).1 hf,
      laplacian_star h hh p hp _ g (hker t).2.2.2.2.1 (hker t).2.1 hg, smul_add]

theorem wave_unique (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p) (T c : ℝ) (hT : 0 < T)
    (f g : Seq) (u u' : Path) (hu : WaveIVP h p T c f g u) (hu' : WaveIVP h p T c f g u') :
    Set.EqOn u u' (Icc 0 T) := by
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl,hT.le⟩
  have key (w : Path) (hw : WaveIVP h p T c f g w) :
      ∃ x : ℝ → LE h p × LE h p, (∀ t ∈ Icc (0 : ℝ) T, (⇑(x t).1 : Seq) = w t) ∧
        (⇑(x 0).1 : Seq) = f ∧ (⇑(x 0).2 : Seq) = g ∧
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (waveOp h hh p c (x t)) (Icc 0 T) t := by
    obtain ⟨v,a,hC,hw0,hv0,hode⟩ := hw
    obtain ⟨x,hx⟩ := lift_path h hh p T w hC.1.1.1
    obtain ⟨y,hy⟩ := lift_path h hh p T v hC.1.2.1.1
    have d1 := hasDeriv_of_C1 h hh p T w v hC.1 x y hx hy
    have d2 := hasDeriv_of_C1 h hh p T v a hC.2 y (fun t => (c^2 : ℝ) • lapOp h hh p (x t)) hy
      (fun t ht => by dsimp only; rw [coe_LE_smul h hh, coe_lapOp h hh, hx t ht, hode t ht])
    exact ⟨fun t => (x t, y t), hx, by rw [← hw0]; exact hx 0 h0, by rw [← hv0]; exact hy 0 h0,
      fun t ht => (d1 t ht).prodMk (d2 t ht)⟩
  obtain ⟨x,hx,hx0,hx0',hxd⟩ := key u hu
  obtain ⟨y,hy,hy0,hy0',hyd⟩ := key u' hu'
  have hE := linear_unique (waveOp h hh p c) T x y hxd hyd
    (Prod.ext (LE_ext h hh p (hx0.trans hy0.symm)) (LE_ext h hh p (hx0'.trans hy0'.symm)))
  intro t ht
  rw [← hx t ht, ← hy t ht, hE ht]

/-- Theorem 5.1, extended in the manuscript to every p including infinity.
Uniqueness is on [0,T], not on unconstrained values outside the interval. -/
theorem wave_exists_unique (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p)
    (T c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h p g) :
    WaveIVP h p T c f g (waveSolution h c f g) ∧
    ∀ u, WaveIVP h p T c f g u → Set.EqOn u (waveSolution h c f g) (Icc 0 T) := by
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  have hex := wave_exists h hh p hp T c hT hc f g hf hg
  exact ⟨hex, fun u hu => wave_unique h hh p hp T c hT f g _ _ hu hex⟩

/-- The ordinary Young relation covers all mixed-norm bounds and special
cases in Remark 6, with constant one because both kernels are even. -/
theorem wave_mixed_bound (hh : 0 < h) (c t : ℝ) (_hc : 0 < c)
    (p q r : Exponent) (he : youngExponents p q r)
    (f g : Seq) (hf : InSeq h q f) (hg : InSeq h q g)
    (hK : InSeq h p (K h c t)) (hJ : InSeq h p (waveJ h c t)) :
    InSeq h r (waveSolution h c f g t) ∧
    seqNorm h r (waveSolution h c f g t) ≤
      seqNorm h p (K h c t) * seqNorm h q f +
      seqNorm h p (waveJ h c t) * seqNorm h q g := by
  have hu := ordinary_young h hh p q r he (K h c t) f hK hf
  have hv := ordinary_young h hh p q r he (waveJ h c t) g hJ hg
  unfold waveSolution
  rw [even_kernel h hh p q r he _ f hK hf (waveK_even h hh c t),
      even_kernel h hh p q r he _ g hJ hg (waveJ_even h hh c t)]
  exact ⟨hu.2.1.add hv.2.1,
      (eLpNorm_add_le (seq_measurable h _) (seq_measurable h _) he.2.2.1).trans
    (add_le_add hu.2.2 hv.2.2)⟩

theorem wave_stability (hh : 0 < h) (c t : ℝ) (hc : 0 < c)
    (p : Exponent) (hp : 1 ≤ p) (f g f' g' : Seq)
    (hf : InSeq h p f) (hg : InSeq h p g) (hf' : InSeq h p f') (hg' : InSeq h p g') :
    seqNorm h p (waveSolution h c f g t - waveSolution h c f' g' t) ≤
      seqNorm h 1 (K h c t) * seqNorm h p (f-f') +
      seqNorm h 1 (waveJ h c t) * seqNorm h p (g-g') := by
  obtain ⟨_,_,_,hK,hJ,_⟩ := kernel_even_and_l1 h hh c 1 t hc
  have he : youngExponents 1 p p := by simp [youngExponents,recip,hp]
  have hK' := (star_bilinear h hh 1 p p he (K h c t) (K h c t) f f'
    hK hK hf hf' 1 (-1)).2
  have hJ' := (star_bilinear h hh 1 p p he (waveJ h c t) (waveJ h c t) g g'
    hJ hJ hg hg' 1 (-1)).2
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at hK' hJ'
  have hE : waveSolution h c f g t - waveSolution h c f' g' t =
      waveSolution h c (f-f') (g-g') t := by
    unfold waveSolution
    rw [hK',hJ']
    abel
  rw [hE]
  exact (wave_mixed_bound h hh c t hc 1 p p he _ _ (hf.sub hf') (hg.sub hg') hK hJ).2

/-- Remark 6 with the kernel membership discharged: for every admissible triple. -/
theorem wave_mixed_bound' (hh : 0 < h) (c t : ℝ) (hc : 0 < c) (p q r : Exponent)
    (he : youngExponents p q r) (f g : Seq) (hf : InSeq h q f) (hg : InSeq h q g) :
    InSeq h r (waveSolution h c f g t) ∧
    seqNorm h r (waveSolution h c f g t) ≤
      seqNorm h p (K h c t) * seqNorm h q f + seqNorm h p (waveJ h c t) * seqNorm h q g ∧
    seqNorm h p (K h c t) * seqNorm h q f + seqNorm h p (waveJ h c t) * seqNorm h q g < ⊤ := by
  obtain ⟨_,_,_,hK,hJ,_⟩ := kernel_even_and_l1 h hh c 1 t hc
  have hK' := l1_subset_lp h hh p he.1 _ hK
  have hJ' := l1_subset_lp h hh p he.1 _ hJ
  obtain ⟨h1,h2⟩ := wave_mixed_bound h hh c t hc p q r he f g hf hg hK' hJ'
  exact ⟨h1,h2,ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top hK'.2 hf.2, ENNReal.mul_lt_top hJ'.2 hg.2⟩⟩

/-- The wave kernels are uniformly bounded in ℓ¹ on compact time intervals. -/
theorem wave_kernels_uniform (hh : 0 < h) (T c : ℝ) (hT : 0 < T) (hc : 0 < c) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc (0 : ℝ) T,
      seqNorm h 1 (K h c t) ≤ C ∧ seqNorm h 1 (waveJ h c t) ≤ C := by
  obtain ⟨_,_,_,_,hK,hJ,_⟩ := wave_kernel_norm_derivatives h hh T c hT hc
  obtain ⟨C,hC,h1⟩ := normContinuous_bounded h hh 1 le_rfl T _ hK.1.1
  obtain ⟨D,hD,h2⟩ := normContinuous_bounded h hh 1 le_rfl T _ hJ.1.1
  exact ⟨max C D, max_lt hC hD, fun t ht =>
    ⟨(h1 t ht).trans (le_max_left _ _), (h2 t ht).trans (le_max_right _ _)⟩⟩

/-- Continuous dependence on the data, uniformly on [0,T]. -/
theorem wave_continuous_dependence (hh : 0 < h) (T c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (p : Exponent) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f g f' g', InSeq h p f → InSeq h p g → InSeq h p f' → InSeq h p g' →
      ∀ t ∈ Icc (0 : ℝ) T,
        seqNorm h p (waveSolution h c f g t - waveSolution h c f' g' t) ≤
          C * (seqNorm h p (f-f') + seqNorm h p (g-g')) := by
  obtain ⟨C,hC,hb⟩ := wave_kernels_uniform h hh T c hT hc
  refine ⟨C,hC,fun f g f' g' hf hg hf' hg' t ht => ?_⟩
  refine (wave_stability h hh c t hc p hp f g f' g' hf hg hf' hg').trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_right' (hb t ht).1 _) (mul_le_mul_right' (hb t ht).2 _)

/-- Transform-side solution of the wave problem, U = cos·Hf + (sin/(cw))·Hg. -/
theorem wave_spectral (hh : 0 < h) (c t : ℝ) (hc : 0 < c) (f g : Seq)
    (hf : InSeq h 1 f) (hg : InSeq h 1 g) :
    H h (waveSolution h c f g t) = waveCos h c t * H h f + waveSin h c t * H h g := by
  obtain ⟨_,_,_,hK,hJ,_⟩ := kernel_even_and_l1 h hh c 1 t hc
  have h1 := (l1_bound h hh _ _ hK hf).2.1
  have h2 := (l1_bound h hh _ _ hJ hg).2.1
  obtain ⟨e1,e2⟩ := wave_kernel_transforms h hh c t
  funext y
  rw [waveSolution, hartley_cos_sin h hh _ (h1.add h2)]
  have hadd : H h (star h (K h c t) f + star h (waveJ h c t) g) =
      H h (star h (K h c t) f) + H h (star h (waveJ h c t) g) := by
    have eJ (u v : Seq) : J (u+v) = (1 : ℂ) • J u + (1 : ℂ) • J v := by
      funext n; simp only [J, evenPart, oddPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hartley_as_fourier_J h hh _ (h1.add h2), hartley_as_fourier_J h hh _ h1,
      hartley_as_fourier_J h hh _ h2, eJ, F_linear h hh _ _ (J_mem h 1 _ h1) (J_mem h 1 _ h2),
      one_smul, one_smul]
  rw [← hartley_cos_sin h hh _ (h1.add h2), hadd, factorization h hh _ _ hK hf,
    factorization h hh _ _ hJ hg, e1, e2]

end

end HFLean
