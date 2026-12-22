/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Convolution.OrdinaryYoung
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Algebraic structure of the Hartley-Fourier convolution

The parity and conjugation formulas for general exponents, bilinearity, the one-sided identity,
non-commutativity and non-associativity (Property 1), and the Banach module structure over the
convolution algebra `ℓ¹`.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

theorem four_rows (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) (n : ℤ) :
    Summable (fun m : ℤ => f m * g (n-m)) ∧
    Summable (fun m : ℤ => f m * g (n+m)) ∧
    Summable (fun m : ℤ => f m * g (-n-m)) ∧
    Summable (fun m : ℤ => f m * g (-n+m)) := by
  have h₁ := (ordinary_young h hh p q r he f g hf hg).1
  have h₂ := (ordinary_young h hh p q r he f (reflect g) hf (reflect_mem h q g hg)).1
  refine ⟨(h₁ n).of_norm, ?_, (h₁ (-n)).of_norm, ?_⟩
  · simpa [reflect, neg_sub, sub_neg_eq_add, add_comm] using (h₂ (-n)).of_norm
  · simpa [reflect, neg_sub, sub_eq_add_neg, add_comm] using (h₂ n).of_norm

theorem parity_formula (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) :
    star h f g = conv h (evenPart f) g + Complex.I • reflect (conv h (oddPart f) g) := by
  funext n
  obtain ⟨ha,hb,hc,hd⟩ := four_rows h hh p q r he f g hf hg n
  have hb' : Summable (fun m : ℤ => f (-m) * g (n-m)) := by
    have hh := (Equiv.neg ℤ).summable_iff.mpr hb
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using hh
  have hd' : Summable (fun m : ℤ => f (-m) * g (-n-m)) := by
    have hh := (Equiv.neg ℤ).summable_iff.mpr hd
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using hh
  have eb : (∑' m : ℤ, f (-m) * g (n-m)) = ∑' m : ℤ, f m * g (n+m) := by
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using
      (Equiv.neg ℤ).tsum_eq (fun m : ℤ => f m * g (n+m))
  have ed : (∑' m : ℤ, f (-m) * g (-n-m)) = ∑' m : ℤ, f m * g (-n+m) := by
    simpa [Function.comp_def, sub_eq_add_neg, add_comm] using
      (Equiv.neg ℤ).tsum_eq (fun m : ℤ => f m * g (-n+m))
  have e₁ : (fun m : ℤ => evenPart f m * g (n-m)) =
      fun m => (1/2 : ℂ) * (f m * g (n-m) + f (-m) * g (n-m)) := by
    funext m
    unfold evenPart
    ring
  have e₂ : (fun m : ℤ => oddPart f m * g (-n-m)) =
      fun m => (1/2 : ℂ) * (f m * g (-n-m) - f (-m) * g (-n-m)) := by
    funext m
    unfold oddPart
    ring
  have e₃ : (fun m : ℤ => f m * hfSummand g n m) =
      fun m => f m * g (n-m) + f m * g (n+m) +
        Complex.I * (f m * g (-n-m)) - Complex.I * (f m * g (-n+m)) := by
    funext m
    unfold hfSummand
    ring
  simp only [star, conv, reflect, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e₁, e₂, e₃, tsum_mul_left, tsum_mul_left, ha.tsum_add hb', hc.tsum_sub hd',
    eb, ed, ((ha.add hb).add (hc.mul_left Complex.I)).tsum_sub (hd.mul_left Complex.I),
    (ha.add hb).tsum_add (hc.mul_left Complex.I), ha.tsum_add hb, tsum_mul_left, tsum_mul_left]
  ring

theorem conjugation_formula (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) :
    star h f g = Jinv (conv h f (J g)) := by
  funext n
  obtain ⟨ha,hb,hc,hd⟩ := four_rows h hh p q r he f g hf hg n
  exact conjugation_of_rows h f g n ha hb hc hd

theorem even_kernel (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r)
    (f g : Seq) (hf : InSeq h p f) (hg : InSeq h q g) (heven : evenSeq f) :
    star h f g = conv h f g := by
  have he' : evenPart f = f := by
    funext n
    simp only [evenPart, heven n]
    ring
  have ho' : oddPart f = 0 := by
    funext n
    simp [oddPart, heven n]
  rw [parity_formula h hh p q r he f g hf hg, he', ho']
  funext n
  simp [conv, reflect]

/-- Property 1: both linearity laws, identity, counterexamples and no two-sided identity. -/
theorem star_bilinear (hh : 0 < h) (p q r : Exponent) (he : youngExponents p q r)
    (f f' g g' : Seq) (hf : InSeq h p f) (hf' : InSeq h p f')
    (hg : InSeq h q g) (hg' : InSeq h q g') (a b : ℂ) :
    star h (a • f + b • f') g = a • star h f g + b • star h f' g ∧
    star h f (a • g + b • g') = a • star h f g + b • star h f g' := by
  have hs (u v : Seq) (hu : InSeq h p u) (hv : InSeq h q v) (n : ℤ) :
      Summable (fun m : ℤ => u m * hfSummand v n m) := by
    obtain ⟨ha,hb,hc,hd⟩ := four_rows h hh p q r he u v hu hv n
    have e : (fun m : ℤ => u m * hfSummand v n m) = fun m =>
      u m * v (n-m) + u m * v (n+m) + Complex.I * (u m * v (-n-m)) -
      Complex.I * (u m * v (-n+m)) := by
      funext m
      unfold hfSummand
      ring
    rw [e]
    exact ((ha.add hb).add (hc.mul_left Complex.I)).sub (hd.mul_left Complex.I)
  constructor
  · funext n
    simp only [star, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : (fun m : ℤ => (a * f m + b * f' m) * hfSummand g n m) = fun m =>
        a * (f m * hfSummand g n m) + b * (f' m * hfSummand g n m) := by
      funext m
      ring
    rw [e, ((hs f g hf hg n).mul_left a).tsum_add ((hs f' g hf' hg n).mul_left b),
      tsum_mul_left, tsum_mul_left]
    ring
  · funext n
    simp only [star, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : (fun m : ℤ => f m * hfSummand (a • g + b • g') n m) = fun m =>
        a * (f m * hfSummand g n m) + b * (f m * hfSummand g' n m) := by
      funext m
      simp only [hfSummand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, ((hs f g hf hg n).mul_left a).tsum_add ((hs f g' hf hg' n).mul_left b),
      tsum_mul_left, tsum_mul_left]
    ring

theorem left_identity (hh : 0 < h) (g : Seq) :
    star h (identitySeq h) g = g := by
  funext n
  unfold star
  rw [tsum_eq_single 0]
  · have hc : (h : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hh
    simp [identitySeq, delta, hfSummand]
    field_simp
    ring
  · intro m hm
    simp [identitySeq, delta, hm]

theorem delta_in_l1 (hh : 0 < h) (j : ℤ) : InSeq h 1 (delta j) := by
  apply (l1_iff_summable h hh _).mpr
  apply summable_of_ne_finset_zero (s := {j})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [delta, hn]

theorem identity_in_l1 (hh : 0 < h) : InSeq h 1 (identitySeq h) := by
  exact (delta_in_l1 h hh 0).const_smul (h : ℂ)⁻¹

theorem mass_delta (j : ℤ) : mass (delta j) = 1 := by
  unfold mass
  rw [tsum_eq_single j]
  · simp [delta]
  · intro n hn
    simp [delta, hn]

theorem mass_smul (a : ℂ) (f : Seq) : mass (a • f) = ‖a‖ₑ * mass f := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, enorm_mul, ENNReal.tsum_mul_left]

theorem mass_delta_example :
    mass ((1/2 : ℂ) • (delta 3 + delta 1 + Complex.I • delta (-3) - Complex.I • delta (-1))) = 2 :=
        by
  unfold mass
  rw [tsum_eq_sum (s := ({3, 1, -3, -1} : Finset ℤ))]
  · norm_num [delta, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, enorm_mul,
      ← ofReal_norm_eq_enorm, norm_div, Complex.norm_I]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [delta, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]

theorem l1_sharp (hh : 0 < h) : bestConstant h 1 1 1 2 := by
  refine ⟨l1_bound h hh, ?_⟩
  intro D hD
  have hB := (hD ((h : ℂ)⁻¹ • delta 1) (delta 2)
    ((delta_in_l1 h hh 1).const_smul _) (delta_in_l1 h hh 2)).2.2
  rw [delta_witness h hh] at hB
  simp only [seqNorm_one_mass] at hB
  rw [mass_delta_example] at hB
  simp only [mass_smul, mass_delta, mul_one] at hB
  have hn : ‖(h : ℂ)⁻¹‖ₑ = (ENNReal.ofReal h)⁻¹ := by
    rw [← ofReal_norm_eq_enorm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hh.le,
      ENNReal.ofReal_inv_of_pos hh]
  rw [hn, ENNReal.mul_inv_cancel (by simp [hh]) ENNReal.ofReal_ne_top, mul_one,
      mul_comm (ENNReal.ofReal h) 2] at hB
  exact (ENNReal.mul_le_mul_right (by simp [hh]) ENNReal.ofReal_ne_top).mp hB

theorem star_delta_left (hh : 0 < h) (j n : ℤ) (g : Seq) :
    star h ((h : ℂ)⁻¹ • delta j) g n = hfSummand g n j / 2 := by
  unfold star
  rw [tsum_eq_single j]
  · have hc : (h : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hh
    simp [delta, smul_eq_mul]
    field_simp
    ring
  · intro m hm
    simp [delta, hm]

theorem noncomm_witness (hh : 0 < h) :
    star h (identitySeq h) ((h : ℂ)⁻¹ • delta 1) ≠
      star h ((h : ℂ)⁻¹ • delta 1) (identitySeq h) := by
  intro he
  have hv := congrFun he (1 : ℤ)
  rw [left_identity h hh, star_delta_left h hh] at hv
  norm_num [identitySeq, hfSummand, delta, Pi.smul_apply, smul_eq_mul] at hv
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  field_simp at hv
  have hr := congrArg Complex.re hv
  norm_num at hr

theorem noncommutative (hh : 0 < h) :
    ∃ f g, InSeq h 1 f ∧ InSeq h 1 g ∧ star h f g ≠ star h g f := by
  exact ⟨identitySeq h, (h : ℂ)⁻¹ • delta 1, identity_in_l1 h hh,
    (delta_in_l1 h hh 1).const_smul _, noncomm_witness h hh⟩

theorem conv_right_identity (hh : 0 < h) (f : Seq) : conv h f (identitySeq h) = f := by
  funext n
  unfold conv
  rw [tsum_eq_single n]
  · have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    simp [identitySeq, delta]
    field_simp
  · intro m hm
    have he : n-m ≠ 0 := by omega
    simp [identitySeq, delta, he]

theorem identity_even : evenSeq (identitySeq h) := by
  intro n
  have he : -n = 0 ↔ n = 0 := by omega
  simp [identitySeq, delta, he]

theorem right_identity_odd (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f)
    (ho : ∀ n, f (-n) = -f n) :
    star h f (identitySeq h) = -Complex.I • f := by
  rw [conjugation_l1 h hh _ _ hf (identity_in_l1 h hh),
    J_even (identity_even h), conv_right_identity h hh]
  funext n
  simp [Jinv, evenPart, oddPart, ho, smul_eq_mul]

theorem nonassociative (hh : 0 < h) :
    ∃ f g k, InSeq h 1 f ∧ InSeq h 1 g ∧ InSeq h 1 k ∧
      star h (star h f g) k ≠ star h f (star h g k) := by
  let f : Seq := delta 1 - delta (-1)
  have hf : InSeq h 1 f := (delta_in_l1 h hh 1).sub (delta_in_l1 h hh (-1))
  have ho : ∀ n, f (-n) = -f n := by
    intro n
    have e1 : -n = 1 ↔ n = -1 := by omega
    have e2 : -n = -1 ↔ n = 1 := by omega
    simp only [f, Pi.sub_apply, delta, e1, e2]
    ring
  have hfo : InSeq h 1 (-Complex.I • f) := hf.const_smul _
  have hoo : ∀ n, (-Complex.I • f) (-n) = -(-Complex.I • f) n := by
    intro n
    simp [Pi.smul_apply, smul_eq_mul, ho]
  refine ⟨f, identitySeq h, identitySeq h, hf, identity_in_l1 h hh,
    identity_in_l1 h hh, ?_⟩
  rw [right_identity_odd h hh f hf ho, right_identity_odd h hh _ hfo hoo,
    left_identity h hh, right_identity_odd h hh f hf ho]
  intro he
  have hv := congrFun he (1 : ℤ)
  simp [f, delta, smul_eq_mul, Complex.I_mul_I] at hv
  have hr := congrArg Complex.re hv
  norm_num at hr

theorem no_two_sided_identity (hh : 0 < h) :
    ¬ ∃ u, InSeq h 1 u ∧ ∀ f, InSeq h 1 f →
      star h u f = f ∧ star h f u = f := by
  rintro ⟨u, hu, hid⟩
  have he : u = identitySeq h := by
    rw [← left_identity h hh u]
    exact (hid _ (identity_in_l1 h hh)).2
  have hf := (delta_in_l1 h hh 1).const_smul (h : ℂ)⁻¹
  apply noncomm_witness h hh
  rw [← he]
  exact (hid _ hf).1.trans (hid _ hf).2.symm

theorem Jinv_mem (p : Exponent) (f : Seq) (hf : InSeq h p f) : InSeq h p (Jinv f) :=
  (evenPart_mem h p f hf).sub ((oddPart_mem h p f hf).const_smul _)

theorem J_sub (f g : Seq) : J (f-g) = J f-J g := by
  funext n
  simp only [J, evenPart, oddPart, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem seq_bounded (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q) (f : Seq) (hf : InSeq h q f) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n, ‖f n‖ₑ ≤ C := by
  by_cases ht : q = ⊤
  · subst q
    refine ⟨seqNorm h ⊤ f, hf.2, ?_⟩
    intro n
    rw [seq_norm_infty h hh]
    simpa only [ofReal_norm_eq_enorm] using (le_iSup (fun n : ℤ => ENNReal.ofReal ‖f n‖) n)
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have hq' := ENNReal.toReal_pos hq0 ht
  have hs : (∑' n : ℤ, ‖f n‖ₑ ^ q.toReal) < ⊤ := by
    have hb := ENNReal.rpow_lt_top_of_nonneg hq'.le hf.2.ne
    change seqNorm h q f ^ q.toReal < ⊤ at hb
    rw [weighted_rpow_sum h q hq0 ht] at hb
    by_contra! he
    rw [top_le_iff.mp he, ENNReal.mul_top (by simp [hh])] at hb
    exact (lt_irrefl _) hb
  refine ⟨(∑' n : ℤ, ‖f n‖ₑ ^ q.toReal) ^ q.toReal⁻¹,
    ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq'.le) hs.ne, ?_⟩
  intro n
  apply (ENNReal.rpow_le_rpow_iff hq').mp
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hq'.ne', ENNReal.rpow_one]
  exact ENNReal.le_tsum n

theorem conv_assoc_l1_l1 (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q)
    (a b f : Seq) (ha : InSeq h 1 a) (hb : InSeq h 1 b) (hf : InSeq h q f) :
    conv h (conv h a b) f = conv h a (conv h b f) := by
  obtain ⟨C,hC,hfb⟩ := seq_bounded h hh q hq f hf
  funext n
  let S : ℤ → ℤ → ℂ := fun m k => a k * b (m-k) * f (n-m)
  have hs : Summable (Function.uncurry S) := by
    apply Summable.of_norm
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun z : ℤ × ℤ =>
        ‖Function.uncurry S z‖₊)).mp
    change (∑' z : ℤ × ℤ, ‖S z.1 z.2‖ₑ) ≠ ⊤
    rw [ENNReal.tsum_prod (f := fun m k : ℤ => ‖S m k‖ₑ), ENNReal.tsum_comm]
    have he : (∑' k : ℤ, ∑' m : ℤ, ‖S m k‖ₑ) ≤ (mass a * mass b) * C := by
      calc
        _ ≤ ∑' k : ℤ, ∑' m : ℤ, (‖a k‖ₑ * ‖b (m-k)‖ₑ) * C := by
          apply ENNReal.tsum_le_tsum
          intro k
          apply ENNReal.tsum_le_tsum
          intro m
          simp only [S,enorm_mul]
          exact mul_le_mul_left' (hfb _) _
        _ = _ := by
          have e (k : ℤ) : (∑' m : ℤ, ‖b (m-k)‖ₑ) = mass b :=
            (Equiv.addRight (-k)).tsum_eq (fun m => ‖b m‖ₑ)
          simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, e]
          rw [ENNReal.tsum_mul_right]
          rfl
    exact (he.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (mass_finite h hh a ha) (mass_finite h hh b hb)) hC)).ne
  have hin (k : ℤ) : (∑' m : ℤ, S m k) = a k * ∑' m : ℤ, b m * f (n-k-m) := by
    rw [← (Equiv.addRight k).tsum_eq (S · k), ← tsum_mul_left]
    apply tsum_congr
    intro m
    change a k * b (m+k-k) * f (n-(m+k)) = _
    rw [show m+k-k = m by omega, show n-(m+k) = n-k-m by omega, mul_assoc]
  calc
    conv h (conv h a b) f n = (h : ℂ) * ((h : ℂ) * ∑' m : ℤ, ∑' k : ℤ, S m k) := by
      unfold conv
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      rw [mul_assoc, ← tsum_mul_right]
    _ = (h : ℂ) * ((h : ℂ) * ∑' k : ℤ, ∑' m : ℤ, S m k) := by rw [← hs.tsum_comm]
    _ = _ := by
      simp only [hin,conv]
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      ring

/-- Module law and contractive action in the transported norm. -/
theorem module_law (hh : 0 < h) (q : Exponent) (hq : 1 ≤ q)
    (a b f : Seq) (ha : InSeq h 1 a) (hb : InSeq h 1 b) (hf : InSeq h q f) :
    star h (conv h a b) f = star h a (star h b f) ∧
    seqNorm h q (J (star h a f)) ≤ seqNorm h 1 a * seqNorm h q (J f) := by
  have he : youngExponents 1 q q := by simp [youngExponents, hq, recip]
  have he1 : youngExponents 1 1 1 := by simp [youngExponents,recip]
  have hab := (ordinary_young h hh 1 1 1 he1 a b ha hb).2.1
  have hbf := (ordinary_young h hh 1 q q he b (J f) hb (J_mem h q f hf)).2.1
  have hsf : InSeq h q (star h b f) := by
    rw [conjugation_formula h hh 1 q q he b f hb hf]
    exact Jinv_mem h q _ hbf
  constructor
  · rw [conjugation_formula h hh 1 q q he (conv h a b) f hab hf,
      conjugation_formula h hh 1 q q he a (star h b f) ha hsf,
      conjugation_formula h hh 1 q q he b f hb hf, J_Jinv,
      conv_assoc_l1_l1 h hh q hq a b (J f) ha hb (J_mem h q f hf)]
  · rw [conjugation_formula h hh 1 q q he a f ha hf, J_Jinv]
    exact (ordinary_young h hh 1 q q he a (J f) ha (J_mem h q f hf)).2.2

def transportedDist (q : Exponent) (f g : Seq) := seqNorm h q (J (f-g))

theorem module_complete (_hh : 0 < h) (q : Exponent) (hq : 1 ≤ q)
    (f : ℕ → Seq) (hf : ∀ n, InSeq h q (f n))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      transportedDist h q (f m) (f n) < ε) :
    ∃ g, InSeq h q g ∧ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ N : ℕ, ∀ n, N ≤ n → transportedDist h q (f n) g < ε := by
  letI : Fact (1 ≤ q) := ⟨hq⟩
  let u : ℕ → Lp ℂ q (latticeMeasure h) := fun n => (J_mem h q (f n) (hf n)).toLp (J (f n))
  have hdist (m n : ℕ) : edist (u m) (u n) = transportedDist h q (f m) (f n) := by
    rw [transportedDist,J_sub,seqNorm]
    exact Lp.edist_toLp_toLp _ _ _ _
  have hu : CauchySeq u := EMetric.cauchySeq_iff.mpr (by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun m hm n hn => by rw [hdist]; exact hN m n hm hn⟩)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨Jinv (⇑v), Jinv_mem h q _ (Lp.memLp (v : Lp ℂ q (latticeMeasure h))), ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := EMetric.tendsto_atTop.mp hv ε hε
  refine ⟨N,fun n hn => ?_⟩
  rw [transportedDist, J_sub,J_Jinv,seqNorm]
  have he : edist (u n) v = eLpNorm (J (f n) - ⇑v) q (latticeMeasure h) := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((J_mem h q (f n) (hf n)).coeFn_toLp.sub (Filter.EventuallyEq.refl _ _))
  rw [← he]
  exact hN n hn

end

end HFLean
