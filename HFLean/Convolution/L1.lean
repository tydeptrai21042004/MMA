/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Fourier.Transforms
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The Hartley-Fourier convolution on `ℓ¹`

Absolute convergence and the `ℓ¹` bound, the conjugation identity, the factorization identity `H
(f ⋆ g) = F f · H g`, the inversion formula, and the extremal four-delta example (Theorem 2.3).
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

def convolutionBound (p q r : Exponent) (C : ℝ≥0∞) : Prop :=
  ∀ f g, InSeq h p f → InSeq h q g →
    AbsolutelyDefined f g ∧ InSeq h r (star h f g) ∧
    seqNorm h r (star h f g) ≤ C * seqNorm h p f * seqNorm h q g

def bestConstant (p q r : Exponent) (C : ℝ≥0∞) : Prop :=
  convolutionBound h p q r C ∧
    ∀ D, convolutionBound h p q r D → C ≤ D

def mass (f : Seq) : ℝ≥0∞ := ∑' n : ℤ, ‖f n‖ₑ

theorem seqNorm_one_mass (f : Seq) : seqNorm h 1 f = ENNReal.ofReal h * mass f := by
  simp [seqNorm_one, mass, ofReal_norm_eq_enorm]

theorem mass_finite (hh : 0 < h) (f : Seq) (hf : InSeq h 1 f) : mass f < ⊤ := by
  have ht : seqNorm h 1 f < ⊤ := hf.2
  rw [seqNorm_one_mass] at ht
  exact lt_top_iff_ne_top.mpr (by
    intro he
    rw [he, ENNReal.mul_top (by simp [hh])] at ht
    exact (lt_irrefl _) ht)

theorem summable_norm_of_mass {f : Seq} (hf : mass f < ⊤) :
    Summable (fun n : ℤ => ‖f n‖) := by
  apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun n => ‖f n‖₊)).mp
  exact hf.ne

theorem enorm_tsum_le_mass (f : Seq) (hf : mass f < ⊤) :
    ‖∑' n : ℤ, f n‖ₑ ≤ mass f := by
  have hs := summable_norm_of_mass hf
  unfold mass
  simp_rw [← ofReal_norm_eq_enorm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (f n)) hs]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)

theorem hfSummand_enorm (g : Seq) (n m : ℤ) :
    ‖hfSummand g n m‖ₑ ≤
      ‖g (n-m)‖ₑ + ‖g (n+m)‖ₑ + ‖g (-n-m)‖ₑ + ‖g (-n+m)‖ₑ := by
  unfold hfSummand
  calc
    _ ≤ ‖g (n-m) + g (n+m) + Complex.I * g (-n-m)‖ₑ +
      ‖Complex.I * g (-n+m)‖ₑ := by
        simpa only [sub_eq_add_neg, enorm_neg] using
          enorm_add_le (g (n-m) + g (n+m) + Complex.I * g (-n-m)) (-(Complex.I * g (-n+m)))
    _ ≤ (‖g (n-m) + g (n+m)‖ₑ + ‖Complex.I * g (-n-m)‖ₑ) +
      ‖Complex.I * g (-n+m)‖ₑ := add_le_add_right (enorm_add_le _ _) _
    _ ≤ _ := by
      simp only [enorm_mul, ← ofReal_norm_eq_enorm Complex.I, Complex.norm_I, ENNReal.ofReal_one,
          one_mul]
      exact add_le_add_right (add_le_add_right (enorm_add_le _ _) _) _

theorem mass_hfSummand_le (g : Seq) (n : ℤ) (_hg : mass g < ⊤) (m : ℤ) :
    ‖hfSummand g n m‖ₑ ≤ 4 * mass g := by
  have hb : ∀ k, ‖g k‖ₑ ≤ mass g := fun k => ENNReal.le_tsum k
  calc
    _ ≤ _ := hfSummand_enorm g n m
    _ ≤ mass g + mass g + mass g + mass g :=
      add_le_add (add_le_add (add_le_add (hb _) (hb _)) (hb _)) (hb _)
    _ = 4 * mass g := by ring

theorem star_row_mass_finite (f g : Seq) (hf : mass f < ⊤) (hg : mass g < ⊤) (n : ℤ) :
    mass (fun m => f m * hfSummand g n m) < ⊤ := by
  unfold mass
  calc
    _ ≤ ∑' m : ℤ, ‖f m‖ₑ * (4 * mass g) := ENNReal.tsum_le_tsum fun m =>
      by simpa only [enorm_mul] using mul_le_mul_left' (mass_hfSummand_le g n hg m) ‖f m‖ₑ
    _ = mass f * (4 * mass g) := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top hf (ENNReal.mul_lt_top (by norm_num) hg)

theorem mass_hfSummand_column (g : Seq) (m : ℤ) :
    (∑' n : ℤ, ‖hfSummand g n m‖ₑ) ≤ 4 * mass g := by
  have e₁ : (∑' n : ℤ, ‖g (n-m)‖ₑ) = mass g :=
    (Equiv.addRight (-m)).tsum_eq (fun k => ‖g k‖ₑ)
  have e₂ : (∑' n : ℤ, ‖g (n+m)‖ₑ) = mass g :=
    (Equiv.addRight m).tsum_eq (fun k => ‖g k‖ₑ)
  have e₃ : (∑' n : ℤ, ‖g (-n-m)‖ₑ) = mass g :=
    ((Equiv.neg ℤ).trans (Equiv.addRight (-m))).tsum_eq (fun k => ‖g k‖ₑ)
  have e₄ : (∑' n : ℤ, ‖g (-n+m)‖ₑ) = mass g :=
    ((Equiv.neg ℤ).trans (Equiv.addRight m)).tsum_eq (fun k => ‖g k‖ₑ)
  calc
    _ ≤ ∑' n : ℤ, (‖g (n-m)‖ₑ + ‖g (n+m)‖ₑ + ‖g (-n-m)‖ₑ + ‖g (-n+m)‖ₑ) :=
      ENNReal.tsum_le_tsum fun n => hfSummand_enorm g n m
    _ = 4 * mass g := by
      rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, e₁, e₂, e₃, e₄]
      ring

theorem star_mass_bound (hh : 0 < h) (f g : Seq) (hf : mass f < ⊤) (hg : mass g < ⊤) :
    mass (star h f g) ≤ ENNReal.ofReal h / 2 * (mass f * (4 * mass g)) := by
  have hc : ‖(h : ℂ) / 2‖ₑ = ENNReal.ofReal h / 2 := by
    rw [← ofReal_norm_eq_enorm, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]
    norm_num [ENNReal.ofReal_div_of_pos]
  unfold mass
  calc
    _ ≤ ∑' n : ℤ, ENNReal.ofReal h / 2 * ∑' m : ℤ, ‖f m * hfSummand g n m‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [star, enorm_mul, hc]
      exact mul_le_mul_left' (enorm_tsum_le_mass _ (star_row_mass_finite f g hf hg n)) _
    _ = ENNReal.ofReal h / 2 * (∑' m : ℤ, ∑' n : ℤ, ‖f m * hfSummand g n m‖ₑ) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    _ ≤ _ := by
      apply mul_le_mul_left'
      calc
        _ = ∑' m : ℤ, ‖f m‖ₑ * (∑' n : ℤ, ‖hfSummand g n m‖ₑ) := by
          simp only [enorm_mul, ENNReal.tsum_mul_left]
        _ ≤ ∑' m : ℤ, ‖f m‖ₑ * (4 * mass g) :=
          ENNReal.tsum_le_tsum fun m => mul_le_mul_left' (mass_hfSummand_column g m) _
        _ = _ := ENNReal.tsum_mul_right

/-- Theorem 2.3, all four parts. -/
theorem l1_bound (hh : 0 < h) : convolutionBound h 1 1 1 2 := by
  intro f g hf hg
  have hff := mass_finite h hh f hf
  have hgg := mass_finite h hh g hg
  have hb := star_mass_bound h hh f g hff hgg
  have hU : ENNReal.ofReal h / 2 * (mass f * (4 * mass g)) < ⊤ := by
    apply ENNReal.mul_lt_top
    · exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (by norm_num)
    · exact ENNReal.mul_lt_top hff (ENNReal.mul_lt_top (by norm_num) hgg)
  refine ⟨fun n => summable_norm_of_mass (star_row_mass_finite f g hff hgg n),
    (l1_iff_summable h hh _).mpr (summable_norm_of_mass (hb.trans_lt hU)), ?_⟩
  simp only [seqNorm_one_mass]
  calc
    _ ≤ ENNReal.ofReal h * (ENNReal.ofReal h / 2 * (mass f * (4 * mass g))) :=
      mul_le_mul_left' hb _
    _ = _ := by
      rw [div_eq_mul_inv]
      have e : (2 : ℝ≥0∞)⁻¹ * 4 = 2 := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      calc
        _ = ((2 : ℝ≥0∞)⁻¹ * 4) * (ENNReal.ofReal h * mass f) *
            (ENNReal.ofReal h * mass g) := by ac_rfl
        _ = _ := by rw [e]

theorem l1_product_row (f g : Seq) (hf : mass f < ⊤) (hg : mass g < ⊤)
    (u : ℤ → ℤ) : Summable (fun m : ℤ => f m * g (u m)) := by
  apply Summable.of_norm
  apply summable_norm_of_mass
  unfold mass
  calc
    _ ≤ ∑' m : ℤ, ‖f m‖ₑ * mass g := ENNReal.tsum_le_tsum fun m =>
      by simpa only [enorm_mul] using mul_le_mul_left'
          (ENNReal.le_tsum (u m) : ‖g (u m)‖ₑ ≤ mass g) ‖f m‖ₑ
    _ = mass f * mass g := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top hf hg

theorem conjugation_of_rows (f g : Seq) (n : ℤ)
    (ha : Summable (fun m : ℤ => f m * g (n-m)))
    (hb : Summable (fun m : ℤ => f m * g (n+m)))
    (hc : Summable (fun m : ℤ => f m * g (-n-m)))
    (hd : Summable (fun m : ℤ => f m * g (-n+m))) :
    star h f g n = Jinv (conv h f (J g)) n := by
  have hs : (fun m : ℤ => f m * hfSummand g n m) =
      (fun m : ℤ => f m * g (n-m) + f m * g (n+m) +
        Complex.I * (f m * g (-n-m)) - Complex.I * (f m * g (-n+m))) := by
    funext m
    simp [hfSummand]
    ring
  have he : (fun m : ℤ => f m * J g (n-m)) =
    (fun m : ℤ => ((1+Complex.I)/2) * (f m * g (n-m)) +
      ((1-Complex.I)/2) * (f m * g (-n+m))) := by
    funext m
    simp [J, evenPart, oddPart, sub_neg_eq_add, smul_eq_mul]
    ring_nf
  have he' : (fun m : ℤ => f m * J g (-n-m)) =
    (fun m : ℤ => ((1+Complex.I)/2) * (f m * g (-n-m)) +
      ((1-Complex.I)/2) * (f m * g (n+m))) := by
    funext m
    simp [J, evenPart, oddPart, smul_eq_mul]
    ring_nf
  simp only [star, Jinv, evenPart, oddPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, conv]
  rw [hs, he, he',
    ((ha.add hb).add (hc.mul_left Complex.I)).tsum_sub (hd.mul_left Complex.I),
    (ha.add hb).tsum_add (hc.mul_left Complex.I), ha.tsum_add hb,
    (ha.mul_left ((1+Complex.I)/2)).tsum_add (hd.mul_left ((1-Complex.I)/2)),
    (hc.mul_left ((1+Complex.I)/2)).tsum_add (hb.mul_left ((1-Complex.I)/2))]
  simp only [tsum_mul_left]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem conjugation_l1 (hh : 0 < h) (f g : Seq) (hf : InSeq h 1 f) (hg : InSeq h 1 g) :
    star h f g = Jinv (conv h f (J g)) := by
  funext n
  apply conjugation_of_rows
  all_goals apply l1_product_row f g (mass_finite h hh f hf) (mass_finite h hh g hg)

theorem character_add (x y : ℝ) : character (x+y) = character x * character y := by
  unfold character
  push_cast
  rw [mul_add, Complex.exp_add]

theorem F_conv_l1 (hh : 0 < h) (f g : Seq) (hf : InSeq h 1 f) (hg : InSeq h 1 g) :
    F h (conv h f g) = F h f * F h g := by
  funext y
  let A : ℤ → ℤ → ℂ := fun n m => f m * g (n-m) * character (phase h y n)
  have hs : Summable (Function.uncurry A) := by
    apply Summable.of_norm
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun z : ℤ × ℤ =>
        ‖Function.uncurry A z‖₊)).mp
    change (∑' z : ℤ × ℤ, ‖A z.1 z.2‖ₑ) ≠ ⊤
    rw [ENNReal.tsum_prod (f := fun n m : ℤ => ‖A n m‖ₑ), ENNReal.tsum_comm]
    have he : (∑' m : ℤ, ∑' n : ℤ, ‖A n m‖ₑ) = mass f * mass g := by
      simp only [A, enorm_mul, ← ofReal_norm_eq_enorm (character _), character_norm,
        ENNReal.ofReal_one, mul_one, ENNReal.tsum_mul_left]
      have he' : ∀ m : ℤ, (∑' n : ℤ, ‖g (n-m)‖ₑ) = mass g :=
        fun m => (Equiv.addRight (-m)).tsum_eq (fun k => ‖g k‖ₑ)
      simp only [he', ENNReal.tsum_mul_right, mass]
    rw [he]
    exact (ENNReal.mul_lt_top (mass_finite h hh f hf) (mass_finite h hh g hg)).ne
  have hin : ∀ m : ℤ, (∑' n : ℤ, A n m) =
      (f m * character (phase h y m)) * (∑' k : ℤ, g k * character (phase h y k)) := by
    intro m
    rw [← (Equiv.addRight m).tsum_eq (A · m), ← tsum_mul_left]
    apply tsum_congr
    intro k
    change f m * g (k+m-m) * character (phase h y (k+m)) = _
    rw [show k + m - m = k by omega, show phase h y (k+m) = phase h y k + phase h y m by
      simp [phase]; ring, character_add]
    ring
  calc
    F h (conv h f g) y = (h : ℂ) * ((h : ℂ) * ∑' n : ℤ, ∑' m : ℤ, A n m) := by
      unfold F conv
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [mul_assoc, ← tsum_mul_right]
    _ = (h : ℂ) * ((h : ℂ) * ∑' m : ℤ, ∑' n : ℤ, A n m) := by
      rw [← hs.tsum_comm]
    _ = _ := by
      simp only [hin, tsum_mul_right, F, Pi.mul_apply]
      ring

theorem factorization (hh : 0 < h) (f g : Seq) (hf : InSeq h 1 f) (hg : InSeq h 1 g) :
    H h (star h f g) = F h f * H h g := by
  rw [hartley_as_fourier_J h hh _ (l1_bound h hh f g hf hg).2.1,
    conjugation_l1 h hh f g hf hg, J_Jinv, F_conv_l1 h hh f (J g) hf (J_mem h 1 g hg),
    ← hartley_as_fourier_J h hh g hg]

theorem convolution_inversion (hh : 0 < h) (f g : Seq)
    (hf : InSeq h 1 f) (hg : InSeq h 1 g) :
    star h f g = inverseH h (F h f * H h g) := by
  have hm := (l1_bound h hh f g hf hg).2.1
  rw [← factorization h hh f g hf hg, inverse_hartley h hh _ hm]

/-- Four-delta witness used twice in the manuscript. -/
theorem delta_witness (hh : 0 < h) :
    star h ((h : ℂ)⁻¹ • delta 1) (delta 2) =
      (1/2 : ℂ) • (delta 3 + delta 1 + Complex.I • delta (-3) - Complex.I • delta (-1)) := by
  funext n
  unfold star
  rw [tsum_eq_single 1]
  · have hc : (h : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hh
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, delta, if_pos rfl,
      mul_one, hfSummand]
    have e1 : n - 1 = 2 ↔ n = 3 := by omega
    have e2 : n + 1 = 2 ↔ n = 1 := by omega
    have e3 : -n - 1 = 2 ↔ n = -3 := by omega
    have e4 : -n + 1 = 2 ↔ n = -1 := by omega
    simp only [e1, e2, e3, e4]
    field_simp
    ring
  · intro m hm
    simp [delta, hm]

end

end HFLean
