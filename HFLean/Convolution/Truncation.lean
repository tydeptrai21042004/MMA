/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Fourier.RieszThorin

/-!
# Finite truncations

Finitely supported sequences, their density in `ℓp(T_h)` for `p < ∞`, and their identification with
the simple functions used in the Riesz-Thorin theorem.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

/-- Finite symmetric truncations, including for inputs not in ℓ¹. -/
def truncIndices (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)

theorem mem_truncIndices (M : ℕ) (n : ℤ) :
    n ∈ truncIndices M ↔ n.natAbs ≤ M := by
  simp [truncIndices, Finset.mem_Icc]
  omega

theorem trunc_in_l1 (hh : 0 < h) (M : ℕ) (f : Seq) : InSeq h 1 (trunc M f) := by
  apply (l1_iff_summable h hh _).mpr
  apply summable_of_ne_finset_zero (s := truncIndices M)
  intro n hn
  rw [mem_truncIndices] at hn
  simp [trunc,hn]

theorem trunc_mem (p : Exponent) (f : Seq) (hf : InSeq h p f) (M : ℕ) :
    InSeq h p (trunc M f) := by
  refine ⟨seq_measurable h _, (eLpNorm_mono fun n => ?_).trans_lt hf.2⟩
  by_cases hn : n.natAbs ≤ M <;> simp [trunc,hn]

theorem trunc_J (M : ℕ) (f : Seq) : trunc M (J f) = J (trunc M f) := by
  funext n
  by_cases hn : n.natAbs ≤ M <;>
    simp [trunc,J,evenPart,oddPart,hn,Int.natAbs_neg]

/-- Density with the actual weighted counting measure and the same truncations
as the definition of Extension. -/
theorem trunc_norm_tendsto (hh : 0 < h) (p : Exponent) (hp : 1 ≤ p)
    (ht : p ≠ ⊤) (f : Seq) (hf : InSeq h p f) :
    Tendsto (fun M => seqNorm h p (trunc M f - f)) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP := ENNReal.toReal_pos hp0 ht
  let a : ℤ → ℝ≥0∞ := fun n => ‖f n‖ₑ ^ p.toReal
  have ha : (∑' n, a n) ≠ ⊤ := by
    have hs := ENNReal.rpow_lt_top_of_nonneg hP.le hf.2.ne
    change seqNorm h p f ^ p.toReal < ⊤ at hs
    rw [weighted_rpow_sum h p hp0 ht] at hs
    intro he
    change (∑' n : ℤ, ‖f n‖ₑ ^ p.toReal) = ⊤ at he
    rw [he, ENNReal.mul_top (by simp [hh])] at hs
    exact (lt_irrefl _) hs
  have hI : Tendsto truncIndices atTop atTop :=
    Monotone.tendsto_atTop_finset
      (fun M N hMN n hn => (mem_truncIndices N n).mpr
        ((mem_truncIndices M n).mp hn |>.trans hMN))
      (fun n => ⟨n.natAbs,(mem_truncIndices _ _).mpr le_rfl⟩)
  have htail := (ENNReal.tendsto_tsum_compl_atTop_zero ha).comp hI
  have hformula (M : ℕ) : seqNorm h p (trunc M f - f) =
      (ENNReal.ofReal h * ∑' n : {n : ℤ // n ∉ truncIndices M}, a n) ^ (recip p) := by
    apply ENNReal.rpow_left_injective hP.ne'
    dsimp only
    rw [weighted_rpow_sum h p hp0 ht, ← ENNReal.rpow_mul, recip,
      inv_mul_cancel₀ hP.ne', ENNReal.rpow_one,
      show (∑' n : {n : ℤ // n ∉ truncIndices M}, a n) = ∑' n : ℤ,
        Set.indicator {n : ℤ | n ∉ truncIndices M} a n from tsum_subtype
            {n : ℤ | n ∉ truncIndices M} a]
    congr 1
    apply tsum_congr
    intro n
    by_cases hn : n.natAbs ≤ M
    · simp [trunc, a, Set.indicator, mem_truncIndices,hn, not_lt.mpr hn,
          ENNReal.zero_rpow_of_pos hP]
    · simp [trunc, a, Set.indicator, mem_truncIndices,hn, not_le.mp hn]
  simp_rw [hformula]
  have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal h) htail (Or.inr ENNReal.ofReal_ne_top)
  have hc : Tendsto (fun x : ℝ≥0∞ => x ^ recip p) (𝓝 0) (𝓝 ((0 : ℝ≥0∞) ^ recip p)) :=
    ENNReal.continuous_rpow_const.tendsto 0
  simpa [ENNReal.zero_rpow_of_pos (show 0 < recip p from inv_pos.mpr hP)] using
    hc.comp (show Tendsto (fun M => ENNReal.ofReal h *
        ∑' n : {n : ℤ // n ∉ truncIndices M}, a n) atTop (𝓝 0) by simpa using hb)

def finSupp (a : Seq) : Prop := (Function.support a).Finite

theorem trunc_finSupp (M : ℕ) (f : Seq) : finSupp (trunc M f) := by
  apply (truncIndices M).finite_toSet.subset
  intro n hn
  by_contra hc
  rw [Finset.mem_coe, mem_truncIndices] at hc
  exact hn (by simp [trunc, hc])

theorem finSupp_sub (a b : Seq) (ha : finSupp a) (hb : finSupp b) : finSupp (a-b) :=
  (ha.union hb).subset (Function.support_sub a b)

theorem finSupp_l1 (hh : 0 < h) (a : Seq) (ha : finSupp a) : InSeq h 1 a := by
  apply (l1_iff_summable h hh _).mpr
  apply summable_of_ne_finset_zero (s := ha.toFinset)
  intro n hn
  simpa using hn

theorem finSupp_reflect (a : Seq) (ha : finSupp a) : finSupp (reflect a) := by
  have : Function.support (reflect a) = (Equiv.neg ℤ) ⁻¹' Function.support a := by
    ext n; simp [reflect]
  unfold finSupp
  rw [this]
  exact ha.preimage (Equiv.neg ℤ).injective.injOn

/-- On the lattice, the simple functions with support of finite measure are the finitely supported
sequences. -/
theorem simpleFin_iff (hh : 0 < h) (a : Seq) : SimpleFin (latticeMeasure h) a ↔ finSupp a := by
  constructor
  · rintro ⟨s, rfl, hs⟩
    rw [SimpleFunc.finMeasSupp_iff_support, latticeMeasure, Measure.smul_apply, smul_eq_mul] at hs
    have hc : Measure.count (Function.support ⇑s) < ⊤ := by
      by_contra hc
      rw [not_lt, top_le_iff] at hc
      rw [hc, ENNReal.mul_top (by simp [hh])] at hs
      exact lt_irrefl _ hs
    exact Measure.count_apply_lt_top.mp hc
  · intro ha
    have hr : (Set.range a).Finite := by
      apply ((ha.image a).insert 0).subset
      rintro _ ⟨n, rfl⟩
      by_cases hn : a n = 0
      · exact Or.inl hn
      · exact Or.inr ⟨n, hn, rfl⟩
    refine ⟨⟨a, fun _ => (Set.to_countable _).measurableSet, hr⟩, rfl, ?_⟩
    rw [SimpleFunc.finMeasSupp_iff_support, latticeMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Measure.count_apply_lt_top.mpr ha)

theorem finSupp_mem (hh : 0 < h) (p : Exponent) (a : Seq) (ha : finSupp a) : InSeq h p a :=
  ((simpleFin_iff h hh a).mpr ha).memLp p

end

end HFLean
