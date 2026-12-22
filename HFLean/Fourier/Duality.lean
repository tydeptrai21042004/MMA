/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Fourier.HausdorffYoung
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-!
# Duality of the sequence spaces

For finite `p` the dual of `ℓp` is `ℓq`, isometrically. The space `ℓ¹` is a predual of `ℓ∞`, but
not its dual.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

/-- Linear-functional representation on the raw sequence carrier. Only its
restriction to InSeq is significant; this avoids assuming every sequence
belongs to ℓp or that the infinite exponent has ℓ¹ as its dual. -/
def BoundedFunctional (p : Exponent) (L : Seq → ℂ) : Prop :=
  (∀ f g, InSeq h p f → InSeq h p g → ∀ a b : ℂ,
    L (a • f + b • g) = a * L f + b * L g) ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f, InSeq h p f →
      ENNReal.ofReal ‖L f‖ ≤ C * seqNorm h p f

theorem pairing_sub (hh : 0 < h) (p q : Exponent) (he : conjugate p q)
    (g : Seq) (hg : InSeq h q g) (a b : Seq) (ha : InSeq h p a) (hb : InSeq h p b) :
    pairing h (a-b) g = pairing h a g - pairing h b g := by
  have h1 := (pairing_bound h hh p q he a g ha hg).1.of_norm
  have h2 := (pairing_bound h hh p q he b g hb hg).1.of_norm
  simp only [pairing, Pi.sub_apply, sub_mul]
  rw [h1.tsum_sub h2, mul_sub]

theorem finite_p_dual (hh : 0 < h) (p q : Exponent) (hp : p < ⊤)
    (he : conjugate p q) (L : Seq → ℂ) (hL : BoundedFunctional h p L) :
    ∃! g, InSeq h q g ∧ ∀ f, InSeq h p f → L f = pairing h f g := by
  let g : Seq := fun n => (h : ℂ)⁻¹ * L (delta n)
  have hdelta (j : ℤ) (u : Seq) : pairing h (delta j) u = (h : ℂ) * u j := by
    unfold pairing
    rw [tsum_eq_single j]
    · simp [delta]
    · intro n hn; simp [delta,hn]
  have hrep : InSeq h q g ∧ ∀ f, InSeq h p f → L f = pairing h f g := by
    obtain ⟨hlin,C,hC,hb⟩ := hL
    have hp1 := he.1
    have hz : InSeq h p (0 : Seq) := MemLp.zero'
    have hL0 : L 0 = 0 := by simpa using hlin 0 0 hz hz 0 0
    have hfin (a : Seq) (ha : finSupp a) : L a = pairing h a g := by
      have hsum (s : Finset ℤ) : L (∑ n ∈ s, a n • delta n) = ∑ n ∈ s, a n * L (delta n) := by
        induction s using Finset.induction_on with
        | empty => simpa using hL0
        | insert n s hn ih =>
          have h1 : InSeq h p (∑ n ∈ s, a n • delta n) :=
            memLp_finset_sum' _ fun n _ => (delta_mem h hh p hp1 n).const_smul _
          have := hlin (delta n) _ (delta_mem h hh p hp1 n) h1 (a n) 1
          rw [Finset.sum_insert hn, Finset.sum_insert hn, ← ih]
          simpa using this
      have ea : a = ∑ n ∈ ha.toFinset, a n • delta n := by
        funext m
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, delta, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        split_ifs with hm
        · rfl
        · simpa using hm
      have h2 : L a = ∑ n ∈ ha.toFinset, a n * L (delta n) := by
        conv_lhs => rw [ea]
        exact hsum _
      rw [h2, pairing, tsum_eq_sum (s := ha.toFinset) (fun n hn => by
        have : a n = 0 := by simpa using hn
        rw [this, zero_mul]), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      simp only [g]; field_simp
    have hg : InSeq h q g := by
      refine ⟨seq_measurable h _, (norming h hh p q he hp.ne g C fun a ha => ?_).trans_lt hC⟩
      rw [← hfin a ha, ← ofReal_norm_eq_enorm]
      exact hb a (finSupp_mem h hh p hp1 a ha)
    refine ⟨hg, fun f hf => ?_⟩
    have ht := trunc_norm_tendsto h hh p hp1 hp.ne f hf
    have hsub (a b : Seq) (ha : InSeq h p a) (hb' : InSeq h p b) : L (a-b) = L a - L b := by
      have := hlin a b ha hb' 1 (-1)
      simpa [← sub_eq_add_neg] using this
    have hpl := (pairing_sub h hh p q he g hg)
    have key (M : ℕ) : ‖L f - pairing h f g‖ₑ ≤
        (C + seqNorm h q g) * seqNorm h p (trunc M f - f) := by
      have hm := trunc_mem h p f hf M
      have e : L f - pairing h f g = pairing h (trunc M f - f) g - L (trunc M f - f) := by
        rw [hsub _ _ hm hf, hpl _ _ hm hf, hfin _ (trunc_finSupp M f)]; ring
      rw [e, add_mul]
      refine enorm_sub_le.trans ?_
      rw [add_comm]
      refine add_le_add ?_ ?_
      · rw [← ofReal_norm_eq_enorm]; exact hb _ (hm.sub hf)
      · rw [← ofReal_norm_eq_enorm, mul_comm]; exact
            (pairing_bound h hh p q he _ g (hm.sub hf) hg).2
    have hl := ENNReal.Tendsto.const_mul (a := C + seqNorm h q g) ht
      (Or.inr (ENNReal.add_ne_top.mpr ⟨hC.ne,hg.2.ne⟩))
    rw [mul_zero] at hl
    have := le_antisymm (ge_of_tendsto' hl key) bot_le
    exact sub_eq_zero.mp (enorm_eq_zero.mp this)
  refine ⟨g,hrep,?_⟩
  intro u hu
  funext n
  have hd := delta_mem h hh p he.1 n
  have hE := (hu.2 (delta n) hd).symm.trans (hrep.2 (delta n) hd)
  rw [hdelta,hdelta] at hE
  exact mul_left_cancel₀ (by exact_mod_cast hh.ne' : (h : ℂ) ≠ 0) hE

theorem infinity_predual (hh : 0 < h) (f : Seq) (hf : InSeq h ⊤ f) :
    BoundedFunctional h 1 (fun g => pairing h g f) := by
  have hc : conjugate 1 ⊤ := by simp [conjugate,recip]
  constructor
  · intro g k hg hk a b
    have hs := (pairing_bound h hh 1 ⊤ hc g f hg hf).1.of_norm
    have ht := (pairing_bound h hh 1 ⊤ hc k f hk hf).1.of_norm
    simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have he : (fun n : ℤ => (a*g n+b*k n)*f n) =
      fun n => a*(g n*f n)+b*(k n*f n) := by
      funext n; ring
    rw [he, (hs.mul_left a).tsum_add (ht.mul_left b), tsum_mul_left, tsum_mul_left]
    ring
  · refine ⟨seqNorm h ⊤ f, hf.2, ?_⟩
    intro g hg
    simpa [mul_comm] using (pairing_bound h hh 1 ⊤ hc g f hg hf).2

/-- Bounded lattice functions as a mathlib Banach space. -/
abbrev Linf := ↥(Lp ℂ ⊤ (latticeMeasure h))

theorem infinity_dual_not_l1 (hh : 0 < h) :
    ∃ L, BoundedFunctional h ⊤ L ∧
      ¬ ∃ g, InSeq h 1 g ∧ ∀ f, InSeq h ⊤ f → L f = pairing h f g := by
  classical
  have eq_of_ae {f g : Seq} (he : f =ᵐ[latticeMeasure h] g) : f = g := by
    funext n
    exact (Measure.ae_count_iff.mp ((Measure.ae_smul_measure_iff
      (by simp [hh] : ENNReal.ofReal h ≠ 0)).mp he)) n
  let S : Submodule ℂ (Linf h) :=
    { carrier := {f | ∃ c : ℂ, Tendsto (fun n : ℤ => f n) atTop (𝓝 c)}
      zero_mem' := by
        refine ⟨0,?_⟩
        have e := eq_of_ae (Lp.coeFn_zero (E := ℂ) (p := ⊤) (μ := latticeMeasure h))
        simpa only [e] using (tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℂ)) atTop (𝓝 0))
      add_mem' := by
        rintro f g ⟨a,ha⟩ ⟨b,hb⟩
        refine ⟨a+b,?_⟩
        have e := eq_of_ae (Lp.coeFn_add f g)
        simpa only [e] using ha.add hb
      smul_mem' := by
        rintro a f ⟨b,hb⟩
        refine ⟨a*b,?_⟩
        have e := eq_of_ae (Lp.coeFn_smul a f)
        simpa only [e, Pi.smul_apply, smul_eq_mul] using tendsto_const_nhds.mul hb }
  let lim : S → ℂ := fun f => Classical.choose f.property
  have hlim (f : S) : Tendsto (fun n : ℤ => (f : (Linf h)) n) atTop (𝓝 (lim f)) :=
    Classical.choose_spec f.property
  let A : S →ₗ[ℂ] ℂ :=
    { toFun := lim
      map_add' := by
        intro f g
        have e := eq_of_ae (Lp.coeFn_add (f : (Linf h)) (g : (Linf h)))
        apply tendsto_nhds_unique (hlim (f+g))
        change Tendsto (fun n : ℤ => ((f : (Linf h))+(g : (Linf h))) n) atTop _
        rw [e]
        exact (hlim f).add (hlim g)
      map_smul' := by
        intro a f
        have e := eq_of_ae (Lp.coeFn_smul a (f : (Linf h)))
        apply tendsto_nhds_unique (hlim (a • f))
        change Tendsto (fun n : ℤ => (a • (f : (Linf h))) n) atTop _
        rw [e]
        simpa only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply] using
          tendsto_const_nhds.mul (hlim f) }
  have hpoint (f : (Linf h)) (n : ℤ) : ‖f n‖ ≤ ‖f‖ := by
    have hb := le_iSup (fun n : ℤ => ENNReal.ofReal ‖f n‖) n
    rw [← seq_norm_infty h hh, seqNorm, ← Lp.enorm_def] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
      (by simpa only [ofReal_norm_eq_enorm] using hb)
  have hA (f : S) : ‖A f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp (hlim f))
      (fun n => hpoint (f : (Linf h)) n)
  let L0 : S →L[ℂ] ℂ := A.mkContinuous 1 hA
  obtain ⟨B,hB,_⟩ := exists_extension_norm_eq S L0
  let L : Seq → ℂ := fun f => if hf : InSeq h ⊤ f then B (hf.toLp f) else 0
  have hL (f : Seq) (hf : InSeq h ⊤ f) : L f = B (hf.toLp f) := dif_pos hf
  have hlimval (f : Seq) (hf : InSeq h ⊤ f) (c : ℂ)
      (hc : Tendsto f atTop (𝓝 c)) : L f = c := by
    rw [hL f hf]
    have he := eq_of_ae (MemLp.coeFn_toLp hf)
    let z : S := ⟨hf.toLp f,⟨c,by rwa [he]⟩⟩
    rw [hB z]
    exact tendsto_nhds_unique (hlim z) (by change Tendsto (⇑(hf.toLp f)) _ _; rwa [he])
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro f g hf hg a b
    have ha := hf.const_smul a
    have hb := hg.const_smul b
    rw [hL _ (ha.add hb),hL _ hf,hL _ hg,MemLp.toLp_add ha hb,
      MemLp.toLp_const_smul, MemLp.toLp_const_smul, map_add, map_smul, map_smul]
    rfl
  · refine ⟨ENNReal.ofReal ‖B‖,ENNReal.ofReal_lt_top,?_⟩
    intro f hf
    rw [hL f hf]
    have hb := ENNReal.ofReal_le_ofReal (B.le_opNorm (hf.toLp f))
    rw [ENNReal.ofReal_mul (norm_nonneg B), ofReal_norm_eq_enorm (hf.toLp f), Lp.enorm_toLp] at hb
    exact hb
  · rintro ⟨g,hg,hrep⟩
    have hz (j : ℤ) : g j = 0 := by
      have hd := delta_mem h hh ⊤ (by simp) j
      have hdt : Tendsto (delta j) atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ne_atTop j] with n hn
        simp [delta,hn]
      have he := (hrep (delta j) hd).symm.trans (hlimval _ hd 0 hdt)
      unfold pairing at he
      rw [tsum_eq_single j (fun n hn => by simp [delta,hn]),delta,if_pos rfl,one_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hh.ne')
    have hg0 : g = 0 := funext hz
    have h1 : InSeq h ⊤ (fun _ : ℤ => (1 : ℂ)) := by
      refine ⟨seq_measurable h _,?_⟩
      change seqNorm h ⊤ _ < ⊤
      rw [seq_norm_infty h hh]
      simp
    have he := hrep (fun _ => 1) h1
    rw [hlimval _ h1 1 tendsto_const_nhds,hg0] at he
    simp [pairing] at he

/-- The dual identification is isometric: ‖g‖ is the least bound of f ↦ ⟨f,g⟩. -/
theorem dual_norm (hh : 0 < h) (p q : Exponent) (hp : p < ⊤) (he : conjugate p q)
    (g : Seq) (hg : InSeq h q g) :
    (∀ f, InSeq h p f → ENNReal.ofReal ‖pairing h f g‖ ≤ seqNorm h q g * seqNorm h p f) ∧
    ∀ C, (∀ f, InSeq h p f → ENNReal.ofReal ‖pairing h f g‖ ≤ C * seqNorm h p f) →
      seqNorm h q g ≤ C := by
  refine ⟨fun f hf => by
    rw [mul_comm]; exact (pairing_bound h hh p q he f g hf hg).2, fun C hC => ?_⟩
  apply norming h hh p q he hp.ne
  intro a ha
  rw [← ofReal_norm_eq_enorm]
  exact hC a (finSupp_mem h hh p he.1 a ha)

end

end HFLean
