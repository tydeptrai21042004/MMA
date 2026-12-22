/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Basic definitions

The uniform lattice `h ℤ` is indexed by `ℤ`: a function `f : Seq` satisfies `f n = f(nh)`. Norms
take values in `ℝ≥0∞`, so an infinite norm is never confused with a finite one.

* `latticeMeasure`, `seqNorm`, `InSeq`: the measure `h · count` and the spaces `ℓp(T_h)`;
* `frequencyMeasure`, `freqNorm`, `InFreq`: the measure `dy / 2π` on `[-π/h, π/h]` and its `Lp`
  spaces;
* `conv`: the ordinary discrete convolution;
* `star`: the `h`-Hartley-Fourier convolution (Definition 2.2 of the paper);
* `J`, `Jinv`: the operator `J = P_e + i P_o` and its inverse.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

abbrev Seq := ℤ → ℂ

abbrev Spectrum := ℝ → ℂ

abbrev Exponent := ℝ≥0∞

def latticeMeasure : Measure ℤ := ENNReal.ofReal h • Measure.count

def band : Set ℝ := Icc (-Real.pi / h) (Real.pi / h)

def frequencyMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (band h)

def seqNorm (p : Exponent) (f : Seq) : ℝ≥0∞ := eLpNorm f p (latticeMeasure h)

def freqNorm (p : Exponent) (V : Spectrum) : ℝ≥0∞ := eLpNorm V p (frequencyMeasure h)

def InSeq (p : Exponent) (f : Seq) : Prop := MemLp f p (latticeMeasure h)

def InFreq (p : Exponent) (V : Spectrum) : Prop := MemLp V p (frequencyMeasure h)

/-- Reciprocal exponent: explicitly covers ∞ via `toReal ⊤ = 0`. Only use for p ≥ 1. -/
def recip (p : Exponent) : ℝ := p.toReal⁻¹

def conjugate (p q : Exponent) : Prop := 1 ≤ p ∧ 1 ≤ q ∧ recip p + recip q = 1

def youngExponents (p q r : Exponent) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ recip p + recip q = 1 + recip r

def twoPower (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.rpow 2 x)

def A (p : Exponent) : ℝ≥0∞ := twoPower |recip p - 1 / 2|

def delta (j : ℤ) : Seq := fun n => if n = j then 1 else 0

def identitySeq : Seq := fun n => (h : ℂ)⁻¹ * delta 0 n

def reflect (f : Seq) : Seq := fun n => f (-n)

def evenPart (f : Seq) : Seq := fun n => (f n + f (-n)) / 2

def oddPart (f : Seq) : Seq := fun n => (f n - f (-n)) / 2

def J (f : Seq) : Seq := evenPart f + Complex.I • oddPart f

def Jinv (f : Seq) : Seq := evenPart f - Complex.I • oddPart f

def conv (f g : Seq) : Seq := fun n => (h : ℂ) * ∑' m : ℤ, f m * g (n-m)

def hfSummand (g : Seq) (n m : ℤ) : ℂ :=
  g (n-m) + g (n+m) + Complex.I * g (-n-m) - Complex.I * g (-n+m)

/-- Definition 2.2, not a conjugation-based substitute. -/
def star (f g : Seq) : Seq := fun n =>
  (h : ℂ) / 2 * ∑' m : ℤ, f m * hfSummand g n m

def AbsolutelyDefined (f g : Seq) : Prop :=
  ∀ n : ℤ, Summable (fun m : ℤ => ‖f m * hfSummand g n m‖)

def weighted (f : Seq) : Prop :=
  Summable (fun n : ℤ => Real.exp (|(n : ℝ)| * h) * ‖f n‖)

def weightedOneSided (f : ℕ → ℂ) : Prop :=
  Summable (fun n : ℕ => Real.exp ((n : ℝ) * h) * ‖f n‖)

def evenSeq (f : Seq) : Prop := ∀ n, f (-n) = f n

def trunc (M : ℕ) (f : Seq) : Seq := fun n => if n.natAbs ≤ M then f n else 0

def pairing (f g : Seq) : ℂ := (h : ℂ) * ∑' n : ℤ, f n * g n

end

end HFLean
