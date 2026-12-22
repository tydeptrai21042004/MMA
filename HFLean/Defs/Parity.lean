/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Defs.Basic

/-!
# Reflection, parity and the operator `J`

Algebraic identities that use no analysis.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

@[simp] theorem reflect_reflect (f : Seq) : reflect (reflect f) = f := by
  funext n
  simp [reflect]

theorem evenPart_even (f : Seq) : evenSeq (evenPart f) := by
  intro n
  simp [evenPart, add_comm]

theorem oddPart_odd (f : Seq) (n : ℤ) : oddPart f (-n) = -oddPart f n := by
  simp only [oddPart, neg_neg]
  ring

theorem parity_decomposition (f : Seq) : evenPart f + oddPart f = f := by
  funext n
  change (f n + f (-n)) / 2 + (f n - f (-n)) / 2 = f n
  ring

theorem Jinv_J (f : Seq) : Jinv (J f) = f := by
  funext n
  simp only [J, Jinv, evenPart, oddPart, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, neg_neg]
  linear_combination (-(f n - f (-n)) / 2) * Complex.I_mul_I

theorem J_Jinv (f : Seq) : J (Jinv f) = f := by
  funext n
  simp only [J, Jinv, evenPart, oddPart, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, neg_neg]
  linear_combination (-(f n - f (-n)) / 2) * Complex.I_mul_I

theorem J_even {f : Seq} (hf : evenSeq f) : J f = f := by
  funext n
  simp only [J, evenPart, oddPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf n]
  ring

/-- Abstract module identity obtained by transporting an ordinary associative action.
It is independent of the analytic proof that the manuscript's convolution has this form. -/
theorem transported_action {α β : Type*} (mul : α → α → α) (act : α → β → β)
    (j k : β → β) (hjk : ∀ x, j (k x) = x)
    (hassoc : ∀ a b x, act (mul a b) x = act a (act b x))
    (a b : α) (x : β) :
    k (act (mul a b) (j x)) = k (act a (j (k (act b (j x))))) := by
  rw [hassoc, hjk]

end

end HFLean
