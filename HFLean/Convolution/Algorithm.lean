/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean.Convolution.L1

/-!
# A finite transform-domain algorithm

Algorithm 1 of the paper computes the convolution of finitely supported sequences exactly on a
grid of `N = 4M + 1` points. The sums are exact complex sums; the cost of an FFT is an explicit
hypothesis in `fft_cost_composition`.
-/

namespace HFLean

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section

variable (h : ℝ)

def gridSize (M : ℕ) : ℕ := 4*M+1

def indices (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)

def gridAngle (N : ℕ) (j : ℕ) (n : ℤ) : ℝ :=
  2 * Real.pi * (j : ℝ) * (n : ℝ) / (N : ℝ)

def dft (h : ℝ) (M : ℕ) (f : Seq) (j : ℕ) : ℂ :=
  (h : ℂ) * ∑ n ∈ indices M, f n * character (gridAngle (gridSize M) j n)

def dhFromDFT (h : ℝ) (M : ℕ) (g : Seq) (j : ℕ) : ℂ :=
  (1+Complex.I)/2 * dft h M g j +
  (1-Complex.I)/2 * dft h M g ((gridSize M - j) % gridSize M)

def dht (h : ℝ) (M : ℕ) (g : Seq) (j : ℕ) : ℂ :=
  (h : ℂ) * ∑ n ∈ indices M, g n * cas (gridAngle (gridSize M) j n)

def algorithm1 (h : ℝ) (M : ℕ) (f g : Seq) : Seq := fun n =>
  (1 / ((h : ℂ) * (gridSize M : ℂ))) *
    ∑ j ∈ Finset.range (gridSize M),
      dft h M f j * dhFromDFT h M g j * cas (gridAngle (gridSize M) j n)

def supportedIn (M : ℕ) (f : Seq) : Prop := ∀ n, M < n.natAbs → f n = 0

theorem dht_conversion (h : ℝ) (M : ℕ) (g : Seq) (j : ℕ)
    (hj : j < gridSize M) :
    dhFromDFT h M g j = dht h M g j := by
  let N := gridSize M
  have hN : 0 < N := by dsimp [N, gridSize]; omega
  have hchar : ∀ n : ℤ,
      character (gridAngle N ((N-j)%N) n) = character (-gridAngle N j n) := by
    intro n
    by_cases hj0 : j = 0
    · subst j
      simp [gridAngle]
    · have hlt : N-j < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hind : (N-j : ℕ) = N-j := rfl
      have he : gridAngle N (N-j) n = -gridAngle N j n + 2*Real.pi*(n : ℝ) := by
        unfold gridAngle
        rw [Nat.cast_sub (by omega : j ≤ N)]
        have hNc : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
        ring
      rw [he, character_add]
      have hperiod : character (2*Real.pi*(n : ℝ)) = 1 := by
        unfold character
        rw [show -Complex.I * ((2*Real.pi*(n : ℝ) : ℝ) : ℂ) =
          ((-n : ℤ) : ℂ) * (2*(Real.pi : ℂ)*Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hperiod, mul_one]
  unfold dhFromDFT dft dht
  dsimp [N] at hchar
  simp only [hchar]
  have he (a b x y : ℂ) : a * ((h : ℂ) * x) + b * ((h : ℂ) * y) =
      (h : ℂ) * (a*x+b*y) := by ring
  rw [he]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [character_euler, character_euler, Real.cos_neg, Real.sin_neg]
  simp [cas]
  ring_nf
  simp [Complex.I_sq]
  ring_nf; simp

theorem support_of_star (h : ℝ) (M : ℕ) (f g : Seq)
    (hf : supportedIn M f) (hg : supportedIn M g) :
    supportedIn (2*M) (star h f g) := by
  intro n hn
  unfold star
  have hz : ∀ m : ℤ, f m * hfSummand g n m = 0 := by
    intro m
    by_cases hm : M < m.natAbs
    · simp [hf m hm]
    · have hm' : m.natAbs ≤ M := by omega
      have h1 : M < (n-m).natAbs := by omega
      have h2 : M < (n+m).natAbs := by omega
      have h3 : M < (-n-m).natAbs := by omega
      have h4 : M < (-n+m).natAbs := by omega
      simp [hfSummand, hg _ h1, hg _ h2, hg _ h3, hg _ h4]
  simp [hz]

/-- Finite geometric sum on the grid. The strict bound rules out nonzero
multiples of the grid size. -/
theorem grid_character_sum (N : ℕ) (hN : 0 < N) (k : ℤ)
    (hk : k.natAbs < N) :
    (∑ j ∈ Finset.range N, character (gridAngle N j k)) =
      if k = 0 then (N : ℂ) else 0 := by
  by_cases hk0 : k = 0
  · subst k
    simp [gridAngle, character]
  rw [if_neg hk0]
  let z := character (gridAngle N 1 k)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpow (j : ℕ) : character (gridAngle N j k) = z ^ j := by
    induction j with
    | zero => simp [gridAngle, character]
    | succ j ih =>
      rw [show gridAngle N (j+1) k = gridAngle N j k + gridAngle N 1 k by
        unfold gridAngle; push_cast; ring, character_add, ih, pow_succ]
  have hzN : z ^ N = 1 := by
    rw [← hpow]
    unfold gridAngle character
    rw [show 2 * Real.pi * (N : ℝ) * (k : ℝ) / (N : ℝ) =
      2 * Real.pi * (k : ℝ) by field_simp; ring]
    rw [show -Complex.I * ((2*Real.pi*(k : ℝ) : ℝ) : ℂ) =
      ((-k : ℤ) : ℂ) * (2*(Real.pi : ℂ)*Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hz : z ≠ 1 := by
    intro hz
    obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp hz
    have hi := congrArg Complex.im ha
    simp [gridAngle, Complex.mul_im] at hi
    have hpi := Real.pi_pos
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
    have he : (k : ℝ) = -(a : ℝ) * (N : ℝ) := by
      field_simp [hn] at hi
      nlinarith
    have he' : k = -a * (N : ℤ) := by exact_mod_cast he
    have hab : a.natAbs * N < N := by
      simpa [he', Int.natAbs_mul] using hk
    have ha0 : a.natAbs = 0 := by
      by_contra ha0
      have ha1 : 1 ≤ a.natAbs := by omega
      have := Nat.mul_le_mul_right N ha1
      omega
    have ha' : a = 0 := by omega
    exact hk0 (by simp [he', ha'])
  simp_rw [hpow]
  exact (mul_eq_zero.mp (by rw [geom_sum_mul, hzN, sub_self])).resolve_right
    (sub_ne_zero.mpr hz)

/-- The four signed frequency combinations in the Hartley kernel. -/
theorem grid_kernel_sum (N : ℕ) (hN : 0 < N) (m k n : ℤ)
    (h1 : (m+k+n).natAbs < N) (h2 : (m+k-n).natAbs < N)
    (h3 : (m-k+n).natAbs < N) (h4 : (m-k-n).natAbs < N) :
    (∑ j ∈ Finset.range N, character (gridAngle N j m) *
      cas (gridAngle N j k) * cas (gridAngle N j n)) =
      (N : ℂ) / 2 *
        ((if k = n-m then 1 else 0) + (if k = n+m then 1 else 0) +
          Complex.I * (if k = -n-m then 1 else 0) -
          Complex.I * (if k = -n+m then 1 else 0)) := by
  have hc (x : ℝ) : cas x = (1+Complex.I)/2 * character x +
      (1-Complex.I)/2 * character (-x) := by
    rw [character_euler, character_euler, Real.cos_neg, Real.sin_neg]
    simp [cas]
    ring_nf
    simp [Complex.I_sq]
  have hadd (j : ℕ) (u v : ℤ) :
      gridAngle N j (u+v) = gridAngle N j u + gridAngle N j v := by
    unfold gridAngle; push_cast; ring
  have hneg (j : ℕ) (u : ℤ) :
      gridAngle N j (-u) = -gridAngle N j u := by
    unfold gridAngle; push_cast; ring
  have he (j : ℕ) :
      character (gridAngle N j m) * cas (gridAngle N j k) * cas (gridAngle N j n) =
        (Complex.I/2) * character (gridAngle N j (m+k+n)) +
        (1/2) * character (gridAngle N j (m+k-n)) +
        (1/2) * character (gridAngle N j (m-k+n)) -
        (Complex.I/2) * character (gridAngle N j (m-k-n)) := by
    simp only [hc, sub_eq_add_neg, hadd, hneg, character_add]
    ring_nf
    simp [Complex.I_sq]
    ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [grid_character_sum N hN _ h1, grid_character_sum N hN _ h2,
    grid_character_sum N hN _ h3, grid_character_sum N hN _ h4]
  have e1 : m+k+n = 0 ↔ k = -n-m := by omega
  have e2 : m+k-n = 0 ↔ k = n-m := by omega
  have e3 : m-k+n = 0 ↔ k = n+m := by omega
  have e4 : m-k-n = 0 ↔ k = -n+m := by omega
  simp only [e1,e2,e3,e4]
  split_ifs <;> ring

/-- N=4M+1 ensures no circular aliasing on the full output support. -/
theorem algorithm1_correct (h : ℝ) (hh : 0 < h) (M : ℕ) (f g : Seq)
    (hf : supportedIn M f) (hg : supportedIn M g) (n : ℤ) (hn : n.natAbs ≤ 2*M) :
    algorithm1 h M f g n = star h f g n := by
  classical
  let N := gridSize M
  have hN : 0 < N := by dsimp [N,gridSize]; omega
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hm (k : ℤ) : k ∈ indices M ↔ k.natAbs ≤ M := by
    simp [indices, Finset.mem_Icc]
    omega
  have hg' (k : ℤ) (hk : k ∉ indices M) : g k = 0 :=
    hg k (by rw [hm] at hk; omega)
  have hsum (a : ℤ) :
      (∑ k ∈ indices M, g k * (if k = a then (1 : ℂ) else 0)) = g a := by
    by_cases ha : a ∈ indices M
    · rw [Finset.sum_eq_single a]
      · simp
      · intro k hk hka; simp [hka]
      · exact fun h => (h ha).elim
    · rw [hg' a ha]
      apply Finset.sum_eq_zero
      intro k hk
      have hka : k ≠ a := fun e => ha (e ▸ hk)
      simp [hka]
  have hconvert : algorithm1 h M f g n =
      (h : ℂ) / (N : ℂ) *
        ∑ m ∈ indices M, ∑ k ∈ indices M, f m * g k *
          (∑ j ∈ Finset.range N, character (gridAngle N j m) *
            cas (gridAngle N j k) * cas (gridAngle N j n)) := by
    unfold algorithm1
    have e : ∀ j ∈ Finset.range N, dhFromDFT h M g j = dht h M g j :=
      fun j hj => dht_conversion h M g j (Finset.mem_range.mp hj)
    rw [Finset.sum_congr rfl (fun j hj => by rw [e j hj])]
    have expand (j : ℕ) : dft h M f j * dht h M g j *
        cas (gridAngle N j n) =
        (h : ℂ)^2 * ∑ m ∈ indices M, ∑ k ∈ indices M,
          f m * g k * (character (gridAngle N j m) *
            cas (gridAngle N j k) * cas (gridAngle N j n)) := by
      simp only [dft,dht]
      have e1 : ∀ (S T c : ℂ), (h : ℂ) * S * ((h : ℂ) * T) * c = (h : ℂ)^2 * (S * T * c) := by
        intro S T c; ring
      rw [e1, Finset.sum_mul_sum, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    refine (congrArg (fun x => (1 / ((h : ℂ) * (N : ℂ))) * x)
      (Finset.sum_congr rfl fun j _ => expand j)).trans ?_
    dsimp only
    rw [← Finset.mul_sum]
    rw [show (1 / ((h : ℂ) * (N : ℂ))) * ((h : ℂ)^2 *
        (∑ j ∈ Finset.range N, ∑ m ∈ indices M, ∑ k ∈ indices M,
          f m * g k * (character (gridAngle N j m) *
            cas (gridAngle N j k) * cas (gridAngle N j n)))) =
        (h : ℂ) / (N : ℂ) * (∑ j ∈ Finset.range N, ∑ m ∈ indices M,
          ∑ k ∈ indices M, f m * g k * (character (gridAngle N j m) *
            cas (gridAngle N j k) * cas (gridAngle N j n))) by
      field_simp; ring]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
  rw [hconvert]
  have he (m k : ℤ) (hmi : m ∈ indices M) (hki : k ∈ indices M) :=
    grid_kernel_sum N hN m k n
      (by have := (hm m).mp hmi; have := (hm k).mp hki; dsimp [N,gridSize]; omega)
      (by have := (hm m).mp hmi; have := (hm k).mp hki; dsimp [N,gridSize]; omega)
      (by have := (hm m).mp hmi; have := (hm k).mp hki; dsimp [N,gridSize]; omega)
      (by have := (hm m).mp hmi; have := (hm k).mp hki; dsimp [N,gridSize]; omega)
  unfold star
  rw [tsum_eq_sum (s := indices M) (fun m hm' => by
    rw [hf m (by rw [hm] at hm'; omega), zero_mul])]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hmi
  rw [Finset.sum_congr rfl (fun k hki => by rw [he m k hmi hki])]
  simp_rw [show ∀ k : ℤ, f m * g k * ((N : ℂ)/2 *
      ((if k = n-m then 1 else 0) + (if k = n+m then 1 else 0) +
        Complex.I * (if k = -n-m then 1 else 0) -
        Complex.I * (if k = -n+m then 1 else 0))) =
      (f m * ((N : ℂ)/2)) *
      (g k * (if k = n-m then 1 else 0) + g k * (if k = n+m then 1 else 0) +
        Complex.I * (g k * (if k = -n-m then 1 else 0)) -
        Complex.I * (g k * (if k = -n+m then 1 else 0))) by intro k; ring]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum,hsum,hsum,hsum]
  unfold hfSummand
  field_simp
  ring

/-- Explicit operation counts. The FFT count is a hypothesis for the chosen
FFT implementation, not a claim that direct finite sums run in quasi-linear time. -/
def directTerms (M : ℕ) : ℕ := gridSize M * (2*M+1)

theorem direct_quadratic (M : ℕ) : directTerms M ≤ gridSize M ^ 2 := by
  unfold directTerms gridSize
  nlinarith

theorem fft_cost_composition (N transformCost C : ℕ)
    (hfft : transformCost ≤ C * N * (Nat.log2 N + 1)) :
    3 * transformCost + 8*N ≤ (3*C+8) * N * (Nat.log2 N + 1) := by
  have hlog : 1 ≤ Nat.log2 N + 1 := by omega
  have hmul : N ≤ N * (Nat.log2 N + 1) := by
    calc
      N = N * 1 := by simp
      _ ≤ N * (Nat.log2 N + 1) := Nat.mul_le_mul_left N hlog
  nlinarith

end

end HFLean
