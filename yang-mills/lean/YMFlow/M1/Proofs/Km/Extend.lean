module

public import YMFlow.M1.Proofs.Km.Legendre
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Torus.Torus08

/-!
# From the cube to every real momentum (helper of Km)

A `2π`-periodic continuous matrix function which has the bounds of 4.10 on `[-π,π]⁴ \ {0}` has them
at every real `k ≠ 0`, and vanishes at `0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Km

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem symbolK0_add_int (k : Dir → ℝ) (n : Pt ℤ) : symbolK0 (k + Lib.Misc.shv n) = symbolK0 k := by
  have h : hvec (k + Lib.Misc.shv n) = hvec k := Lib.Taylor.hvec_add_int k n
  unfold symbolK0 hsq
  rw [h]

theorem kEuc_ge_of_not_box {k : Dir → ℝ} (hk : k ∉ kbox) : Real.pi ≤ kEuc k := by
  rw [Lib.Misc.mem_kbox_iff] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  unfold kEuc
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : Real.pi ^ 2 ≤ k i ^ 2 := by
    by_cases h : -Real.pi ≤ k i
    · have := hi h
      nlinarith [Real.pi_pos]
    · push Not at h
      nlinarith [Real.pi_pos]
  exact h1.trans (Finset.single_le_sum (f := fun i => k i ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i))

/-- The matrix function vanishes at `0` (from `|Ĥ(k)| ≤ |h(k)|²/c` in the cube). -/
theorem ext_zero {Kh : (Dir → ℝ) → Matrix Dir Dir ℂ} (hcont : Continuous Kh) {c : ℝ}
    (hm : ∀ k ∈ kbox, k ≠ 0 → mnorm (Kh k) ≤ hsq k / c) : Kh 0 = 0 := by
  have hg : Continuous fun k => mnorm (Kh k) - hsq k / c := by
    unfold mnorm
    have : Continuous fun k => (fun i j => Kh k i j : Dir → Dir → ℂ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact (continuous_apply j).comp ((continuous_apply i).comp hcont)
    exact this.norm.sub (Lib.Misc.continuous_hsq.div_const c)
  let u : ℝ → (Dir → ℝ) := fun t => Pi.single (0 : Dir) t
  have hu : Continuous u := by
    refine continuous_pi fun i => ?_
    by_cases h : i = 0
    · subst h; simpa [u] using continuous_id'
    · simpa [u, Pi.single_apply, h] using continuous_const
  have hu0 : u 0 = 0 := by simp [u]
  have ht : Filter.Tendsto (fun t => (mnorm (Kh (u t)) - hsq (u t) / c)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (mnorm (Kh 0) - hsq 0 / c)) := by
    have := (hg.comp hu).tendsto 0
    rw [Function.comp_apply, hu0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hle : mnorm (Kh 0) - hsq 0 / c ≤ 0 := by
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have hb : u t ∈ kbox := by
      rw [Lib.Misc.mem_kbox_iff]
      intro i
      by_cases h : i = 0
      · subst h; simp only [u, Pi.single_eq_same]; constructor <;> linarith [ht.1, ht.2, Real.pi_pos]
      · simp [u, h]; positivity
    have hne : u t ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [u] at this
      linarith [ht.1]
    linarith [hm _ hb hne]
  rw [Lib.Misc.hsq_zero, zero_div, sub_zero] at hle
  have h0 : mnorm (Kh 0) = 0 := le_antisymm hle (norm_nonneg _)
  unfold mnorm at h0
  rw [norm_eq_zero] at h0
  ext i j
  exact congrFun (congrFun h0 i) j

/-- The bounds of the cube at every real `k ≠ 0`. -/
theorem ext_bounds {Kh : (Dir → ℝ) → Matrix Dir Dir ℂ} (hper : ∀ k n, Kh (k + Lib.Misc.shv n) = Kh k)
    (h0 : Kh 0 = 0) {a b A : ℝ} (hA : 0 ≤ A)
    (hlow : ∀ k ∈ kbox, k ≠ 0 → (a : ℂ) • symbolK0 k ≤ Kh k)
    (hup : ∀ k ∈ kbox, k ≠ 0 → Kh k ≤ (b : ℂ) • symbolK0 k)
    (hdiff : ∀ k ∈ kbox, k ≠ 0 → mnorm (Kh k - symbolK0 k) ≤ A * kEuc k ^ 4) (k : Dir → ℝ)
    (hk : k ≠ 0) :
    (a : ℂ) • symbolK0 k ≤ Kh k ∧ Kh k ≤ (b : ℂ) • symbolK0 k ∧
      mnorm (Kh k - symbolK0 k) ≤ 16 * A * kEuc k ^ 4 := by
  obtain ⟨n, hn⟩ := Lib.Misc.exists_reduce k
  have hkk : k = (k - Lib.Misc.shv n) + Lib.Misc.shv n := by simp
  set k' := k - Lib.Misc.shv n with hk'
  have e1 : Kh k = Kh k' := by rw [hkk, hper]
  have e2 : symbolK0 k = symbolK0 k' := by rw [hkk, symbolK0_add_int]
  by_cases hk0 : k' = 0
  · rw [e1, e2, hk0, h0, Lib.Torus.symbolK0_zero]
    simp only [smul_zero, le_refl, sub_self, true_and]
    have : 0 ≤ 16 * A * kEuc k ^ 4 := by have := Lib.Misc.kEuc_nonneg k; positivity
    simpa [mnorm] using this
  · rw [e1, e2]
    refine ⟨hlow k' hn hk0, hup k' hn hk0, ?_⟩
    have h1 := hdiff k' hn hk0
    by_cases hb : k ∈ kbox
    · -- then use the box bound at `k` itself
      have := hdiff k hb hk
      calc mnorm (Kh k' - symbolK0 k') ≤ A * kEuc k ^ 4 := by rw [← e1, ← e2]; exact this
        _ ≤ 16 * A * kEuc k ^ 4 := by
          have := Lib.Misc.kEuc_nonneg k; nlinarith [pow_nonneg this 4]
    · have hge := kEuc_ge_of_not_box hb
      have hle := Lib.Misc.kEuc_le hn
      have p1 : (2 * Real.pi) ^ 4 ≤ 16 * kEuc k ^ 4 := by
        have := pow_le_pow_left₀ Real.pi_pos.le hge 4
        nlinarith
      have p2 : kEuc k' ^ 4 ≤ (2 * Real.pi) ^ 4 :=
        pow_le_pow_left₀ (Lib.Misc.kEuc_nonneg _) hle 4
      calc mnorm (Kh k' - symbolK0 k') ≤ A * kEuc k' ^ 4 := h1
        _ ≤ A * (16 * kEuc k ^ 4) := mul_le_mul_of_nonneg_left (p2.trans p1) hA
        _ = 16 * A * kEuc k ^ 4 := by ring

/-- The difference is bounded everywhere. -/
theorem ext_diff_bdd {Kh : (Dir → ℝ) → Matrix Dir Dir ℂ} (hper : ∀ k n, Kh (k + Lib.Misc.shv n) = Kh k)
    (h0 : Kh 0 = 0) {A : ℝ} (hA : 0 ≤ A)
    (hdiff : ∀ k ∈ kbox, k ≠ 0 → mnorm (Kh k - symbolK0 k) ≤ A * kEuc k ^ 4) (k : Dir → ℝ) :
    mnorm (Kh k - symbolK0 k) ≤ A * (2 * Real.pi) ^ 4 := by
  obtain ⟨n, hn⟩ := Lib.Misc.exists_reduce k
  have hkk : k = (k - Lib.Misc.shv n) + Lib.Misc.shv n := by simp
  set k' := k - Lib.Misc.shv n with hk'
  have e1 : Kh k = Kh k' := by rw [hkk, hper]
  have e2 : symbolK0 k = symbolK0 k' := by rw [hkk, symbolK0_add_int]
  rw [e1, e2]
  by_cases hk0 : k' = 0
  · rw [hk0, h0, Lib.Torus.symbolK0_zero]
    have : 0 ≤ A * (2 * Real.pi) ^ 4 := by positivity
    simpa [mnorm] using this
  · calc _ ≤ A * kEuc k' ^ 4 := hdiff k' hn hk0
      _ ≤ A * (2 * Real.pi) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lib.Misc.kEuc_nonneg _) (Lib.Misc.kEuc_le hn) 4) hA

end YMFlow.M1.Km
