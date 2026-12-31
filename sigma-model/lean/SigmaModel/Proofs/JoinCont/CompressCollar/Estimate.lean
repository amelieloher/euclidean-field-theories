module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # `JoinContCompressCollar`: the one-dimensional energy estimate (P2:L4207–4219)
`A` and `G` are the radial and angular energies on the circles of logarithmic radius `ρ + y`,
and `f` is the ramp. The radial part is bounded by the change of variables `y ↦ f y`. The
angular part is split into the flat piece, the piece of slope at least one, and two corners
of small length.
-/

public section

open MeasureTheory Set

namespace SigmaModel

namespace JoinContCompressCollar

/-- The integral of a constant on a set, over an interval. -/
private theorem integral_indicator_le {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) {S : Set ℝ}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    (∫ y in a..b, S.indicator (fun _ => c) y) ≤ volume.real S * c := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator hS, setIntegral_const,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right hfin) hc

private theorem intervalIntegrable_indicator {a b c : ℝ} {S : Set ℝ} (hS : MeasurableSet S) :
    IntervalIntegrable (S.indicator fun _ : ℝ => c) volume a b :=
  ⟨(integrableOn_const (measure_Ioc_lt_top.ne)).indicator hS,
    (integrableOn_const (measure_Ioc_lt_top.ne)).indicator hS⟩

/-- The angular energy of the compressed field. -/
theorem angular_le {f G : ℝ → ℝ} {s d δ M : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hf : ContDiff ℝ 2 f) (hf' : ∀ u, 0 ≤ deriv f u)
    (hd : d ∈ Icc (0 : ℝ) (2 * s)) (h0 : ∀ u, |u| ≤ d - δ → f u = 0)
    (h1 : ∀ u, d + δ ≤ |u| → 1 ≤ deriv f u)
    (hmaps : ∀ y ∈ Icc (-(4 * s)) (4 * s), f y ∈ Icc (-(4 * s)) (4 * s))
    (hl : f (-(4 * s)) = -(4 * s)) (hr : f (4 * s) = 4 * s)
    (hG : Continuous G) (hG0 : ∀ y, 0 ≤ G y) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ Icc (-(4 * s)) (4 * s), G y ≤ M) :
    (∫ y in (-(4 * s))..(4 * s), G (f y)) ≤
      (∫ y in (-(4 * s))..(4 * s), G y) + 4 * s * G 0 + 4 * δ * M := by
  have hab : -(4 * s) ≤ 4 * s := by linarith
  have fc : Continuous f := hf.continuous
  have dc : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have subst : (∫ y in (-(4 * s))..(4 * s), G (f y) * deriv f y) =
      ∫ y in (-(4 * s))..(4 * s), G y := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := -(4 * s)) (b := 4 * s)
      (f := f) (f' := deriv f) (g := G)
      (fun x _ => (hf.differentiable (by norm_num) x).hasDerivAt) dc.continuousOn hG
    rwa [hl, hr] at h
  set S1 : Set ℝ := Icc (-(2 * s)) (2 * s) with hS1
  set S2 : Set ℝ := Ioo (d - δ) (d + δ) ∪ Ioo (-d - δ) (-d + δ) with hS2
  have m1 : MeasurableSet S1 := measurableSet_Icc
  have m2 : MeasurableSet S2 := measurableSet_Ioo.union measurableSet_Ioo
  have i0 : IntervalIntegrable (fun y => G (f y) * deriv f y) volume (-(4 * s)) (4 * s) :=
    ((hG.comp fc).mul dc).intervalIntegrable _ _
  have i1 := intervalIntegrable_indicator (a := -(4 * s)) (b := 4 * s) (c := G 0) m1
  have i2 := intervalIntegrable_indicator (a := -(4 * s)) (b := 4 * s) (c := M) m2
  have point : ∀ y ∈ Icc (-(4 * s)) (4 * s), G (f y) ≤
      G (f y) * deriv f y + S1.indicator (fun _ => G 0) y + S2.indicator (fun _ => M) y := by
    intro y hy
    have n0 : 0 ≤ G (f y) * deriv f y := mul_nonneg (hG0 _) (hf' _)
    have n1 : 0 ≤ S1.indicator (fun _ => G 0) y := indicator_nonneg (fun _ _ => hG0 _) _
    have n2 : 0 ≤ S2.indicator (fun _ => M) y := indicator_nonneg (fun _ _ => hM0) _
    by_cases c1 : |y| ≤ d - δ
    · have : y ∈ S1 := by
        have h := abs_le.1 (c1.trans (by linarith [hd.2] : d - δ ≤ 2 * s))
        exact h
      rw [h0 y c1] at n0 ⊢
      rw [indicator_of_mem this (fun _ => G 0)]
      linarith
    by_cases c2 : d + δ ≤ |y|
    · have := le_mul_of_one_le_right (hG0 (f y)) (h1 y c2)
      linarith
    have : y ∈ S2 := by
      have a := not_le.1 c1
      have b := not_le.1 c2
      rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at a b
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    rw [indicator_of_mem this (fun _ => M)]
    linarith [hM _ (hmaps y hy)]
  have h := intervalIntegral.integral_mono_on hab ((hG.comp fc).intervalIntegrable _ _)
    ((i0.add i1).add i2) point
  rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
    subst] at h
  simp only [Function.comp_apply] at h
  have v1 : volume.real S1 = 4 * s := by
    rw [hS1, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have v2 : volume.real S2 ≤ 4 * δ := by
    refine (measureReal_union_le _ _).trans ?_
    rw [Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)]
    linarith
  have f2 : volume S2 ≠ ⊤ := measure_union_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have b1 := integral_indicator_le hab (hG0 0) m1 measure_Icc_lt_top.ne
  have b2 := integral_indicator_le hab hM0 m2 f2
  rw [v1] at b1
  have b2' := b2.trans (mul_le_mul_of_nonneg_right v2 hM0)
  linarith

/-- The radial energy of the compressed field. -/
theorem radial_le {f A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContDiff ℝ 2 f)
    (hf' : ∀ u, 0 ≤ deriv f u ∧ deriv f u ≤ 3) (hl : f a = a) (hr : f b = b)
    (hA : Continuous A) (hA0 : ∀ y, 0 ≤ A y) :
    (∫ y in a..b, deriv f y ^ 2 * A (f y)) ≤ 3 * ∫ y in a..b, A y := by
  have fc : Continuous f := hf.continuous
  have dc : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have subst : (∫ y in a..b, A (f y) * deriv f y) = ∫ y in a..b, A y := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := a) (b := b)
      (f := f) (f' := deriv f) (g := A)
      (fun x _ => (hf.differentiable (by norm_num) x).hasDerivAt) dc.continuousOn hA
    rwa [hl, hr] at h
  rw [← subst, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (((dc.pow 2).mul (hA.comp fc)).intervalIntegrable
    _ _) ((((hA.comp fc).mul dc).intervalIntegrable _ _).const_mul 3) fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left (hf' y).2 (mul_nonneg (hA0 (f y)) (hf' y).1)
  calc deriv f y ^ 2 * A (f y) = A (f y) * deriv f y * deriv f y := by ring
    _ ≤ A (f y) * deriv f y * 3 := h
    _ = 3 * (A (f y) * deriv f y) := by ring

end JoinContCompressCollar

end SigmaModel
