module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Series.Series03

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace YMFlow.M1.Legendre

open YMFlow

/-! ## Test fields are `ℓ¹` and divergence free -/

theorem divfree {f : Field ℤ ℝ} (hf : IsTestField f) (y : Pt ℤ) :
    ∑ i : Dir, (f (y - unit i, i) - f (y, i)) = 0 := by
  have h0 := hf.2 (Finsupp.single y 1)
  unfold l2inner at h0
  simp only [gradFin_apply, grad, Link.tgt, Finsupp.single_apply] at h0
  set s1 : Finset (Link ℤ) := Finset.univ.image fun i : Dir => (y - unit i, i) with hs1
  set s2 : Finset (Link ℤ) := Finset.univ.image fun i : Dir => (y, i) with hs2
  have e1 : ∀ e : Link ℤ, f e * ((if y = e.1 + unit e.2 then (1 : ℝ) else 0) -
      (if y = e.1 then 1 else 0)) =
      f e * (if y = e.1 + unit e.2 then 1 else 0) - f e * (if y = e.1 then 1 else 0) := by
    intro e; ring
  simp_rw [e1] at h0
  have hs1' : ∀ e ∉ s1, f e * (if y = e.1 + unit e.2 then (1 : ℝ) else 0) = 0 := by
    intro e he
    have : ¬ y = e.1 + unit e.2 := by
      intro hy
      apply he
      rw [hs1, Finset.mem_image]
      exact ⟨e.2, Finset.mem_univ _, by ext <;> simp [hy]⟩
    simp [this]
  have hs2' : ∀ e ∉ s2, f e * (if y = e.1 then (1 : ℝ) else 0) = 0 := by
    intro e he
    have : ¬ y = e.1 := by
      intro hy
      apply he
      rw [hs2, Finset.mem_image]
      exact ⟨e.2, Finset.mem_univ _, by ext <;> simp [hy]⟩
    simp [this]
  rw [Summable.tsum_sub (summable_of_ne_finset_zero hs1') (summable_of_ne_finset_zero hs2'),
    tsum_eq_sum hs1', tsum_eq_sum hs2', hs1, hs2,
    Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2),
    Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)] at h0
  rw [← h0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem summable_fourier_term {f : Field ℤ ℝ} (hf : IsTestField f) (k : Dir → ℝ) (i : Dir)
    (u : Pt ℤ) :
    Summable fun x : Pt ℤ => (f (x, i) : ℂ) * star (ewave k (x + u)) := by
  refine Summable.of_norm_bounded (Lib.Series.testField_summable hf i) fun x => ?_
  simp [norm_ewave]

theorem star_hvec_fourier {f : Field ℤ ℝ} (hf : IsTestField f) (k : Dir → ℝ) :
    star (hvec k) ⬝ᵥ fourierField f k = 0 := by
  have hterm : ∀ i : Dir, star (hvec k i) * fourierField f k i =
      ∑' y : Pt ℤ, ((f (y - unit i, i) - f (y, i) : ℝ) : ℂ) * star (ewave k y) := by
    intro i
    have h0 : Summable fun x : Pt ℤ => (f (x, i) : ℂ) * star (ewave k (x + 0)) :=
      summable_fourier_term hf k i 0
    have h1 := summable_fourier_term hf k i (unit i)
    unfold fourierField
    rw [← tsum_mul_left]
    have e1 : ∀ x : Pt ℤ, star (hvec k i) * ((f (x, i) : ℂ) * star (ewave k x)) =
        (f (x, i) : ℂ) * star (ewave k (x + unit i)) - (f (x, i) : ℂ) * star (ewave k x) := by
      intro x
      have : star (hvec k i) = star (ewave k (unit i)) - 1 := by
        rw [Lib.Torus.ewave_unit_Legendre]; simp
      rw [this, ewave_add]
      simp only [star_mul']
      ring
    simp_rw [e1]
    rw [Summable.tsum_sub h1 (by simpa using h0)]
    have e2 := (Equiv.addRight (unit i : Pt ℤ)).tsum_eq
      (fun y : Pt ℤ => (f (y - unit i, i) : ℂ) * star (ewave k y))
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at e2
    rw [e2, ← Summable.tsum_sub]
    · exact tsum_congr fun y => by push_cast; ring
    · have := (summable_fourier_term hf k i (unit i))
      exact (Equiv.addRight (unit i : Pt ℤ)).summable_iff.1 (by
        simpa [Function.comp_def] using this)
    · simpa using h0
  have hsum : ∀ i : Dir, Summable fun y : Pt ℤ =>
      ((f (y - unit i, i) - f (y, i) : ℝ) : ℂ) * star (ewave k y) := by
    intro i
    have h1 : Summable fun y : Pt ℤ => |f (y - unit i, i)| :=
      (Equiv.subRight (unit i : Pt ℤ)).summable_iff.2 (Lib.Series.testField_summable hf i)
    refine Summable.of_norm_bounded (h1.add (Lib.Series.testField_summable hf i)) fun y => ?_
    rw [norm_mul, norm_star, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sub _ _
  simp only [dotProduct, Pi.star_apply]
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (fun i _ => hsum i)]
  refine (tsum_congr fun y => ?_).trans tsum_zero
  rw [← Finset.sum_mul]
  have := divfree hf y
  have h2 : ∑ i : Dir, ((f (y - unit i, i) - f (y, i) : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, this]; simp
  rw [h2, zero_mul]

end YMFlow.M1.Legendre
