module

public import SigmaModel.Statements.Exp.Weights
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Product jets for SelectionIntegralBase, L1660–L1668. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set

private theorem mul_deriv_bound {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {f g : E → A} {x : E} {r : ℕ}
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x) {a b c d : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hfa : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ a * c ^ j)
    (hgb : ∀ j ≤ r, ‖iteratedFDeriv ℝ j g x‖ ≤ b * d ^ j)
    (j : ℕ) (hj : j ≤ r) :
    ‖iteratedFDeriv ℝ j (fun z => f z * g z) x‖ ≤ (a * b) * (c + d) ^ j := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (r : WithTop ℕ∞)) le_rfl (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (r : WithTop ℕ∞)) le_rfl (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have h := norm_iteratedFDerivWithin_mul_le
    (hfs.mono fun y hy => (hu hy).1) (hgt.mono fun y hy => (hu hy).2)
    huo.uniqueDiffOn hxu hj'
  rw [iteratedFDerivWithin_of_isOpen j huo hxu] at h
  refine h.trans ?_
  rw [add_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hij : i ≤ j := by simpa using hi
  rw [iteratedFDerivWithin_of_isOpen i huo hxu,
    iteratedFDerivWithin_of_isOpen (j - i) huo hxu]
  calc
    _ ≤ (j.choose i : ℝ) * (a * c ^ i) * (b * d ^ (j - i)) := by
      gcongr
      · exact hfa i (hij.trans hj)
      · exact hgb (j-i) (Nat.sub_le .. |>.trans hj)
    _ = _ := by ring

/-- A product with individual derivative scales has the sum of those scales as its derivative
scale. This retains the product of the zeroth-order bounds, including when a bound is zero. -/
theorem product_deriv_bound {E A ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing A] [NormOneClass A] [NormedAlgebra ℝ A] {f : ι → E → A}
    {a c : ι → ℝ} {x : E} {r : ℕ} (s : Finset ι)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hf : ∀ i ∈ s, ContDiffAt ℝ r (f i) x)
    (hb : ∀ i ∈ s, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ a i * c i ^ j) :
    ContDiffAt ℝ r (fun z => ∏ i ∈ s, f i z) x ∧
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun z => ∏ i ∈ s, f i z) x‖ ≤
      (∏ i ∈ s, a i) * (∑ i ∈ s, c i) ^ j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, one_mul]
    refine ⟨contDiffAt_const, fun j _ => ?_⟩
    by_cases hj : j = 0
    · subst j
      simp [norm_iteratedFDeriv_zero]
    · simp [iteratedFDeriv_const_of_ne hj, zero_pow hj]
  | insert i s hi ih =>
    have hs : ∀ a ∈ s, a ∈ insert i s := fun a ha => Finset.mem_insert_of_mem ha
    have hp := ih (fun a ha' => ha a (hs a ha')) (fun a ha' => hc a (hs a ha'))
      (fun a ha' => hf a (hs a ha')) (fun a ha' => hb a (hs a ha'))
    have hii : i ∈ insert i s := Finset.mem_insert_self _ _
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨(hf i hii).mul hp.1, fun j hj => mul_deriv_bound (hf i hii) hp.1
      (ha i hii) (Finset.prod_nonneg fun a ha' => ha a (hs a ha')) (hc i hii)
      (Finset.sum_nonneg fun a ha' => hc a (hs a ha')) (hb i hii) hp.2 j hj⟩

end SigmaModel.IntegralBase

