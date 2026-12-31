module

public import SigmaModel.Statements.Bg.Complex.RealRoots
import Mathlib.Algebra.Order.BigOperators.Ring.Multiset

/-!
# Imaginary part of a polynomial's logarithmic derivative

Proves `LogDerivativeRoots.Stmt` for L6426 and L6521 and `RealRoots.Stmt` for L6426.


-/

public section

open Polynomial

namespace SigmaModel.Bg

private theorem imSumMap (s : Multiset ℂ) (g : ℂ → ℂ) :
    ((s.map g).sum).im = (s.map fun w => (g w).im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem imRootReciprocal (z w : ℂ) :
    (1 / (z - w)).im = -(z.im - w.im) / Complex.normSq (z - w) := by
  rw [one_div, Complex.inv_im, Complex.sub_im]


private theorem multisetSumNonpos {s : Multiset ℝ} (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact add_nonpos (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private theorem offAxisTermNeg {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im = 0) :
    (1 / (z - w)).im * z.im < 0 := by
  have hsub : z - w ≠ 0 := fun h => hz (sub_eq_zero.mp h ▸ hw)
  rw [imRootReciprocal, hw, sub_zero]
  have hterm : -z.im / Complex.normSq (z - w) * z.im =
      -(z.im ^ 2 / Complex.normSq (z - w)) := by ring
  rw [hterm, neg_lt_zero]
  exact div_pos (sq_pos_of_ne_zero hz) (Complex.normSq_pos.mpr hsub)


theorem LogDerivativeRoots.proof : LogDerivativeRoots.Stmt := by
  intro p _hp
  have hsum (z : ℂ) (hpz : p.eval z ≠ 0) :
      p.derivative.eval z / p.eval z = (p.roots.map fun w => 1 / (z - w)).sum :=
    (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz
  constructor
  · intro hr z hz hpz
    rw [hsum z hpz, Complex.neg_im, imSumMap, neg_nonneg]
    refine multisetSumNonpos fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    have hw' := hr w (isRoot_of_mem_roots hw)
    rw [imRootReciprocal]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
  · intro hr hd z hz
    have hpz : p.eval z ≠ 0 := fun h => hz (hr z h)
    rw [hsum z hpz, imSumMap, ← Multiset.sum_map_mul_right]
    have hneg (w : ℂ) (hw : w ∈ p.roots) :
        (1 / (z - w)).im * z.im < 0 :=
      offAxisTermNeg hz (hr w (isRoot_of_mem_roots hw))
    have hne : p.roots ≠ 0 := by
      intro h
      have hd' := (IsAlgClosed.splits p).natDegree_eq_card_roots
      rw [h, Multiset.card_zero] at hd'
      omega
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hw
    rw [hs, Multiset.map_cons, Multiset.sum_cons]
    refine add_neg_of_neg_of_nonpos (hneg w hw) (multisetSumNonpos fun x hx => ?_)
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx
    exact (hneg u (hs.symm ▸ Multiset.mem_cons_of_mem hu)).le


/-- The first-order operators used in the factorization at L6426 preserve real roots. -/
theorem RealRoots.proof : RealRoots.Stmt := by
  intro p hp hroots c
  by_cases hd : p.natDegree = 0
  · have hp' : p.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hd, derivative_C]
    simpa [hp'] using And.intro hp hroots
  have hq := natDegree_add_eq_left_of_natDegree_lt
    ((natDegree_C_mul_le c p.derivative).trans_lt (natDegree_derivative_lt hd))
  refine ⟨fun hzero => hd (by simpa [hzero] using hq.symm), ?_⟩
  intro z hroot
  by_contra hz
  let P := p.map Complex.ofRealHom
  have hm (q : ℝ[X]) : (q.map Complex.ofRealHom).eval z = aeval z q := by
    rw [eval_map, aeval_def]
    rfl
  have hpz : P.eval z ≠ 0 := fun h => hz (hroots z ((hm p) ▸ h))
  have hP : P ≠ 0 := fun h => hpz (by simp [h])
  have hPr (w : ℂ) (hw : P.eval w = 0) : w.im = 0 :=
    hroots w (by
      change eval₂ Complex.ofRealHom w p = 0
      simpa [P, eval_map] using hw)
  have hPd : 0 < P.natDegree := by
    change 0 < (p.map Complex.ofRealHom).natDegree
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact Nat.pos_of_ne_zero hd
  have hsign := (LogDerivativeRoots.proof P hP).2 hPr hPd z hz
  have he : P.eval z + (c : ℂ) * P.derivative.eval z = 0 := by
    simpa [P, derivative_map, ← hm, eval_map] using hroot
  have he' : 1 + (c : ℂ) * (P.derivative.eval z / P.eval z) = 0 := by
    rw [← mul_div_assoc, ← div_self hpz, ← add_div, he, zero_div]
  have him := congrArg Complex.im he'
  simp [Complex.mul_im] at him
  have him' : (P.derivative.eval z / P.eval z).im ≠ 0 := by
    intro h
    simp [h] at hsign
  have hc : c = 0 := him.resolve_right him'
  simp [hc, hpz] at he

end SigmaModel.Bg
