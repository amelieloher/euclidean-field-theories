module

public import SigmaModel.Defs.Obs.Torus
import SigmaModel.Proofs.Bg.Complex.Families.L1Families
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Independent lifts of the edges at L2435–L2438

The product of folded covariance, prediction and point-mass edges is one
absolutely convergent sum over the common edge coordinates.
-/

public section

namespace SigmaModel.DriftMapFold

open Classical in
theorem edge_product_fold {J E : Type*} {X : Type} [Fintype J] [Fintype E] [AddCommGroup X]
    (P : Periods X) (C : J → Lattice → ℝ) (R : E → Lattice → ℝ)
    (hC : ∀ j, Summable fun x => |C j x|) (hR : ∀ i, Summable fun x => |R i x|)
    (a : J → X) (b : E → X) :
    let f (z : (J → Lattice) × (E → Lattice)) :=
      (∏ j, C j (z.1 j)) * ∏ i, R i (z.2 i)
    Summable (fun z => |f z|) ∧
      (∏ j, ∑' z : {z : Lattice // P.proj z = a j}, C j z) *
        (∏ i, ∑' z : {z : Lattice // P.proj z = b i}, R i z) =
      ∑' z, if (∀ j, P.proj (z.1 j) = a j) ∧ (∀ i, P.proj (z.2 i) = b i)
        then f z else 0 := by
  classical
  intro f
  let e := Equiv.sumArrowEquivProdArrow J E Lattice
  let F : J ⊕ E → Lattice → ℝ := Sum.elim C R
  let target : J ⊕ E → X := Sum.elim a b
  have hF (j : J ⊕ E) : Summable (fun z => ‖F j z‖) := by
    cases j with
    | inl j => simpa [F, Real.norm_eq_abs] using hC j
    | inr i => simpa [F, Real.norm_eq_abs] using hR i
  have hf : ∀ z : J ⊕ E → Lattice, (∏ j, F j (z j)) = f (e z) := by
    intro z
    simp [Fintype.prod_sum_type, F, f, e]
  constructor
  · apply e.summable_iff.mp
    refine (Bg.FamilyProductSum.proof F hF).1.congr fun z => ?_
    rw [Function.comp_apply, ← hf, Real.norm_eq_abs]
  let G (j : J ⊕ E) (z : Lattice) := if P.proj z = target j then F j z else 0
  have hG (j : J ⊕ E) : Summable fun z => ‖G j z‖ :=
    (hF j).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
      dsimp only [G]
      split <;> simp
  have hs (j : J ⊕ E) : ∑' z, G j z = ∑' z : {z : Lattice // P.proj z = target j}, F j z := by
    let s : Set Lattice := {z | P.proj z = target j}
    change (∑' z, s.indicator (F j) z) = ∑' z : s, F j z
    exact (tsum_subtype s (F j)).symm
  calc
    _ = ∏ j, ∑' z, G j z := by simp only [hs, Fintype.prod_sum_type, F, target, Sum.elim_inl,
      Sum.elim_inr]
    _ = ∑' z : J ⊕ E → Lattice, ∏ j, G j (z j) :=
      (Bg.FamilyProductSum.proof G hG).2.tsum_eq.symm
    _ = _ := by
      rw [← e.tsum_eq]
      refine tsum_congr fun z => ?_
      have hc : (∀ k, P.proj (z k) = target k) ↔
          (∀ j, P.proj ((e z).1 j) = a j) ∧ (∀ i, P.proj ((e z).2 i) = b i) := by
        simp only [Sum.forall, target, Sum.elim_inl, Sum.elim_inr, e,
          Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd]
      simp only [G, Fintype.prod_ite_zero, hf]
      by_cases h : ∀ k, P.proj (z k) = target k
      · rw [ite_eq_left h, ite_eq_left (hc.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hc.mpr h)]

open Classical in
/-- A coarse coordinate already at its block site gives the periodization
of the lattice point mass. -/
theorem point_mass_fold {X : Type} [AddCommGroup X] (P : Periods X) (b : X) :
    (∑' z : {z : Lattice // P.proj z = b}, if z.val = 0 then (1 : ℝ) else 0) =
      if b = 0 then 1 else 0 := by
  classical
  by_cases h : b = 0
  · subst b
    let o : {z : Lattice // P.proj z = 0} := ⟨0, map_zero _⟩
    rw [tsum_eq_single o]
    · simp [o]
    · intro z hz
      exact ite_eq_right fun h => hz (Subtype.ext h)
  · rw [ite_eq_right h]
    calc
      _ = ∑' _ : {z : Lattice // P.proj z = b}, (0 : ℝ) :=
        tsum_congr fun z => ite_eq_right fun hz => h (by simpa [hz] using z.property.symm)
      _ = 0 := tsum_zero

end SigmaModel.DriftMapFold
