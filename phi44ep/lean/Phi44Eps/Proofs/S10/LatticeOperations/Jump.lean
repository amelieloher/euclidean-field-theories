module

public import Phi44Eps.Statements.S10.LatticeOperations
public import Phi44Eps.Proofs.S10.LatticeOperations.Pinned
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Mathlib.Tactic.Abel

/-!
# The jump on the lattice

Paper `paper/phi44eps.tex`, line 1803: the point `z_i` of a configuration is displaced by an independent vector.
-/

noncomputable section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LatticeOps

variable {m : ℕ}

/-- The configuration `y` with a displacement `v` of the point `i`. -/
private def jumped (i : Fin (m + 1)) (y : Fin (m + 1) → Site) (v : Site) : Fin (m + 1) → Site := fun j => y j + if j = i then v else 0

private theorem jumped_self (i : Fin (m + 1)) (y : Fin (m + 1) → Site) (v : Site) : jumped i y v i = y i + v := by simp [jumped]

private theorem jumped_ne {i j : Fin (m + 1)} (h : j ≠ i) (y : Fin (m + 1) → Site) (v : Site) : jumped i y v j = y j := by simp [jumped, h]

/-- A configuration `y` and a displacement `v` of the point `i`, against the final configuration and the old position of this point. -/
private def jumpEquiv (i : Fin (m + 1)) : PinnedFamily Site (m + 1) × Site ≃ PinnedFamily Site (m + 1) × Site where
  toFun k := (pinSite (jumped i k.1.1 k.2), k.1.1 i - jumped i k.1.1 k.2 0)
  invFun k := (pinSite (Function.update k.1.1 i k.2), k.1.1 i - k.2)
  left_inv := by
    rintro ⟨y, v⟩
    refine Prod.ext (pinSite_eq (-jumped i y.1 v 0) fun j => ?_) ?_
    · by_cases hj : j = i
      · subst hj; simp only [Function.update_self, sub_eq_add_neg]
      · simp only [Function.update_of_ne hj, pinSite_apply, jumped_ne hj, sub_eq_add_neg]
    · simp only [pinSite_apply, jumped_self]; abel
  right_inv := by
    rintro ⟨x, b⟩
    have h0 := pinned_zero x
    have h (j : Fin (m + 1)) : jumped i (pinSite (Function.update x.1 i b)).1 (x.1 i - b) j = x.1 j + -Function.update x.1 i b 0 := by
      by_cases hj : j = i
      · subst hj; simp only [jumped_self, pinSite_apply, Function.update_self]; abel
      · simp only [jumped_ne hj, pinSite_apply, Function.update_of_ne hj]; abel
    refine Prod.ext (pinSite_eq _ h) ?_
    change (pinSite (Function.update x.1 i b)).1 i - jumped i (pinSite (Function.update x.1 i b)).1 (x.1 i - b) 0 = b
    rw [h, h0, pinSite_apply, Function.update_self]
    abel

public theorem jump_operation (R : ℝ) (w : (Fin (m + 1) → Site) → ℝ) (q : Site → ℝ) (i : Fin (m + 1)) (hw : IsShapeWeight w) (hq : Summable fun x => |q x|) :
    IsShapeWeight (jumpShape q i w) ∧
      latticeMeasure R (jumpShape q i w) = (signedConv (latticeMeasure R w) ((siteMeasure R q).map (edgeShift {i}))).map pinConfig := by
  have e1 : signedConv (latticeMeasure R w) ((siteMeasure R q).map (edgeShift {i})) =
      atoms (fun k : PinnedFamily Site (m + 1) × Site => w k.1.1 * q k.2) fun k => (fun j => scaledSite R (k.1.1 j)) + edgeShift {i} (scaledSite R k.2) := by
    change signedConv (atoms (fun x : PinnedFamily Site (m + 1) => w x.1) fun x j => scaledSite R (x.1 j)) ((atoms q (scaledSite R)).map _) = _
    rw [atoms_map hq _ (measurable_edgeShift _), atoms_conv hw.2 hq]
  have hs := summable_mul_abs hw.2 hq
  rw [e1, atoms_map hs _ measurable_pinConfig]
  refine operation_eq R (fun x b => q (x i - b) * w (Function.update x i b)) (fun c => ⟨Equiv.addRight c, fun x b => ?_⟩) hs _ (jumpEquiv i) (fun k => ?_) fun k => ?_
  · have h : Function.update (fun j => x j + c) i (b + c) = fun j => Function.update x i b j + c := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp only [Equiv.coe_addRight, h, hw.1, add_sub_add_right_eq_sub]
  · obtain ⟨y, v⟩ := k
    have h : Function.update (pinSite (jumped i y.1 v)).1 i (y.1 i - jumped i y.1 v 0) = fun j => y.1 j + -jumped i y.1 v 0 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self, sub_eq_add_neg]
      · simp only [Function.update_of_ne hj, pinSite_apply, jumped_ne hj, sub_eq_add_neg]
    have h2 : (pinSite (jumped i y.1 v)).1 i - (y.1 i - jumped i y.1 v 0) = v := by
      rw [pinSite_apply, jumped_self]
      abel
    change w y.1 * q v = q ((pinSite (jumped i y.1 v)).1 i - (y.1 i - jumped i y.1 v 0)) * w (Function.update (pinSite (jumped i y.1 v)).1 i (y.1 i - jumped i y.1 v 0))
    rw [h, h2, hw.1, mul_comm]
  · refine Eq.trans ?_ (pinConfig_scaled R (jumped i k.1.1 k.2))
    congr 1
    funext j
    by_cases hj : j = i <;> simp [jumped, edgeShift, hj, scaledSite_add]

end Phi44Eps.Proofs.LatticeOps
