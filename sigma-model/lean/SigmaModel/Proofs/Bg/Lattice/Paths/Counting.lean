module

public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# TorusPathCounting

Translation of a fixed leg at L4121–L4124 and shell counts for the routing
and ball growth estimates at L4044–L4048 and L4545–L4547.
-/

public section

namespace SigmaModel.Bg

open PathGeometry

variable {t w : ℕ}

private def bondOffset (d : Site t w) (j : Fin (coordinatePath (centeredSite d)).length) :
    Site t w :=
  let u := (coordinatePath (centeredSite d)).get j
  let v := reduceSite t w (pathOffset (centeredSite d) j)
  if u.2 then v else v - step t w u.1

private theorem bond_translate (x d : Site t w) (j : Fin (coordinatePath (centeredSite d)).length) :
    (pathBond x (x + d) (Fin.cast (by simp) j)).1 = x + bondOffset d j := by
  simp only [pathBond, bondOffset, add_sub_cancel_left, List.get_eq_getElem, Fin.val_cast]
  split <;> simp only [add_sub_assoc]

private theorem shell_card (o : Site t w) (r : ℕ) :
    Finite {x : Site t w // siteDist o x = r} ∧
      Nat.card {x : Site t w // siteDist o x = r} ≤ 4 * (r + 1) := by
  let S := {x : Site t w // siteDist o x = r}
  let z := fun x : S => centeredSite (x.val - o)
  have hn (x : S) : (z x 0).natAbs + (z x 1).natAbs = r :=
    (dist_centered o x.val).symm.trans x.property
  let enc (x : S) : Fin (r + 1) × Bool × Bool :=
    (⟨(z x 0).natAbs, by have := hn x; omega⟩, decide (0 ≤ z x 0), decide (0 ≤ z x 1))
  have hinj : Function.Injective enc := by
    intro x y h
    have ha₀ : (z x 0).natAbs = (z y 0).natAbs := congrArg (fun p => p.1.val) h
    have ha₁ : (z x 1).natAbs = (z y 1).natAbs := by
      have hx := hn x
      have hy := hn y
      omega
    have hs₀ : decide (0 ≤ z x 0) = decide (0 ≤ z y 0) := congrArg (·.2.1) h
    have hs₁ : decide (0 ≤ z x 1) = decide (0 ≤ z y 1) := congrArg (·.2.2) h
    simp only [decide_eq_decide] at hs₀ hs₁
    have he : z x = z y := by
      funext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · have := hs₀
        omega
      · have := hs₁
        omega
    have hxy : x.val - o = y.val - o := by
      simpa only [z, reduce_centered] using congrArg (reduceSite t w) he
    exact Subtype.ext (sub_left_injective hxy)
  refine ⟨Finite.of_injective enc hinj, ?_⟩
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.mul_assoc, Nat.mul_comm] using
    Nat.card_le_card_of_injective enc hinj

theorem TorusPathCounting.proof : TorusPathCounting.Stmt := by
  intro t w
  refine ⟨?_, shell_card⟩
  intro d j o
  refine ⟨o - bondOffset d j, ?_, ?_⟩
  · dsimp only
    rw [bond_translate, sub_add_cancel]
  · intro x hx
    rw [bond_translate] at hx
    exact eq_sub_of_add_eq hx

end SigmaModel.Bg
