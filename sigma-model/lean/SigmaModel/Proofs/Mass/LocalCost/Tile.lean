module

public import SigmaModel.Proofs.Cost.Tuples.TileCost
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Defs.Mass.Periods

/-! # Common trace-cost test for MassLocalCost, L6248 and L6269. -/

public section

open MeasureTheory

namespace SigmaModel.MassLocalCost

open CostTuples

private noncomputable def planeSquareEquiv (a : Site 0 0) (W : ℕ) :
    (Fin W × Fin W) ≃ (square a W : Finset (Site 0 0)) :=
  Equiv.ofBijective (fun p => ⟨squareCorner a p.1.val p.2.val,
    mem_square_coords.mpr ⟨_, p.1.isLt, _, p.2.isLt, rfl⟩⟩) (by
    constructor
    · intro p q he
      have h := add_left_cancel (congrArg Subtype.val he)
      apply Prod.ext
      · apply Fin.ext
        have h₁ := congrArg Prod.fst h
        change (p.1.val : ℤ) = (q.1.val : ℤ) at h₁
        exact_mod_cast h₁
      · apply Fin.ext
        have h₂ := congrArg Prod.snd h
        change (p.2.val : ℤ) = (q.2.val : ℤ) at h₂
        exact_mod_cast h₂
    · intro x
      obtain ⟨i, hi, j, hj, h⟩ := mem_square_coords.mp x.property
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Subtype.ext h.symm⟩)

private theorem project_corner (a : Site 0 0) (i j T : ℕ) :
    toTorus T (squareCorner a i j) = squareCorner (toTorus T a) i j := by
  apply Prod.ext
  · change ((coordInt a.1 + (i : ℤ) : ℤ) : ZMod T) =
      (coordInt a.1 : ZMod T) + (i : ZMod T)
    push_cast
    rfl
  · change ((coordInt a.2 + (j : ℤ) : ℤ) : ZMod T) =
      (coordInt a.2 : ZMod T) + (j : ZMod T)
    push_cast
    rfl

/-- The trace ratio of a square is one common measurable test of the square
enlarged by one site on each side, on every period containing that patch. -/
theorem common_trace_test {n v : ℕ} (hn : 2 ≤ n) (hv : 0 < v)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (a : Site 0 0) :
    ∃ F : Config (square a (v + 2)) n → ℝ, Measurable F ∧
      ∀ (T : ℕ), v + 2 ≤ T → ∀ q : Config (Site T T) n,
        massRead Subtype.val F q =
          FormCalc.traceRatio β h (squareCorner (toTorus T a) 1 1) v q := by
  let W := v + 2
  have hW : 0 < W := by omega
  let e := planeSquareEquiv a W
  let F : Config (square a W) n → ℝ :=
    fun q => tileChildTest hW β h v 1 1 (fun i => q (e i))
  refine ⟨F, ?_, ?_⟩
  · exact (tileChildTest_admissible FormCalc.TraceRatioBounds.proof hW hn hβ hh hv 1 1).1.comp
      (Measurable.of_eval fun i => measurable_pi_apply (e i))
  · intro T hT q
    have ht : locTileView W (toTorus T a) false false q =
        fun i => q (toTorus T (e i).val) := by
      funext i
      change q (squareCorner (toTorus T a) i.1.val i.2.val) =
        q (toTorus T (squareCorner a i.1.val i.2.val))
      rw [project_corner]
    change tileChildTest hW β h v 1 1 (fun i => q (toTorus T (e i).val)) = _
    rw [← ht]
    exact tileChildTest_eq hW hT β h (toTorus T a) 1 1 (by omega) (by omega) q

end SigmaModel.MassLocalCost
