module

public import SigmaModel.Proofs.Pred.Divergence.Bounds
public import SigmaModel.Proofs.Pred.ShortestLift.Geometry

/-! # CutDivergence (P2:L2384–2392, P2:L2905–2909). -/

public section

namespace SigmaModel

open Compact SigmaModel.Pred CutDiv

theorem CutDivergence.proof : CutDivergence.Stmt := by
  intro rate hr
  refine ⟨boundConstant rate, boundConstant_pos rate, ?_⟩
  intro α A D hα hgap hA hD g hg K hsym hrow hK
  have hL : 1 ≤ g.L := by
    have := hg.2.1
    omega
  have hR : 3 ≤ g.fine := by
    have h := Nat.mul_le_mul_right g.coarse hL
    simp only [one_mul] at h
    exact hg.1.trans (h.trans hg.2.2.1)
  obtain ⟨_, _, _, hp, hs, hz, _, _, _⟩ := CutShortestLift.proof g.fine hR K
  let J := shortestLift g.fine K
  let w : Lattice → ℝ := fun x =>
    stripWeight g.L α D ((Periods.square g.fine g.fine).proj x)
  have hw (x : Lattice) : 0 ≤ w x := stripWeight_nonneg hD _
  have hm : 0 ≤ A / (g.L : ℝ) := by positivity
  have htransport (x z : Lattice) : w x ≤ w z * Real.exp (α * stepNorm (x-z)) := by
    let T := Periods.square g.fine g.fine
    have hd := proj_distance g.fine z x
    rw [Bg.PathGeometry.dist_comm] at hd
    refine (stripWeight_le hα.le hD hL (T.proj x) (T.proj z)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw z)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hα.le
  have hentry (x y : Lattice) :
      |J x y| ≤ A / g.L * w x * Real.exp (-rate * stepNorm (y-x)) :=
    lifted_strip_bound g α A D rate hA hD K hK x y
  have hb := edgeMatrix_bound rate α (A/g.L) hr hgap.le hm w hw htransport J hentry
  refine ⟨edgeMatrix J, edgeMatrix_divergence J (hz hrow) (hs hsym) (fun e f => (hb e f).1),
    ?_, edgeMatrix_symm J, ?_, ?_⟩
  · intro e f
    refine (hb e f).2.trans ?_
    have hw' : w e.1 ≤ 1 + D := stripWeight_le_one_add hα.le hD _
    calc
      _ ≤ boundConstant rate * (A/g.L) * (1+D) *
          Real.exp (-rate * stepNorm (e.1-f.1)/4) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw' (mul_nonneg (boundConstant_pos rate).le hm))
          (Real.exp_nonneg _)
      _ = _ := by ring
  · intro e f z
    exact edgeMatrix_translate J (g.fine • z) (fun x y => hp x y z) e f
  · intro e f
    refine (hb e f).2.trans_eq ?_
    ring

end SigmaModel
