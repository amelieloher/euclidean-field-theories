module

public import SigmaModel.Proofs.Step.Symmetry.Square
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Proofs.Step.FoldTerm.Projection

/-! Orientation and midpoint masks for the energy in RestoreExponent (L2068–L2080). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical LocSiteSums StepSymmetry

/-- The two representations of an edge on the plane. -/
@[expose] def planeEdgeEquiv : EdgeOf Lattice ≃ Bond 0 where
  toFun e := (toPlane e.1, e.2)
  invFun e := (toLattice e.1, e.2)
  left_inv e := Prod.ext (toLattice_toPlane _) rfl
  right_inv e := by rcases e with ⟨⟨x,y⟩,i⟩; rfl

theorem plane_diff_extend {n : ℕ} (q : Config Lattice n) (e : EdgeOf Lattice) :
    bondDiff (Periods.plane.extend q) (planeEdgeEquiv e) = Periods.plane.diff q e := by
  simp [bondDiff, planeEdgeEquiv, Bond.tip, Periods.extend, toLattice_add,
    toLattice_toPlane, toLattice_step, Periods.diff, Periods.tip, Periods.step, Periods.plane]

private noncomputable def midpoint (e : EdgeOf Lattice) (i : Fin 2) : ℝ :=
  (e.1 i : ℝ) + (if e.2 = i then 1 else 0) / 2

private theorem bondDist_midpoint (e f : EdgeOf Lattice) :
    bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) =
      |midpoint e 0 - midpoint f 0| + |midpoint e 1 - midpoint f 1| := by
  change |((e.1 0 - f.1 0 : ℤ) : ℝ) +
    ((if e.2 = 0 then 1 else 0) - if f.2 = 0 then 1 else 0) / 2| +
    |((e.1 1 - f.1 1 : ℤ) : ℝ) +
    ((if e.2 = 1 then 1 else 0) - if f.2 = 1 then 1 else 0) / 2| = _
  simp only [midpoint, Int.cast_sub]
  congr 1 <;> congr 1 <;> ring

private theorem midpoint_turn (e : EdgeOf Lattice) :
    midpoint (turnEdgeEquiv 0 e) 0 = -midpoint e 1 ∧
      midpoint (turnEdgeEquiv 0 e) 1 = midpoint e 0 := by
  rcases e with ⟨x,i⟩
  fin_cases i <;> constructor <;>
    norm_num [midpoint, turnEdgeEquiv, turnEdge, quarterTurn, unitStep, Pi.sub_apply,
      Matrix.vecHead, Matrix.vecTail, Pi.single_apply]
  ring

private theorem midpoint_swap (e : EdgeOf Lattice) :
    midpoint (swapEdgeEquiv e) 0 = midpoint e 1 ∧
      midpoint (swapEdgeEquiv e) 1 = midpoint e 0 := by
  rcases e with ⟨x,i⟩
  fin_cases i <;> constructor <;>
    norm_num [midpoint, swapEdgeEquiv, swapEdge, swapAxes]

theorem bondDist_turn (e f : EdgeOf Lattice) :
    bondDist (planeEdgeEquiv (turnEdgeEquiv 0 e)) (planeEdgeEquiv (turnEdgeEquiv 0 f)) =
      bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) := by
  simp only [bondDist_midpoint, (midpoint_turn e).1, (midpoint_turn e).2,
    (midpoint_turn f).1, (midpoint_turn f).2, neg_sub_neg, abs_sub_comm, add_comm]

theorem bondDist_swap (e f : EdgeOf Lattice) :
    bondDist (planeEdgeEquiv (swapEdgeEquiv e)) (planeEdgeEquiv (swapEdgeEquiv f)) =
      bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) := by
  simp only [bondDist_midpoint, (midpoint_swap e).1, (midpoint_swap e).2,
    (midpoint_swap f).1, (midpoint_swap f).2, add_comm]

theorem bondDist_shift (a : Lattice) (e f : EdgeOf Lattice) :
    bondDist (planeEdgeEquiv ((EdgeMove.shift Periods.plane a).edge e))
      (planeEdgeEquiv ((EdgeMove.shift Periods.plane a).edge f)) =
      bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) := by
  rw [bondDist_midpoint, bondDist_midpoint]
  have h (g : EdgeOf Lattice) (i : Fin 2) :
      midpoint ((EdgeMove.shift Periods.plane a).edge g) i = midpoint g i + a i := by
    change midpoint (g.1 + a, g.2) i = _
    simp [midpoint, Pi.add_apply, Int.cast_add]
    ring
  simp only [h, add_sub_add_right_eq_sub]

theorem diff_move {n : ℕ} {φ : Lattice ≃ Lattice} (E : EdgeMove Periods.plane φ)
    (q : Config Lattice n) (e : EdgeOf Lattice) :
    Periods.plane.diff (fun x => q (φ x)) e = E.sign e • Periods.plane.diff q (E.edge e) := by
  unfold Periods.diff EdgeMove.sign
  rw [E.base, E.tip]
  by_cases h : E.reversed e = true <;> simp [h, neg_sub]

theorem mask_lattice {n : ℕ} (R u : ℝ) (q : Config Lattice n) (e : EdgeOf Lattice) :
    Periods.plane.mask R u q e =
      if ∀ f : EdgeOf Lattice, ‖Periods.plane.diff q f‖ ≤
        u * Real.exp (bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) / R) then 1 else 0 := by
  unfold Periods.mask
  congr 1
  refine propext ⟨fun h f => ?_, fun h f => ?_⟩
  · have hh := h (planeEdgeEquiv f)
    rw [plane_diff_extend] at hh
    exact hh
  · obtain ⟨f, rfl⟩ := planeEdgeEquiv.surjective f
    rw [plane_diff_extend]
    exact h f

theorem mask_move {n : ℕ} {φ : Lattice ≃ Lattice} (E : EdgeMove Periods.plane φ)
    (hE : ∀ e f, bondDist (planeEdgeEquiv (E.edge e)) (planeEdgeEquiv (E.edge f)) =
      bondDist (planeEdgeEquiv e) (planeEdgeEquiv f))
    (R u : ℝ) (q : Config Lattice n) (e : EdgeOf Lattice) :
    Periods.plane.mask R u (fun x => q (φ x)) e =
      Periods.plane.mask R u q (E.edge e) := by
  simp only [mask_lattice, diff_move E]
  congr 1
  refine propext ⟨fun h f => ?_, fun h f => ?_⟩
  · obtain ⟨f, rfl⟩ := E.edge.surjective f
    simpa [hE, norm_smul, EdgeMove.sign, apply_ite] using h f
  · simpa [hE, norm_smul, EdgeMove.sign, apply_ite] using h (E.edge f)

end SigmaModel.RestoreExponentProof
