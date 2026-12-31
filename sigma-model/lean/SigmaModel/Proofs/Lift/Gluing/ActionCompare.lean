module

public import SigmaModel.Proofs.Lift.Gluing.Action
public import SigmaModel.Proofs.Lift.Gluing.CostCompare

/-! The joint local action derivative on two coincident patches, L4058. -/

public section

namespace SigmaModel.LiftGluingProof

open LiftGluingTools Classical

variable {n L : ℕ} (D : LiftStepData n L)

/-- The local action plus the observation cost on a given pair of levels. -/
@[expose] noncomputable def jointAction (X : TorusChain) (i : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) : ℝ :=
  spinActionFold (X.per i) D.localAction q -
    Real.log (X.locTransition (fun _ => D.grid) (fun _ => D.strength) i q V)

/-- The derivative of the joint local action at corresponding fine sites. -/
theorem joint_input_deriv_eq {F : FormClass} {A : ℕ → ℝ}
    (hf : IsForm F D.form) (hg : D.grid.IsRegular A) (hn : 0 < n)
    (hs : 3 ≤ 1 + Real.log D.strength)
    (X X' : TorusChain) (i j : ℕ)
    (hc : (X.per i).IsCoarse D.grid (X.per (i + 1)))
    (hc' : (X'.per j).IsCoarse D.grid (X'.per (j + 1)))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (q' : Config (X'.Grp j) n) (V' : Config (X'.Grp (j + 1)) n)
    (Y : X.Grp (i + 1)) (Y' : X'.Grp (j + 1)) (k : D.grid.block)
    (τ : Bg.RotPlane n) (hV : V Y = V' Y')
    (hq : ∀ m ∈ D.grid.block, q ((X.per i).siteOf D.grid (X.per (i + 1)) Y m) =
      q' ((X'.per j).siteOf D.grid (X'.per (j + 1)) Y' m))
    (hT : Set.InjOn (X.per i).proj (spinActionPatch (1 + Real.log D.strength) 0 : Set Lattice))
    (hT' : Set.InjOn (X'.per j).proj (spinActionPatch (1 + Real.log D.strength) 0 : Set Lattice)) :
    let x := (X.per i).siteOf D.grid (X.per (i + 1)) Y k
    let x' := (X'.per j).siteOf D.grid (X'.per (j + 1)) Y' k
    (∀ p m : spinActionPatch (1 + Real.log D.strength) 0,
      q (x + (X.per i).proj (m.val - p.val)) =
        q' (x' + (X'.per j).proj (m.val - p.val))) →
    liftBasisDeriv (x, τ) (fun v => jointAction D X i v V) q =
      liftBasisDeriv (x', τ) (fun v => jointAction D X' j v V') q' := by
  classical
  intro x x' hpatch
  apply basisDeriv_congr (c := jointAction D X i q V - jointAction D X' j q' V')
  filter_upwards [] with t
  let u := LocScore.siteCurve x (Bg.planeGenerator τ) q t x
  have hu : LocScore.siteCurve x' (Bg.planeGenerator τ) q' t x' = u := by
    apply Subtype.ext
    rw [LocScore.siteCurve_apply x' (Bg.Harmonics.plane_skew τ)]
    change _ = (LocScore.siteCurve x (Bg.planeGenerator τ) q t x : Amb n)
    rw [LocScore.siteCurve_apply x (Bg.Harmonics.plane_skew τ)]
    have he : q x = q' x' := hq k k.property
    simp [he]
  rw [siteCurve_update (x, τ) q t, siteCurve_update (x', τ) q' t, hu]
  have ha := action_update_eq D hf hs (X.per i) (X'.per j) q q' x x' u hT hT' hpatch
  have hc₀ := cost_input_update_eq X X' i j hn hg hc hc' D.strength q V q' V' Y Y' k u hV hq
  dsimp only at hc₀
  change _ - _ = _ - _ at ha
  unfold jointAction
  change _ - _ = _ - _ + (_ - _)
  linarith only [ha, hc₀]

/-- The output derivative reads only its own observation block. -/
theorem joint_output_deriv_eq {A : ℕ → ℝ} (hg : D.grid.IsRegular A) (hn : 0 < n)
    (X X' : TorusChain) (i j : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (q' : Config (X'.Grp j) n) (V' : Config (X'.Grp (j + 1)) n)
    (Y : X.Grp (i + 1)) (Y' : X'.Grp (j + 1))
    (τ : Bg.RotPlane n) (hV : V Y = V' Y')
    (hq : ∀ m ∈ D.grid.block, q ((X.per i).siteOf D.grid (X.per (i + 1)) Y m) =
      q' ((X'.per j).siteOf D.grid (X'.per (j + 1)) Y' m)) :
    liftBasisDeriv (Y, τ) (jointAction D X i q) V =
      liftBasisDeriv (Y', τ) (jointAction D X' j q') V' := by
  classical
  apply basisDeriv_congr (c := jointAction D X i q V - jointAction D X' j q' V')
  filter_upwards [] with t
  let u := LocScore.siteCurve Y (Bg.planeGenerator τ) V t Y
  have hu : LocScore.siteCurve Y' (Bg.planeGenerator τ) V' t Y' = u := by
    apply Subtype.ext
    rw [LocScore.siteCurve_apply Y' (Bg.Harmonics.plane_skew τ)]
    change _ = (LocScore.siteCurve Y (Bg.planeGenerator τ) V t Y : Amb n)
    rw [LocScore.siteCurve_apply Y (Bg.Harmonics.plane_skew τ)]
    simp [hV]
  rw [siteCurve_update (Y, τ) V t, siteCurve_update (Y', τ) V' t, hu]
  have he := cost_output_update_eq X X' i j hn hg D.strength q V q' V' Y Y' u hV hq
  unfold jointAction
  linarith only [he]

end SigmaModel.LiftGluingProof
