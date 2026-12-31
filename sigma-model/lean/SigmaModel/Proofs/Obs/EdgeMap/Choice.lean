module

public import SigmaModel.Proofs.Obs.EdgeMap.RawMap
public import SigmaModel.Proofs.Obs.EdgeMap.MirrorData

/-! The edge map is determined by the grid and lifts, L952–L955, L6699–L6704. -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

open ObsFold DriftSchur

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- The admissible data are uniquely determined by the grid and both lifts. -/
theorem Input.unique (H K : Input A F c B)
    (hg : H.g = K.g) (hβ : H.β=K.β) (hβ' : H.β'=K.β') : H=K := by
  have hk : H.κ=K.κ := H.lift.form.symm.trans ((congrArg formOfEdge hβ).trans K.lift.form)
  have hcov : K.g.IsCovariance K.κ H.C := by
    rw [← hg,← hk]
    exact H.cov
  have hC : H.C=K.C := covariance_unique (precision_abs K.grid K.form) hcov K.cov
  cases H
  cases K
  simp only at hg hβ hβ' hk hC
  subst_vars
  rfl

noncomputable def Input.inv (H : Input A F c B) : EdgeCoef := Classical.choose H.lift'.inverse

theorem Input.inv_bound (H : Input A F c B) : H.inv.DistLe 0 c B :=
  (Classical.choose_spec H.lift'.inverse).1

theorem Input.inv_eq (H : Input A F c B) :
    kerMul (edgeKer H.β') (edgeKer H.inv) = kerOne :=
  (Classical.choose_spec H.lift'.inverse).2

open Classical in
noncomputable def rawChosen (A : ℕ → ℝ) (F : FormClass) (c B : ℝ)
    (g : StepGrid) (β β' : EdgeCoef) : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
  if h : ∃ H : Input A F c B, H.g=g ∧ H.β=β ∧ H.β'=β' then
    let H := Classical.choose h
    H.rawMap H.inv
  else 0

theorem rawChosen_eq (H : Input A F c B) :
    rawChosen A F c B H.g H.β H.β' = H.rawMap H.inv := by
  classical
  have h : ∃ K : Input A F c B, K.g=H.g ∧ K.β=H.β ∧ K.β'=H.β' :=
    ⟨H,rfl,rfl,rfl⟩
  unfold rawChosen
  rw [dite_eq_left h]
  have hK := Classical.choose_spec h
  rw [Input.unique _ H hK.1 hK.2.1 hK.2.2]

/-- Mirrored data are admissible with the original constants. -/
def Input.swap (H : Input A F c B) : Input A F c B where
  g := H.g.swapGrid
  κ := fun x => H.κ (swapAxes x)
  C := fun x y => H.C (swapAxes x) (swapAxes y)
  β := H.β.swap
  β' := H.β'.swap
  grid := H.grid.swapGrid
  form := H.form.swap
  cov := H.cov.swap
  lift := lift_swap H.lift
  lift' := by rw [StepGrid.nextForm_swap]; exact lift_swap H.lift'

theorem swapGrid_twice (g : StepGrid) : g.swapGrid.swapGrid = g := by
  cases g
  simp [StepGrid.swapGrid]
  funext i
  fin_cases i <;> simp

theorem swapEdge_twice (e : EdgeOf Lattice) : swapEdge (swapEdge e) = e :=
  reflectEdgeEquiv.left_inv e

theorem swap_add (x y : Lattice) : swapAxes (x+y) = swapAxes x+swapAxes y := by
  funext i
  fin_cases i <;> rfl

theorem formDist_swap {κ κ' : Lattice → ℝ} {a t : ℝ} (h : FormDistLe κ κ' a t) :
    FormDistLe (fun x => κ (swapAxes x)) (fun x => κ' (swapAxes x)) a t := by
  intro S
  have h' := h (S.image swapAxes)
  rw [Finset.sum_image (fun x _ y _ h => swapAxes_injective h)] at h'
  simpa only [euclNorm_swap] using h'

end SigmaModel.ObsEdgeMap
