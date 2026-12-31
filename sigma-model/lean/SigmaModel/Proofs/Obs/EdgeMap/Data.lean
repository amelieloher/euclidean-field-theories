module

public import SigmaModel.Statements.Obs.Edges
public import SigmaModel.Proofs.Obs.EdgeMap.Paths
public import SigmaModel.Proofs.Obs.EdgeMap.Stream

/-! Input data and the residual (L952–L973). -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

/-- All data of one edge-map construction. -/
structure Input (A : ℕ → ℝ) (F : FormClass) (c B : ℝ) where
  g : StepGrid
  κ : Lattice → ℝ
  C : Lattice → Lattice → ℝ
  β : EdgeCoef
  β' : EdgeCoef
  grid : g.IsRegular A
  form : IsForm F κ
  cov : g.IsCovariance κ C
  lift : β.IsLift κ c B
  lift' : β'.IsLift (g.nextForm C) c B

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- The first term of the lifted residual. -/
noncomputable def Input.fine (H : Input A F c B) :
    EdgeOf Lattice → Lattice → ℝ :=
  kerMul (edgeKer H.β) (kerMul (gradKer unitStep) (H.g.pred H.C))

/-- The output lifted gradient. -/
noncomputable def Input.coarse (H : Input A F c B) :
    EdgeOf Lattice → Lattice → ℝ :=
  kerMul (edgeKer H.β') (gradKer unitStep)

/-- The divergence-free error of the preliminary map. -/
noncomputable def Input.residual (H : Input A F c B) (e : EdgeOf Lattice)
    (Y : Lattice) : ℝ :=
  H.fine e Y - kerMul (preMap H.g) H.coarse e Y

/-- The stream function of each column of the residual. -/
noncomputable def Input.Γ (H : Input A F c B) (x Y : Lattice) : ℝ :=
  stream (fun z => H.residual (z,1) Y) x

end SigmaModel.ObsEdgeMap
