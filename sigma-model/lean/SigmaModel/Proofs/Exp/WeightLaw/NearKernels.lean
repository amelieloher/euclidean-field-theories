module

public import SigmaModel.Proofs.Exp.WeightLaw.StepKernels
public import SigmaModel.Proofs.Exp.WeightLaw.StepPrecision
public import SigmaModel.Proofs.Exp.WeightLaw.RowDifference
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! # Nearby regular steps have uniformly nearby sampling coefficient tables (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

/-- Equality of the step geometries identifies their root families. -/
theorem roots_of_geometry_eq {c d R c' d' R' : ℝ} {ε ε' : ℕ → EdgeCoef}
    (h : StepGeometry.ofRoots c d R ε = StepGeometry.ofRoots c' d' R' ε') : ε = ε' := by
  funext i y μ ν
  have he := congrArg (fun S : StepGeometry => S.edge i (toPlane y) μ ν) h
  change ε i (toLattice (toPlane y)) μ ν = ε' i (toLattice (toPlane y)) μ ν at he
  simpa only [LocSiteSums.toLattice_toPlane] using he

/-- The kernels of a pair of regular nearby steps have the root differences appearing in
the distance assumption, and the same scalar coefficients. -/
theorem regular_near_roots {X X' : StepData} {Cl : StepClass} {n L : ℕ}
    {σ : ℕ → ℕ → ℝ} {U W Kc P H a t : ℝ} {k : ℕ}
    (hX : X.IsRegular Cl n L σ U W Kc P H k)
    (hX' : X'.IsRegular Cl n L σ U W Kc P H k)
    (hNear : X.IsNear X' a σ t) :
    ∃ ε ε' : ℕ → EdgeCoef,
      X.O.root = edgeKer (ε X.lvl) ∧ X'.O.root = edgeKer (ε' X.lvl) ∧
      X.O.root' = edgeKer (ε (X.lvl+1)) ∧ X'.O.root' = edgeKer (ε' (X.lvl+1)) ∧
      (ε X.lvl).DistLe (ε' X.lvl) a t ∧
      (ε (X.lvl+1)).DistLe (ε' (X.lvl+1)) a t ∧
      X.S.c₀ = Cl.c₀ ∧ X'.S.c₀ = Cl.c₀ ∧
      X.O.avg = X.g.avg ∧ X'.O.avg = X.g.avg ∧
      X.O.IsBounded X.g Cl.c Cl.B ∧ X'.O.IsBounded X.g Cl.c Cl.B ∧
      X.g.IsRegular Cl.A := by
  obtain ⟨β,κ,C,hS,hO,_⟩ := hX.kernels
  obtain ⟨β',κ',C',hS',hO',_⟩ := hX'.kernels
  obtain ⟨ε,ε',c,d,R,hε,hε',hDist⟩ := hNear.root
  have he := roots_of_geometry_eq (hS.symm.trans hε)
  have he' := roots_of_geometry_eq (hS'.symm.trans hε')
  have hl := congrArg StepData.lvl hNear.same
  change X'.lvl = X.lvl at hl
  have hg := congrArg StepData.g hNear.same
  change X'.g = X.g at hg
  refine ⟨ε,ε',?_,?_,?_,?_,hDist _ (by simp),hDist _ (by simp),?_,?_,
    hO.step.2.2.1,?_,hO.bounded,?_,hO.grid⟩
  · rw [← he]
    exact hO.step.2.2.2.1
  · rw [← he',← hl]
    exact hO'.step.2.2.2.1
  · rw [← he]
    exact hO.step.2.2.2.2
  · rw [← he',← hl]
    exact hO'.step.2.2.2.2
  · rw [hS]
    rfl
  · rw [hS']
    rfl
  · rw [← hg]
    exact hO'.step.2.2.1
  · rw [← hg]
    exact hO'.bounded

end SigmaModel.WeightLaw
