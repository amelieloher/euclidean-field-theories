module

public import SigmaModel.Statements.Drift.Ordinary
public import SigmaModel.Statements.Obs.Assembly
public import SigmaModel.Proofs.Obs.Grid.GridInstances
public import SigmaModel.Proofs.Obs.Fold.LaplaceForm
public import SigmaModel.Proofs.Obs.FreeStep.Proof

/-!
# OrdinaryTower (L778–801, L929–947, L2141–2157, L2182–2186)

The ordinary free tower supplies the kernels of the formal steps. The same
level roots define the geometry, with all constants chosen before the side.
-/

public section

namespace SigmaModel

theorem OrdinaryTower.proof_of (hCov : Covariance.Stmt) (hIso : Isometry.Stmt)
    (hContract : FreeDifferenceContract.Stmt) (hInverse : InverseFormDifference.Stmt)
    (hCovDiff : CovarianceDifference.Stmt) (hGeom : GeometryValid.Stmt) :
    OrdinaryTower.Stmt := by
  intro n _ φ hφ
  obtain ⟨A, Lg, hg⟩ := GridInstances.proof φ hφ
  obtain ⟨F, c₀, c, B, Lf, root, step, hc₀, hc₁, hc, hB, htower, -⟩ :=
    exists_regularTower LaplaceForm.proof FreeStep.proof hCov hIso hContract hInverse hCovDiff A
  let Cl : StepClass := ⟨A, F.narrow, c₀, c, B, c₀ / 32, 2 * √2 / c⟩
  have hCl : Cl.IsValid := ⟨by dsimp [Cl]; positivity, by dsimp [Cl]; linarith,
    hc₁, hc, hB, by dsimp [Cl]; rw [mul_div_cancel₀ _ hc.ne']⟩
  refine ⟨Cl, B, max Lg Lf, fun L _ hL _ => ?_⟩
  let g := ordinaryGrid φ L
  obtain ⟨hgR, hgS, -⟩ := hg L ((le_max_left _ _).trans hL)
  obtain ⟨κ, C, hT⟩ := htower (fun _ => g) fun _ =>
    ⟨hgR, (le_max_right _ _).trans hL⟩
  let ε := levelRoot c₀ root κ
  let T : FormalTower := ⟨n, c₀, Finset.univ, fun _ => g,
    fun i => step (i = 0) g (κ i) (C i)⟩
  have hSym := hT.reflective (fun _ => hgS)
  have hBase : ε 0 = edgeScalar √(1 - c₀) := by simp [ε, levelRoot]
  have hReg : T.IsRegular Cl κ C ε := by
    refine ⟨rfl, hT.start, hT.tower, hBase, fun i => ?_⟩
    exact ⟨hCl, hT.regular i,
      Or.inr ⟨rfl, hgS, (hSym i).1, (hSym i).2.1,
        (hSym (i + 1)).2.1, (hSym i).2.2⟩⟩
  refine ⟨T, κ, C, ε, rfl, rfl, rfl, hReg, ?_⟩
  exact hGeom φ A F c₀ c B Cl.d Cl.R hCl.d_pos hCl.d_lt hc hCl.radius L κ C ε
    hgR hT.form hT.start hT.tower
    (fun i => ⟨(hT.regular i).root, (hSym i).2.1⟩) hBase

end SigmaModel
