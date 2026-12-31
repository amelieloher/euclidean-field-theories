module

public import SigmaModel.Proofs.Obs.EdgeMap.Gradient
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-! The zero-divergence identity for the residual of the preliminary edge map,
L960–L963 and L6710–L6713. -/

public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

/-- The normal equation makes the residual divergence free for any preliminary
map that satisfies the first edge identity. -/
theorem residual_divergence {A : ℕ → ℝ} {F : FormClass} {g : StepGrid}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {β β' : EdgeCoef}
    {T : EdgeOf Lattice → EdgeOf Lattice → ℝ} {c B : ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (hβ : β.IsLift κ c B) (hβ' : β'.IsLift (g.nextForm C) c B)
    (hB : AbsBound (edgeKer β)) (hB' : AbsBound (edgeKer β')) (hT : AbsBound T)
    (hT0 : kerMul (kerT T) (gradKer unitStep) = kerMul (gradKer unitStep) g.avg) :
    let R := fun e Y =>
      kerMul (kerMul (edgeKer β) (gradKer unitStep)) (g.pred C) e Y -
        kerMul T (kerMul (edgeKer β') (gradKer unitStep)) e Y
    ∀ x Y, R (x - unitStep 0, 0) Y - R (x, 0) Y +
      R (x - unitStep 1, 1) Y - R (x, 1) Y = 0 := by
  let D := gradKer unitStep
  let U := kerMul (edgeKer β) D
  let V := kerMul (edgeKer β') D
  let P := g.pred C
  have hD : AbsBound D := ObsTorus.grad_abs
  have hU : AbsBound U := (hB.mul hD).2
  have hV : AbsBound V := (hB'.mul hD).2
  have hQ : AbsBound g.avg := avg_abs hg
  have hP : AbsBound P := by
    dsimp [P]
    rw [pred_eq hg.lawful]
    exact ((cov_abs hC).mul hQ.transpose).2
  have htrans : kerMul (kerT D) T = kerMul (kerT g.avg) (kerT D) := by
    funext x f
    have h := congrFun (congrFun hT0 f) x
    change kerMul (kerT T) D f x = kerMul D g.avg f x at h
    have h1 : kerMul (kerT D) T x f = kerMul (kerT T) D f x := by
      exact tsum_congr fun _ => mul_comm _ _
    have h2 : kerMul D g.avg f x = kerMul (kerT g.avg) (kerT D) x f := by
      exact tsum_congr fun _ => mul_comm _ _
    exact h1.trans (h.trans h2)
  have hform : kerMul (kerT D) U = convKer κ := by
    dsimp only [U, D]
    rw [edge_form_identity, hβ.form]
  have hform' : kerMul (kerT D) V = convKer (g.nextForm C) := by
    dsimp only [V, D]
    rw [edge_form_identity, hβ'.form]
  have hdiv : kerMul (kerT D) (kerMul U P) =
      kerMul (kerT D) (kerMul T V) := calc
    _ = kerMul (kerMul (kerT D) U) P := (kerMul_assoc hD.transpose hU hP).symm
    _ = kerMul (convKer κ) P := by rw [hform]
    _ = kerMul (kerT g.avg) (convKer (g.nextForm C)) :=
      (NormalEquations.proof A F g hg κ C hκ hC).1
    _ = kerMul (kerT g.avg) (kerMul (kerT D) V) := by rw [hform']
    _ = kerMul (kerMul (kerT g.avg) (kerT D)) V :=
      (kerMul_assoc hQ.transpose hD.transpose hV).symm
    _ = kerMul (kerMul (kerT D) T) V := by rw [htrans]
    _ = _ := kerMul_assoc hD.transpose hT hV
  dsimp only
  intro x Y
  have hh := congrFun (congrFun hdiv x) Y
  change kerMul (kerT (gradKer unitStep)) (kerMul U P) x Y =
    kerMul (kerT (gradKer unitStep)) (kerMul T V) x Y at hh
  rw [kerMul_gradT_left, kerMul_gradT_left, Fin.sum_univ_two, Fin.sum_univ_two] at hh
  change (kerMul U P (x - unitStep 0, 0) Y - kerMul T V (x - unitStep 0, 0) Y) -
    (kerMul U P (x, 0) Y - kerMul T V (x, 0) Y) +
    (kerMul U P (x - unitStep 1, 1) Y - kerMul T V (x - unitStep 1, 1) Y) -
    (kerMul U P (x, 1) Y - kerMul T V (x, 1) Y) = 0
  linarith only [hh]

end SigmaModel.ObsEdgeMap
