module

public import SigmaModel.Proofs.Obs.Fold.Periodisation
public import SigmaModel.Proofs.Obs.Trace.Folding
import SigmaModel.Proofs.Obs.Covariance.Covariance
import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# Folded normal equation (L4028–L4032)

The singular rotation source of the untruncated quadratic action is independent of
the fine spin coordinates by the finite normal equation.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftSource

open ObsFold ObsTorus PeriodQuotient ObsTrace

/-- The fine normal equation holds after folding on any compatible finite quotient. -/
theorem folded_normal {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hc : g.IsCovariance κ C)
    (T : Periods G) (U : Periods H) (hT : T.IsCoarse g U) :
    let K : Matrix G G ℝ := foldKernel T.lift T.proj (convKer κ)
    let Q : Matrix H G ℝ := foldKernel U.lift T.proj g.avg
    let P : Matrix G H ℝ := foldKernel T.lift U.proj (g.pred C)
    (K + Qᵀ * Q) * P = Qᵀ := by
  classical
  intro K Q P
  let V := fineSites T U hg.lawful hT
  let W := coarseSites U
  have hQ := avg_abs hg
  have hP := (cov_abs hc).mul hQ.transpose
  have hPabs : AbsBound (g.pred C) := by
    rw [pred_eq hg.lawful]
    exact hP.2
  have hQinv : W.Invariant V g.avg := by
    intro γ Y x
    change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = _
    rw [add_comm _ Y, add_comm _ x, avg_translate]
  have hCinv : V.Invariant V C := by
    intro γ x y
    change C (g.mat *ᵥ γ.val + x) (g.mat *ᵥ γ.val + y) = _
    rw [add_comm _ x, add_comm _ y]
    exact cov_translate hg hκ hc γ.val x y
  have hPinv : V.Invariant W (g.pred C) := by
    rw [pred_eq hg.lawful]
    exact hCinv.mul hQinv.transpose
  have hQt : V.fold W (kerT g.avg) = Qᵀ := W.fold_transpose V hQinv
  have hHfold : (V.fold V (g.precision κ) : Matrix G G ℝ) = K + Qᵀ * Q := by
    rw [precision_eq hg.lawful, V.fold_add V (conv_abs hκ) (hQ.transpose.mul hQ).2,
      V.fold_mul W V hQ.transpose hQ hQinv, hQt]
    change (fun x y => K x y + kerMul Qᵀ Q x y) = _
    rw [kerMul_matrix]
    rfl
  have hh := V.fold_mul V W (precision_abs hg hκ) hPabs hPinv
  rw [(NormalEquations.proof A F g hg κ C hκ hc).2.2.2.1, hHfold, hQt] at hh
  change Qᵀ = kerMul (K + Qᵀ * Q) P at hh
  rw [kerMul_matrix] at hh
  exact hh.symm

end SigmaModel.LiftSource
