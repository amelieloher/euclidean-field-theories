module

public import SigmaModel.Proofs.Drift.TorusMatch.FoldAction
import SigmaModel.Proofs.Tools.Place.Stencil
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# Folding the formal input operators, L2219–L2238

The precision, gradient rows, and full rows are derived from primitive
period-covariant kernels. Their folds remain exact after truncation.
-/

public section

namespace SigmaModel.DriftTorusMatch

open ObsTorus ObsTorus.PeriodQuotient ObsFold
open scoped Matrix

/-- The derived linear operators needed in the graph chart sample. -/
structure InputFoldData {Γ X Y : Type} [AddGroup Γ] [AddCommGroup X] [AddCommGroup Y]
    (P : PeriodQuotient Γ Lattice X) (Q : PeriodQuotient Γ Lattice Y)
    (I : FormalInput Lattice Lattice) (J : FormalInput X Y) : Prop where
  rows : KernelFoldData P.rows P I.rows J.rows
  rows' : KernelFoldData Q.rows Q I.rows' J.rows'
  cov : KernelFoldData P P I.ops.cov J.ops.cov
  avg : KernelFoldData Q P I.ops.avg J.ops.avg
  isoM : KernelFoldData (P.rows.sum Q) Q.rows I.ops.isoM J.ops.isoM
  isoN : KernelFoldData (Q.rows.sum Q) Q.rows I.ops.isoN J.ops.isoN
  full : KernelFoldData (P.rows.sum Q) P I.full J.full
  prec : KernelFoldData P P I.prec J.prec
  parent : ∀ x, J.parent (P.proj x) = Q.proj (I.parent x)

theorem input_fold_data {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (hg : g.IsLawful) (O : StepOps Lattice Lattice)
    (n : ℕ) (c₀ : ℝ) (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef)
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U)
    (hInv : FoldInvariant (fineSites T U hg hTU) (coarseSites U) O)
    {r B : ℝ} (hr : 0 ≤ r) (hb : O.SmallOn g Periods.plane Periods.plane r B) :
    InputFoldData (fineSites T U hg hTU) (coarseSites U)
      ⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,a⟩
      (formalInput n c₀ sym g O a T U) := by
  let P := fineSites T U hg hTU
  let Q := coarseSites U
  let I : FormalInput Lattice Lattice := ⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,a⟩
  let J := formalInput n c₀ sym g O a T U
  have habs {A B : Type} {K : A → B → ℝ} {d : A → B → ℝ} {D : ℝ}
      (hd : ∀ x y, 0 ≤ d x y) (h : KernelLe d r K D D) : AbsBound K :=
    AbsBound.of_weighted hr hd h
  have hc : KernelFoldData P P I.ops.cov J.ops.cov :=
    ⟨habs (ObsEnergy.dist_nonneg Periods.plane) hb.cov,hInv.cov,rfl⟩
  have hQ : KernelFoldData Q P I.ops.avg J.ops.avg :=
    ⟨habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hb.avg,hInv.avg,rfl⟩
  have hM : KernelFoldData (P.rows.sum Q) Q.rows I.ops.isoM J.ops.isoM :=
    ⟨habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hb.isoM,hInv.isoM,rfl⟩
  have hN : KernelFoldData (Q.rows.sum Q) Q.rows I.ops.isoN J.ops.isoN :=
    ⟨habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hb.isoN,hInv.isoN,rfl⟩
  have hRoot := habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hb.root
  have hRoot' := habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hb.root'
  have hGrad : P.edges.Invariant P (gradKer unitStep) :=
    grad_invariant P ((gridMap g).comp U.proj.ker.subtype) (fun _ _ => rfl)
  have hGrad' : Q.edges.Invariant Q (gradKer unitStep) :=
    grad_invariant Q U.proj.ker.subtype (fun _ _ => rfl)
  have hd : KernelFoldData P.rows P I.rows J.rows :=
    ⟨row_abs c₀ hRoot,row_invariant P hInv.root hGrad,
      fold_row P T rfl c₀ hRoot hGrad⟩
  have hd' : KernelFoldData Q.rows Q I.rows' J.rows' :=
    ⟨row_abs c₀ hRoot',row_invariant Q hInv.root' hGrad',
      fold_row Q U rfl c₀ hRoot' hGrad'⟩
  have hFull : KernelFoldData (P.rows.sum Q) P I.full J.full := by
    have he {A B : Type} [AddCommGroup A] [AddCommGroup B] (F : FormalInput A B) :
        F.full = Sum.elim F.rows (fun x y => - F.ops.avg x y) := by
      funext x y
      cases x <;> rfl
    rw [he I, he J]
    exact hd.sum_rows hQ.neg
  have hPrec : KernelFoldData P P I.prec J.prec :=
    (hd.transpose.mul hd).add (hQ.transpose.mul hQ)
  refine ⟨hd,hd',hc,hQ,hM,hN,hFull,hPrec,?_⟩
  intro x
  exact Tools.blockOf_proj hg hTU x

end SigmaModel.DriftTorusMatch
