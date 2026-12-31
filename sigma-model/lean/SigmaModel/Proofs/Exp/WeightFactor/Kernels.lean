module

public import SigmaModel.Proofs.Exp.WeightFactor.Root
public import SigmaModel.Proofs.Exp.WeightFactor.Folding

/-! # Perturbation of the folded local kernels (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- A row budget implies the same bound on every entry of the row. -/
theorem entry_le_of_row {I : Type*} {f : I → ℝ} {B : ℝ}
    (h : Summable (fun j => |f j|) ∧ (∑' j, |f j|) ≤ B) (j : I) :
    |f j| ≤ B :=
  (h.1.le_tsum j (fun _ _ => abs_nonneg _)).trans h.2

open Classical in
/-- Folding and cutting do not enlarge the local root-row perturbation. -/
theorem ker_root_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y) {t : ℝ}
    (hX : ∀ e, Summable (fun f => |X.O.root e f|))
    (hY : ∀ e, Summable (fun f => |Y.O.root e f|))
    (hnear : ∀ e, (∑' f, |X.O.root e f - Y.O.root e f|) ≤ t) (e : EdgeOf G) :
    Summable (fun f => |X.ker.root e f - Y.ker.root e f|) ∧
      (∑' f, |X.ker.root e f - Y.ker.root e f|) ≤ t := by
  have hg : Y.g = X.g := by rw [h.same]
  have hM : Y.M = X.M := by rw [h.same]
  have hT : Y.T = X.T := by rw [h.same]
  have hT' : Y.T' = X.T' := by rw [h.same]
  have hfold := fold_cut_difference (I := EdgeOf Lattice) (J := EdgeOf Lattice)
    (I' := EdgeOf G) (J' := EdgeOf G) (fun e => (X.T.lift e.1, e.2))
    (fun f => (X.T.proj f.1, f.2)) X.O.root Y.O.root
    (fun e f => placeDist (edgePlace e) (edgePlace f) ≤ cutRange X.M)
    e (hX _) (hY _) (hnear _)
  dsimp only at hfold
  simpa only [StepOn.ker, StepData.cutO, StepOps.cut, StepOps.fold, hg, hM, hT, hT'] using hfold

open Classical in
/-- The output root has the same perturbation estimate. -/
theorem ker_root'_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y) {t : ℝ}
    (hX : ∀ e, Summable (fun f => |X.O.root' e f|))
    (hY : ∀ e, Summable (fun f => |Y.O.root' e f|))
    (hnear : ∀ e, (∑' f, |X.O.root' e f - Y.O.root' e f|) ≤ t) (e : EdgeOf G') :
    Summable (fun f => |X.ker.root' e f - Y.ker.root' e f|) ∧
      (∑' f, |X.ker.root' e f - Y.ker.root' e f|) ≤ t := by
  have hg : Y.g = X.g := by rw [h.same]
  have hM : Y.M = X.M := by rw [h.same]
  have hT : Y.T = X.T := by rw [h.same]
  have hT' : Y.T' = X.T' := by rw [h.same]
  have hfold := fold_cut_difference (I := EdgeOf Lattice) (J := EdgeOf Lattice)
    (I' := EdgeOf G') (J' := EdgeOf G') (fun e => (X.T'.lift e.1, e.2))
    (fun f => (X.T'.proj f.1, f.2)) X.O.root' Y.O.root'
    (fun e f => placeDist (X.g.coarsePlace e) (X.g.coarsePlace f) ≤ cutRange X.M)
    e (hX _) (hY _) (hnear _)
  dsimp only at hfold
  simpa only [StepOn.ker, StepData.cutO, StepOps.cut, StepOps.fold, hg, hM, hT, hT'] using hfold

open Classical in
/-- The fine and block rows of the mixed isometry have the same folded row modulus. -/
theorem ker_isoM_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y) {t : ℝ}
    (hX : ∀ e, Summable (fun f => |X.O.isoM e f|))
    (hY : ∀ e, Summable (fun f => |Y.O.isoM e f|))
    (hnear : ∀ e, (∑' f, |X.O.isoM e f - Y.O.isoM e f|) ≤ t)
    (e : RowOf G ⊕ G') :
    Summable (fun f => |X.ker.isoM e f - Y.ker.isoM e f|) ∧
      (∑' f, |X.ker.isoM e f - Y.ker.isoM e f|) ≤ t := by
  have hg : Y.g = X.g := by rw [h.same]
  have hM : Y.M = X.M := by rw [h.same]
  have hT : Y.T = X.T := by rw [h.same]
  have hT' : Y.T' = X.T' := by rw [h.same]
  have hfold := fold_cut_difference (I := RowOf Lattice ⊕ Lattice) (J := RowOf Lattice)
    (I' := RowOf G ⊕ G') (J' := RowOf G')
    (Sum.map (Prod.map id (fun e => (X.T.lift e.1, e.2))) X.T'.lift)
    (Prod.map id (fun f => (X.T'.proj f.1, f.2))) X.O.isoM Y.O.isoM
    (fun e f => placeDist (Sum.elim (fun e => edgePlace e.2) X.g.blockPlace e)
      (X.g.coarsePlace f.2) ≤ cutRange X.M)
    e (hX _) (hY _) (hnear _)
  dsimp only at hfold
  simpa only [StepOn.ker, StepData.cutO, StepOps.cut, StepOps.fold, hg, hM, hT, hT'] using hfold

open Classical in
/-- The coarse and plaquette rows of the second isometry have the same folded row modulus. -/
theorem ker_isoN_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y) {t : ℝ}
    (hX : ∀ e, Summable (fun f => |X.O.isoN e f|))
    (hY : ∀ e, Summable (fun f => |Y.O.isoN e f|))
    (hnear : ∀ e, (∑' f, |X.O.isoN e f - Y.O.isoN e f|) ≤ t)
    (e : RowOf G' ⊕ G') :
    Summable (fun f => |X.ker.isoN e f - Y.ker.isoN e f|) ∧
      (∑' f, |X.ker.isoN e f - Y.ker.isoN e f|) ≤ t := by
  have hg : Y.g = X.g := by rw [h.same]
  have hM : Y.M = X.M := by rw [h.same]
  have hT : Y.T = X.T := by rw [h.same]
  have hT' : Y.T' = X.T' := by rw [h.same]
  have hfold := fold_cut_difference (I := RowOf Lattice ⊕ Lattice) (J := RowOf Lattice)
    (I' := RowOf G' ⊕ G') (J' := RowOf G')
    (Sum.map (Prod.map id (fun e => (X.T'.lift e.1, e.2))) X.T'.lift)
    (Prod.map id (fun f => (X.T'.proj f.1, f.2))) X.O.isoN Y.O.isoN
    (fun e f => placeDist (Sum.elim (fun e => X.g.coarsePlace e.2) X.g.plaquettePlace e)
      (X.g.coarsePlace f.2) ≤ cutRange X.M)
    e (hX _) (hY _) (hnear _)
  dsimp only at hfold
  simpa only [StepOn.ker, StepData.cutO, StepOps.cut, StepOps.fold, hg, hM, hT, hT'] using hfold

end SigmaModel.WeightFactor

