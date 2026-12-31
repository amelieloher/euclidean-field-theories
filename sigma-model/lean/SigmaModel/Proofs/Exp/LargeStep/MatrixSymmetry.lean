module

public import SigmaModel.Proofs.Exp.LargeStep.FoldSymmetry
public import SigmaModel.Proofs.Exp.LargeStep.WindowSymmetry

/-!
# Row and precision transformations (Margins, L1386–L1395)
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.Margins

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem ker_root_turn {β : EdgeCoef} (hO : X.O.root = edgeKer β)
    (hβ : β.IsTurnInvariant) (e f : EdgeOf G) :
    (reflected X).ker.root (edgeTurn X e) (edgeTurn X f) = X.ker.root e f := by
  exact fold_root_half X.T X.g.twiceCentre (cut_root_half (g := X.g)
    (s := cutRange X.M) hO hβ) e f

theorem ker_root'_turn {β : EdgeCoef} (hO : X.O.root' = edgeKer β)
    (hβ : β.IsTurnInvariant) (e f : EdgeOf G') :
    (reflected X).ker.root' (coarseEdgeTurn X.T' e) (coarseEdgeTurn X.T' f) =
      X.ker.root' e f := by
  have h := fold_root_half X.T' 0 (A := X.cutO.root') (cut_root'_half_all hO hβ) e f
  rw [map_zero] at h
  exact h

theorem ker_avg_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A) (hO : X.O.avg = X.g.avg)
    (Y : G') (x : G) :
    (reflected X).ker.avg (-Y) (siteTurn X x) = X.ker.avg Y x := by
  change foldKernel (reflectPeriods X.T' 0).lift X.T.proj X.O.avg (-Y) (siteTurn X x) =
    foldKernel X.T'.lift X.T.proj X.O.avg Y x
  rw [hO]
  exact fold_avg_half X.T X.T' hg x Y

theorem ker_isoM_fine_turn (hc : X.T.IsCoarse X.g X.T') (hO : X.O.IsCovariant X.g)
    (i j : Fin 2) (e : EdgeOf G) (f : EdgeOf G') :
    (reflected X).ker.isoM (.inl (i, edgeTurn X e)) (j,coarseEdgeTurn X.T' f) =
      X.ker.isoM (.inl (i,e)) (j,f) := by
  classical
  -- A folded column with row indices is a folded edge column with the first index fixed.
  let p (r : RowOf Lattice) : RowOf G' := (r.1,projEdge X.T' r.2)
  let e' : {r : RowOf Lattice // p r = (j,f)} ≃ {z : EdgeOf Lattice // projEdge X.T' z = f} :=
    { toFun r := ⟨r.1.2,congrArg Prod.snd r.2⟩
      invFun z := ⟨(j,z),Prod.ext rfl z.2⟩
      left_inv r := Subtype.ext (Prod.ext (congrArg Prod.fst r.2).symm rfl)
      right_inv z := rfl }
  let e'' : {r : RowOf Lattice // p r = (j,coarseEdgeTurn X.T' f)} ≃
      {z : EdgeOf Lattice // projEdge X.T' z = coarseEdgeTurn X.T' f} :=
    { toFun r := ⟨r.1.2,congrArg Prod.snd r.2⟩
      invFun z := ⟨(j,z),Prod.ext rfl z.2⟩
      left_inv r := Subtype.ext (Prod.ext (congrArg Prod.fst r.2).symm rfl)
      right_inv z := rfl }
  change (∑' r : {r : RowOf Lattice // p r = (j,coarseEdgeTurn X.T' f)},
    X.cutO.isoM (.inl (i,liftEdge (reflected X).T (edgeTurn X e))) r) =
    ∑' r : {r : RowOf Lattice // p r = (j,f)}, X.cutO.isoM (.inl (i,liftEdge X.T e)) r
  rw [← e'.symm.tsum_eq, ← e''.symm.tsum_eq]
  exact fold_isoM_fine_half X.T X.T' hc hO i j e f

theorem ker_isoM_coarse_turn {β : EdgeCoef} (hO : X.O.root' = edgeKer β)
    (hβ : β.IsTurnInvariant) (h : X.O.IsExact unitStep unitStep X.S.c₀)
    (Y : G') (j : Fin 2) (f : EdgeOf G') :
    (reflected X).ker.isoM (.inr (-Y)) (j,coarseEdgeTurn X.T' f) =
      -X.ker.isoM (.inr Y) (j,f) := by
  classical
  let p (r : RowOf Lattice) : RowOf G' := (r.1,projEdge X.T' r.2)
  let reindex (f : EdgeOf G') :
      {r : RowOf Lattice // p r = (j,f)} ≃ {z : EdgeOf Lattice // projEdge X.T' z = f} :=
    { toFun r := ⟨r.1.2,congrArg Prod.snd r.2⟩
      invFun z := ⟨(j,z),Prod.ext rfl z.2⟩
      left_inv r := Subtype.ext (Prod.ext (congrArg Prod.fst r.2).symm rfl)
      right_inv z := rfl }
  change (∑' r : {r : RowOf Lattice // p r = (j,coarseEdgeTurn X.T' f)},
    X.cutO.isoM (.inr ((reflectPeriods X.T' 0).lift (-Y))) r) =
    -(∑' r : {r : RowOf Lattice // p r = (j,f)}, X.cutO.isoM (.inr (X.T'.lift Y)) r)
  rw [← (reindex f).symm.tsum_eq, ← (reindex (coarseEdgeTurn X.T' f)).symm.tsum_eq]
  exact fold_isoM_coarse_half X.T' h hO hβ Y j f

theorem rowK_turn_fine {β : EdgeCoef} (hO : X.O.root = edgeKer β)
    (hβ : β.IsTurnInvariant) (i : Fin 2) (e : EdgeOf G) (x : G) :
    (reflected X).rowK (.inl (i,edgeTurn X e)) (siteTurn X x) =
      -X.rowK (.inl (i,e)) x := by
  unfold StepOn.rowK
  simp only [Sum.elim_inl]
  -- The two gradient steps are definitionally equal; use the reflected row kernel.
  have hr : ∀ f, (reflected X).ker.root (edgeTurn X e) (edgeTurn X f) = X.ker.root e f :=
    fun f => ker_root_turn X hO hβ e f
  unfold rowKer
  split_ifs
  · change √X.S.c₀ * gradKer X.T.step (halfEdge (X.T.proj X.g.twiceCentre) X.T.step e)
      (halfSite (X.T.proj X.g.twiceCentre) x) = -(√X.S.c₀ * gradKer X.T.step e x)
    rw [grad_half, mul_neg]
  · unfold kerMul
    rw [← (edgeTurn X).tsum_eq, ← tsum_neg]
    apply tsum_congr
    intro f
    rw [hr]
    change X.ker.root e f * gradKer X.T.step (halfEdge (X.T.proj X.g.twiceCentre) X.T.step f)
      (halfSite (X.T.proj X.g.twiceCentre) x) = -(X.ker.root e f * gradKer X.T.step f x)
    rw [grad_half, mul_neg]

theorem prec_turn {β : EdgeCoef} {A : ℕ → ℝ} (hO : X.O.root = edgeKer β)
    (hβ : β.IsTurnInvariant) (hg : X.g.IsRegular A) (ha : X.O.avg = X.g.avg) (x y : G) :
    (reflected X).prec (siteTurn X x) (siteTurn X y) = X.prec x y := by
  unfold StepOn.prec StepOps.gram kerMul kerT
  congr 1
  · let r : RowOf G ≃ RowOf G := Equiv.prodCongr (Equiv.refl _) (edgeTurn X)
    rw [← r.tsum_eq]
    apply tsum_congr
    rintro ⟨i,e⟩
    have hx := rowK_turn_fine X hO hβ i e x
    have hy := rowK_turn_fine X hO hβ i e y
    change rowKer (reflected X).T.step X.S.c₀ (reflected X).ker.root (i,edgeTurn X e)
      (siteTurn X x) * rowKer (reflected X).T.step X.S.c₀ (reflected X).ker.root
      (i,edgeTurn X e) (siteTurn X y) = _
    rw [show rowKer (reflected X).T.step X.S.c₀ (reflected X).ker.root (i,edgeTurn X e)
        (siteTurn X x) = -rowKer X.T.step X.S.c₀ X.ker.root (i,e) x from hx,
      show rowKer (reflected X).T.step X.S.c₀ (reflected X).ker.root (i,edgeTurn X e)
        (siteTurn X y) = -rowKer X.T.step X.S.c₀ X.ker.root (i,e) y from hy, neg_mul_neg]
  · rw [← (Equiv.neg G').tsum_eq]
    apply tsum_congr
    intro Y
    exact congrArg₂ (· * ·) (ker_avg_turn X hg ha Y x) (ker_avg_turn X hg ha Y y)

end SigmaModel.Margins
