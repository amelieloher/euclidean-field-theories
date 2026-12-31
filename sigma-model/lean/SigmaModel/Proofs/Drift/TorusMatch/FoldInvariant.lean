module

public import SigmaModel.Proofs.Drift.TorusMatch.Truncation
public import SigmaModel.Proofs.Obs.TorusStep.Exact
import all SigmaModel.Proofs.Drift.TorusMatch.Truncation
import all SigmaModel.Proofs.Obs.TorusStep.TorusStep
import all SigmaModel.Proofs.Step.Symmetry.Bounds

/-!
# Period covariance of cut kernels, L2238

The seven primitive kernels have the same period covariance before and after
a distance cutoff. Thus folding a small kernel tail preserves its bound.
-/

public section

namespace SigmaModel.DriftTorusMatch

open ObsTorus ObsTorus.PeriodQuotient StepSymmetry
open scoped Matrix

/-- The period covariance of all seven primitive kernels. This property
also applies when they have been truncated. -/
structure FoldInvariant {Γ X Y : Type} [AddGroup Γ] [AddCommGroup X] [AddCommGroup Y]
    (P : PeriodQuotient Γ Lattice X) (Q : PeriodQuotient Γ Lattice Y)
    (O : StepOps Lattice Lattice) : Prop where
  cov : P.Invariant P O.cov
  pred : P.Invariant Q O.pred
  avg : Q.Invariant P O.avg
  root : P.edges.Invariant P.edges O.root
  root' : Q.edges.Invariant Q.edges O.root'
  isoM : (P.rows.sum Q).Invariant Q.rows O.isoM
  isoN : (Q.rows.sum Q).Invariant Q.rows O.isoN

theorem regular_foldInvariant {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {𝒞 : StepClass} (hValid : 𝒞.IsValid) {g : StepGrid}
    {O : StepOps Lattice Lattice} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε')
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U) :
    FoldInvariant (fineSites T U h.grid.lawful hTU) (coarseSites U) O := by
  let P := fineSites T U h.grid.lawful hTU
  let Q := coarseSites U
  obtain ⟨a,K,ha,hC⟩ := h.cov.decay
  have hk : StepCompatibility P Q O := step_compatibility T U h.grid.lawful hTU
    hValid.c_pos.le ha.le h.step.2.2.1 h.bounded h.covariant h.step hC
    (fun x y Z => ObsFold.cov_translate h.grid h.form h.cov Z x y)
  have hPred : P.Invariant Q O.pred := by
    rw [h.exact.pred_eq]
    exact hk.cov_inv.mul hk.avg_inv.transpose
  have hMc : Q.Invariant Q.rows (fun y f => O.isoM (Sum.inr y) f) := by
    have he : (fun y f => O.isoM (Sum.inr y) f) =
        kerT (rowKer unitStep 𝒞.c₀ O.root') :=
      funext fun y => funext fun f => h.exact.isoM_coarse y f
    rw [he]
    exact (row_invariant Q hk.root'_inv hk.grad'_inv).transpose
  have hM : (P.rows.sum Q).Invariant Q.rows O.isoM := by
    intro γ x y
    cases x with
    | inl x => exact hk.fine_inv γ x y
    | inr x => exact hMc γ x y
  exact ⟨hk.cov_inv,hPred,hk.avg_inv,hk.root_inv,hk.root'_inv,hM,hk.isoN_inv⟩

/-- Folding a translation covariant family of kernels preserves its budget,
whether or not the family satisfies the exact normal equations. -/
theorem fold_smallOn {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) {O : StepOps Lattice Lattice}
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U)
    (hInv : FoldInvariant (fineSites T U hg hTU) (coarseSites U) O)
    {r B : ℝ} (hr : 0 ≤ r) (hb : O.SmallOn g Periods.plane Periods.plane r B) :
    (O.fold T U).SmallOn g T U r B := by
  let P := fineSites T U hg hTU
  let Q := coarseSites U
  have hbase (Y : Lattice) :
      T.blockBase g U (U.proj Y) = T.proj (g.mat *ᵥ Y) := base_project hTU Y
  have hd (x y : Lattice) : T.dist (T.proj x) (T.proj y) ≤ Periods.plane.dist x y := by
    rw [plane_dist, ← ObsTorus.euclNorm_neg (y - x), neg_sub]
    exact dist_sub_le T x y
  have hd' (x y : Lattice) : U.dist (U.proj x) (U.proj y) ≤ Periods.plane.dist x y := by
    rw [plane_dist, ← ObsTorus.euclNorm_neg (y - x), neg_sub]
    exact dist_sub_le U x y
  refine ⟨P.fold_bound P hr hInv.cov hd hb.cov, ?_, ?_,
    P.edges.fold_bound P.edges hr hInv.root (fun e f => hd e.1 f.1) hb.root,
    Q.edges.fold_bound Q.edges hr hInv.root' (fun e f => hd' e.1 f.1) hb.root',
    ?_, ?_⟩
  · apply P.fold_bound Q hr hInv.pred _ hb.pred
    intro x y
    change T.dist (T.proj x) (T.blockBase g U (U.proj y)) ≤
      Periods.plane.dist x (Periods.plane.blockBase g Periods.plane y)
    rw [hbase, base_apply]
    exact hd _ _
  · apply Q.fold_bound P hr hInv.avg _ hb.avg
    intro y x
    change T.dist (T.blockBase g U (U.proj y)) (T.proj x) ≤
      Periods.plane.dist (Periods.plane.blockBase g Periods.plane y) x
    rw [hbase, base_apply]
    exact hd _ _
  · apply (P.rows.sum Q).fold_bound Q.rows hr hInv.isoM _ hb.isoM
    intro x y
    cases x with
    | inl x =>
      change T.dist (T.proj (rowSite x)) (T.blockBase g U (U.proj (rowSite y))) ≤
        Periods.plane.dist (rowSite x) (Periods.plane.blockBase g Periods.plane (rowSite y))
      rw [hbase, base_apply]
      exact hd _ _
    | inr x =>
      change T.dist (T.blockBase g U (U.proj x))
        (T.blockBase g U (U.proj (rowSite y))) ≤
        Periods.plane.dist (Periods.plane.blockBase g Periods.plane x)
          (Periods.plane.blockBase g Periods.plane (rowSite y))
      rw [hbase, hbase, base_apply, base_apply]
      exact hd _ _
  · apply (Q.rows.sum Q).fold_bound Q.rows hr hInv.isoN _ hb.isoN
    intro x y
    cases x with
    | inl x => exact hd' (rowSite x) (rowSite y)
    | inr x => exact hd' x (rowSite y)

private theorem invariant_cut {Γ A B A' B' : Type} [AddGroup Γ]
    {P : PeriodQuotient Γ A A'} {Q : PeriodQuotient Γ B B'}
    {K d : A → B → ℝ} (hK : P.Invariant Q K)
    (hd : ∀ γ x y, d (P.shift γ x) (Q.shift γ y) = d x y) (R : ℝ) :
    P.Invariant Q (fun x y => if d x y ≤ R then K x y else 0) := by
  intro γ x y
  simp only [hK γ x y, hd γ x y]

private theorem plane_dist_shift (a x y : Lattice) :
    Periods.plane.dist (a+x) (a+y) = Periods.plane.dist x y := by
  simp only [plane_dist, add_sub_add_left_eq_sub]

/-- The distance cutoff respects translations by every compatible period. -/
theorem cutOps_invariant {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) {O : StepOps Lattice Lattice}
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U)
    (h : FoldInvariant (fineSites T U hg hTU) (coarseSites U) O) (R : ℝ) :
    FoldInvariant (fineSites T U hg hTU) (coarseSites U)
      (cutOps g Periods.plane Periods.plane O R) := by
  let P := fineSites T U hg hTU
  let Q := coarseSites U
  have hbase (a y : Lattice) :
      Periods.plane.blockBase g Periods.plane (a+y) =
        g.mat *ᵥ a + Periods.plane.blockBase g Periods.plane y := by
    rw [base_apply, base_apply, Matrix.mulVec_add]
  refine ⟨invariant_cut h.cov (fun γ x y => plane_dist_shift _ x y) R,
    invariant_cut h.pred ?_ R, invariant_cut h.avg ?_ R,
    invariant_cut h.root (fun γ e f => plane_dist_shift _ e.1 f.1) R,
    invariant_cut h.root' (fun γ e f => plane_dist_shift _ e.1 f.1) R,
    invariant_cut h.isoM ?_ R, invariant_cut h.isoN ?_ R⟩
  · intro γ x y
    change Periods.plane.dist (g.mat *ᵥ γ.val + x)
      (Periods.plane.blockBase g Periods.plane (γ.val + y)) = _
    rw [hbase, plane_dist_shift]
  · intro γ y x
    change Periods.plane.dist (Periods.plane.blockBase g Periods.plane (γ.val + y))
      (g.mat *ᵥ γ.val + x) = _
    rw [hbase, plane_dist_shift]
  · intro γ x y
    cases x with
    | inl x =>
      change Periods.plane.dist (g.mat *ᵥ γ.val + rowSite x)
        (Periods.plane.blockBase g Periods.plane (γ.val + rowSite y)) = _
      rw [hbase, plane_dist_shift]
      rfl
    | inr x =>
      change Periods.plane.dist (Periods.plane.blockBase g Periods.plane (γ.val + x))
        (Periods.plane.blockBase g Periods.plane (γ.val + rowSite y)) = _
      rw [hbase, hbase, plane_dist_shift]
      rfl
  · intro γ x y
    cases x with
    | inl x => exact plane_dist_shift γ.val (rowSite x) (rowSite y)
    | inr x => exact plane_dist_shift γ.val x (rowSite y)

private theorem invariant_sub {Γ A B A' B' : Type} [AddGroup Γ]
    {P : PeriodQuotient Γ A A'} {Q : PeriodQuotient Γ B B'}
    {K L : A → B → ℝ} (hK : P.Invariant Q K) (hL : P.Invariant Q L) :
    P.Invariant Q (fun x y => K x y - L x y) := by
  intro γ x y
  simp only [hK γ x y, hL γ x y]

private theorem FoldInvariant.sub {Γ X Y : Type} [AddGroup Γ]
    [AddCommGroup X] [AddCommGroup Y]
    {P : PeriodQuotient Γ Lattice X} {Q : PeriodQuotient Γ Lattice Y}
    {K L : StepOps Lattice Lattice} (hK : FoldInvariant P Q K)
    (hL : FoldInvariant P Q L) : FoldInvariant P Q (K.sub L) :=
  ⟨invariant_sub hK.cov hL.cov, invariant_sub hK.pred hL.pred,
    invariant_sub hK.avg hL.avg, invariant_sub hK.root hL.root,
    invariant_sub hK.root' hL.root', invariant_sub hK.isoM hL.isoM,
    invariant_sub hK.isoN hL.isoN⟩

private theorem foldKernel_sub {A B A' B' : Type} (lift : A' → A) (proj : B → B')
    {K L : A → B → ℝ} (hK : ObsFold.AbsBound K) (hL : ObsFold.AbsBound L) :
    foldKernel lift proj (fun x y => K x y - L x y) =
      fun x y => foldKernel lift proj K x y - foldKernel lift proj L x y := by
  funext x y
  exact ((hK.row (lift x)).of_norm.subtype _).tsum_sub ((hL.row (lift x)).of_norm.subtype _)

private theorem foldOps_sub {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (T : Periods X) (U : Periods Y) {K L : StepOps Lattice Lattice}
    {r B : ℝ} (hr : 0 ≤ r)
    (hK : K.SmallOn g Periods.plane Periods.plane r B)
    (hL : L.SmallOn g Periods.plane Periods.plane r B) :
    (K.sub L).fold T U = (K.fold T U).sub (L.fold T U) := by
  have habs {A B : Type} {K : A → B → ℝ} {d : A → B → ℝ} {R : ℝ}
      (hd : ∀ x y, 0 ≤ d x y) (h : KernelLe d r K R R) : ObsFold.AbsBound K :=
    ObsFold.AbsBound.of_weighted hr hd h
  have hcov := foldKernel_sub T.lift T.proj
    (habs (ObsEnergy.dist_nonneg Periods.plane) hK.cov)
    (habs (ObsEnergy.dist_nonneg Periods.plane) hL.cov)
  have hpred := foldKernel_sub T.lift U.proj
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hK.pred)
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hL.pred)
  have havg := foldKernel_sub U.lift T.proj
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hK.avg)
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hL.avg)
  have hroot := foldKernel_sub
    (fun e : EdgeOf X => (T.lift e.1,e.2)) (fun e : EdgeOf Lattice => (T.proj e.1,e.2))
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hK.root)
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hL.root)
  have hroot' := foldKernel_sub
    (fun e : EdgeOf Y => (U.lift e.1,e.2)) (fun e : EdgeOf Lattice => (U.proj e.1,e.2))
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hK.root')
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hL.root')
  have hM := foldKernel_sub
    (Sum.map (Prod.map id (fun e : EdgeOf X => (T.lift e.1,e.2))) U.lift)
    (Prod.map id (fun e : EdgeOf Lattice => (U.proj e.1,e.2)))
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hK.isoM)
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hL.isoM)
  have hN := foldKernel_sub
    (Sum.map (Prod.map id (fun e : EdgeOf Y => (U.lift e.1,e.2))) U.lift)
    (Prod.map id (fun e : EdgeOf Lattice => (U.proj e.1,e.2)))
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hK.isoN)
    (habs (fun _ _ => ObsEnergy.dist_nonneg Periods.plane _ _) hL.isoN)
  cases K
  cases L
  simp only [StepOps.fold, StepOps.sub, StepOps.mk.injEq]
  exact ⟨hcov,hpred,havg,hroot,hroot',hM,hN⟩

/-- The exponentially small input tail is preserved when periodizing the
cut plane kernels. -/
theorem folded_cut_tail {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) {O : StepOps Lattice Lattice}
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U)
    (hInv : FoldInvariant (fineSites T U hg hTU) (coarseSites U) O)
    {r B : ℝ} (hr : 0 ≤ r) (hb : O.SmallOn g Periods.plane Periods.plane r B)
    (R : ℝ) :
    let K := cutOps g Periods.plane Periods.plane O R
    ((O.fold T U).sub (K.fold T U)).SmallOn g T U (r/2) (Real.exp (-(r/2)*R)*B) := by
  let K := cutOps g Periods.plane Periods.plane O R
  change ((O.fold T U).sub (K.fold T U)).SmallOn g T U (r/2) (Real.exp (-(r/2)*R)*B)
  have hK := cutOps_small hb R
  rw [← foldOps_sub g T U hr hb hK]
  exact fold_smallOn hg T U hTU (hInv.sub (cutOps_invariant hg T U hTU hInv R))
    (by positivity) (cutOps_tail hb hr R)

end SigmaModel.DriftTorusMatch
