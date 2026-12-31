module

public import SigmaModel.Proofs.Drift.TorusMatch.OriginFold
import all SigmaModel.Proofs.Drift.TorusMatch.OriginFold
import SigmaModel.Proofs.Step.LowExpansion.OriginSupports

/-!
# Folding the four origin weights, L1924 and L2238
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient LowExpansionAux

/-- The anchored scalar sums used by the numerator descend to the quotient. -/
structure OriginFoldData {Γ X Y : Type} [AddGroup Γ] [AddCommGroup X] [AddCommGroup Y]
    (P : PeriodQuotient Γ Lattice X) (Q : PeriodQuotient Γ Lattice Y)
    (I : FormalInput Lattice Lattice) (J : FormalInput X Y) : Prop where
  site : ∀ (y : Lattice) (f : X → ℝ), (∑' x, J.siteWeight (Q.proj y) x * f x) =
    ∑' x, I.siteWeight y x * f (P.proj x)
  bond : ∀ (y : Lattice) (f : RowOf Y → ℝ), (∑' x, J.bondWeight (Q.proj y) x * f x) =
    ∑' x, I.bondWeight y x * f (Q.rows.proj x)
  row : ∀ (y : Lattice) (f : RowOf X ⊕ Y → ℝ), (∑' x, J.rowWeight (Q.proj y) x * f x) =
    ∑' x, I.rowWeight y x * f ((P.rows.sum Q).proj x)
  normal : ∀ (y : Lattice) (f : RowOf Y ⊕ Y → ℝ), (∑' x, J.normalWeight (Q.proj y) x * f x) =
    ∑' x, I.normalWeight y x * f ((Q.rows.sum Q).proj x)

private theorem site_weight_fold {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y}
    (hg : I.grid.IsLawful) (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hg' : J.grid = I.grid) (hTU : J.fine.IsCoarse J.grid J.coarse) (y : Lattice)
    (f : X → ℝ) :
    (∑' x, J.siteWeight (J.coarse.proj y) x * f x) =
      ∑' x, I.siteWeight y x * f (J.fine.proj x) := by
  have h := site_sum_fold J.grid (hg' ▸ hg) J.fine J.coarse hTU y f
  refine h.trans ?_
  apply tsum_congr
  intro x
  have he : I.parent x = J.grid.index x := by
    unfold FormalInput.parent
    rw [hf,hc,hg']
    rfl
  unfold FormalInput.siteWeight
  rw [he]
  by_cases hx : J.grid.index x = y <;> simp [hx]

private theorem bond_weight_fold {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {J : FormalInput X Y} (y : Lattice) (f : RowOf Y → ℝ) :
    (∑' r, J.bondWeight (J.coarse.proj y) r * f r) =
      ∑' r : RowOf Lattice, coarseEndWeight Periods.plane r.2 y *
        f (r.1,J.coarse.proj r.2.1,r.2.2) := by
  let a := fun x : Y => if x = J.coarse.proj y then (1 : ℝ) else 0
  let b := fun x : Lattice => @ite ℝ (x = y) (Classical.propDecidable _) 1 0
  have h (f : Y → ℝ) : (∑' x, a x*f x) = ∑' x, b x*f (J.coarse.proj x) := by
    simp only [a,b,delta_sum]
  exact endpoint_sum_fold J.coarse a b (delta_finite _) (delta_finite _) h f

private theorem fine_end_fold {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X]
    {I : FormalInput Lattice Lattice} {J : FormalInput X Y}
    (hg : I.grid.IsLawful) (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hg' : J.grid = I.grid) (hTU : J.fine.IsCoarse J.grid J.coarse)
    (y : Lattice) (f : RowOf X → ℝ) :
    (∑' r, endWeight J.grid J.fine J.coarse r.2 (J.coarse.proj y) * f r) =
      ∑' r : RowOf Lattice, endWeight I.grid I.fine I.coarse r.2 y *
        f (r.1,J.fine.proj r.2.1,r.2.2) := by
  let a := J.siteWeight (J.coarse.proj y)
  let b := I.siteWeight y
  have hb : {x | b x ≠ 0}.Finite := site_weight_finite I hg hf hc y
  have h := endpoint_sum_fold J.fine a b (Set.toFinite _) hb
    (site_weight_fold hg hf hc hg' hTU y) f
  refine h.trans ?_
  apply tsum_congr
  intro r
  unfold b FormalInput.siteWeight FormalInput.parent endWeight Periods.tip
  rw [hf]
  rfl

private theorem tsum_sum_weight {A B : Type} (F : A ⊕ B → ℝ)
    (ha : Summable (fun a => F (.inl a))) (hb : Summable (fun b => F (.inr b))) :
    (∑' x, F x) = (∑' x, F (.inl x)) + (∑' x, F (.inr x)) :=
  (HasSum.sum ha.hasSum hb.hasSum (f := F)).tsum_eq

private theorem split_weight {A B : Type} (w : A ⊕ B → ℝ)
    (hw : {x | w x ≠ 0}.Finite) (f : A ⊕ B → ℝ) :
    (∑' x, w x * f x) =
      (∑' a, w (.inl a) * f (.inl a)) + (∑' b, w (.inr b) * f (.inr b)) := by
  have h := weighted_summable hw f
  exact tsum_sum_weight _ (h.comp_injective Sum.inl_injective)
    (h.comp_injective Sum.inr_injective)

private theorem full_row_fold {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] {I : FormalInput Lattice Lattice} {J : FormalInput X Y}
    (hg : I.grid.IsLawful) (hf : I.fine = Periods.plane) (hc : I.coarse = Periods.plane)
    (hg' : J.grid = I.grid) (hTU : J.fine.IsCoarse J.grid J.coarse)
    (y : Lattice) (f : RowOf X ⊕ Y → ℝ) :
    (∑' r, J.rowWeight (J.coarse.proj y) r * f r) =
      ∑' r : RowOf Lattice ⊕ Lattice, I.rowWeight y r *
        f (r.map (fun r => (r.1,J.fine.proj r.2.1,r.2.2)) J.coarse.proj) := by
  rw [split_weight _ (Set.toFinite _), split_weight _ (row_weight_finite I hg hf hc y)]
  simp only [FormalInput.rowWeight, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr]
  rw [fine_end_fold hg hf hc hg' hTU y (fun r => f (.inl r))]
  congr 1
  exact (delta_sum (J.coarse.proj y) (fun z => f (.inr z))).trans
    (delta_sum y (fun z => f (.inr (J.coarse.proj z)))).symm

private theorem normal_row_fold {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] {I : FormalInput Lattice Lattice} {J : FormalInput X Y}
    (hc : I.coarse = Periods.plane) (y : Lattice) (f : RowOf Y ⊕ Y → ℝ) :
    (∑' r, J.normalWeight (J.coarse.proj y) r * f r) =
      ∑' r : RowOf Lattice ⊕ Lattice, I.normalWeight y r *
        f (r.map (fun r => (r.1,J.coarse.proj r.2.1,r.2.2)) J.coarse.proj) := by
  rw [split_weight _ (Set.toFinite _), split_weight _ (normal_weight_finite I y)]
  simp only [FormalInput.normalWeight, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
    FormalInput.bondWeight, hc]
  rw [← bond_weight_fold (J := J) y (fun r => f (.inl r))]
  exact congrArg (_ + ·) (corner_sum_fold J.coarse y (fun z => f (.inr z)))

/-- Origin-fold data for a plane input and its finite periodization. -/
theorem origin_fold_data {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y]
    (g : StepGrid) (hg : g.IsLawful) (O : StepOps Lattice Lattice)
    (n : ℕ) (c₀ : ℝ) (sym : Finset (Bool × Bool × Bool)) (a : PolyCoef)
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U) :
    OriginFoldData (fineSites T U hg hTU) (coarseSites U)
      ⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,a⟩
      (formalInput n c₀ sym g O a T U) := by
  let I : FormalInput Lattice Lattice := ⟨n,g,Periods.plane,Periods.plane,O,c₀,sym,a⟩
  let J := formalInput n c₀ sym g O a T U
  refine ⟨site_weight_fold (I := I) (J := J) hg rfl rfl rfl hTU,
    ?_, full_row_fold (I := I) (J := J) hg rfl rfl rfl hTU,
    normal_row_fold (I := I) (J := J) rfl⟩
  exact bond_weight_fold (J := J)

end SigmaModel.DriftTorusMatch
