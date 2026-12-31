module

public import SigmaModel.Statements.Lift.FlatParts
public import SigmaModel.Proofs.Loc.ActionDerivative.Branches
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Mean-branch identities for LiftFlatCost (L3892–L3894)

The density normalizer is constant on the unit sphere. The folded average acts as
the same block average used by the observation density.
-/

public section

open scoped Matrix RealInnerProductSpace
open Set

namespace SigmaModel.LiftFlat

open LocDerivative

theorem mean_branch_cost {n : ℕ} (hn : 0 < n) {g : StepGrid}
    (b : ℝ) (q : Lattice → Amb n) (e v : Sph n)
    (hq : ∀ k ∈ g.block, ‖q k‖ = 1) (hm : 3 / 4 ≤ ‖g.mean q‖) :
    -Real.log (g.blockKernel b q v) =
      -Real.log (noiseScale b e) - b * inner ℝ (v : Amb n) (LocDerivative.meanDir (g.mean q)) := by
  have hsel : selector ‖g.mean q‖ = 1 := by
    unfold selector
    rw [ite_eq_right (by linarith), ite_eq_left hm]
  rw [blockKernel_eq_branches g b e q hq v (by simp)
    (fun z hz => by rw [selector, ite_eq_left hz]), hsel, sub_self, zero_mul, add_zero, one_mul,
    Real.log_mul (noiseScale_pos hn b e).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem auxiliary_compatible (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (b : ℝ) :
    ((liftAux L b).per 0).IsCoarse (ordinaryGrid φ L) ((liftAux L b).per 1) :=
  rectChain_isCompatible φ L (towerSide L (liftAuxSide b) 1)
    (towerSide L (liftAuxSide b) 1) 1 (fun _ h => towerSide_eq_mul L _ h)
    (fun _ h => towerSide_eq_mul L _ h) 0 (by decide)

theorem fold_avg_eq {G G' : Type} [AddCommGroup G] [Fintype G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'} (hg : g.IsLawful)
    (hT : T.IsCoarse g T') (Y : G') (f : G → ℝ) :
    (∑ x, foldKernel T'.lift T.proj g.avg Y x * f x) =
      ∑ k ∈ g.block, g.weight k * f (T.siteOf g T' Y k) := by
  classical
  have he : (∑ x, foldKernel T'.lift T.proj g.avg Y x * f x) =
      ∑' x, foldKernel T'.lift T.proj g.avg Y x * f x := by rw [tsum_fintype]
  rw [he, ObsEnergy.avg_apply hg hT Y f (Summable.of_finite)]
  simp_rw [ObsEnergy.blockSiteEquiv_apply]
  symm
  exact Finset.sum_subtype g.block (fun _ => Iff.rfl)
    (fun k => g.weight k * f (T.siteOf g T' Y k))

theorem auxiliary_card {L : ℕ} [NeZero L] {b : ℝ} (hs : 1 ≤ Real.log b) :
    (Fintype.card ((liftAux L b).Grp 0) : ℝ) ≤ 4 * (L : ℝ) ^ 2 * Real.log b ^ 80 ∧
    (Fintype.card ((liftAux L b).Grp 1) : ℝ) ≤ 4 * Real.log b ^ 80 := by
  let s := Real.log b
  have hs' : 1 ≤ s := hs
  have hs40 := one_le_pow₀ hs' (n := 40)
  have hceil : (↑⌈s ^ 40⌉₊ : ℝ) ≤ s ^ 40 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hside : (liftAuxSide b : ℝ) ≤ 2 * s ^ 40 := by
    unfold liftAuxSide
    change (↑(max 1 ⌈s ^ 40⌉₊) : ℝ) ≤ _
    rw [Nat.cast_max]
    simp only [Nat.cast_one, max_le_iff]
    constructor <;> linarith
  have h0 : (Fintype.card ((liftAux L b).Grp 0) : ℝ) = ((L : ℝ) * liftAuxSide b) ^ 2 := by
    change (Fintype.card (Site (towerSide L (liftAuxSide b) 1 0)
      (towerSide L (liftAuxSide b) 1 0)) : ℝ) = _
    simp [Site, Fintype.card_prod, ZMod.card, towerSide, pow_two]
  have h1 : (Fintype.card ((liftAux L b).Grp 1) : ℝ) = (liftAuxSide b : ℝ) ^ 2 := by
    change (Fintype.card (Site (towerSide L (liftAuxSide b) 1 1)
      (towerSide L (liftAuxSide b) 1 1)) : ℝ) = _
    simp [Site, Fintype.card_prod, ZMod.card, towerSide, pow_two]
  have hh : (liftAuxSide b : ℝ) ^ 2 ≤ (2 * s ^ 40) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hside _
  have hh' : (2 * s ^ 40) ^ 2 = 4 * s ^ 80 := by ring
  rw [hh'] at hh
  rw [h0, h1, mul_pow]
  exact ⟨by simpa only [mul_comm 4 ((L : ℝ) ^ 2), mul_assoc] using
    mul_le_mul_of_nonneg_left hh (sq_nonneg (L : ℝ)), hh⟩

theorem siteOf_parent {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'} (hg : g.IsLawful)
    (hT : T.IsCoarse g T') (Y : G') (k : g.block) :
    T.blockOf g T' (T.siteOf g T' Y k) = Y := by
  let x := T.siteOf g T' Y k
  have hp : T.proj (T.lift x - (g.mat *ᵥ T'.lift Y + k)) = 0 := by
    rw [map_sub, T.proj_lift, ← Periods.siteOf, sub_self]
  obtain ⟨z, hz, he⟩ := (hT _).mp hp
  have he' : T.lift x = (k : Lattice) + g.mat *ᵥ (T'.lift Y + z) := by
    rw [Matrix.mulVec_add, ← he]
    abel
  change T'.proj (g.index (T.lift x)) = Y
  rw [he', hg.index_add, (ObsFold.mem_block hg _).mp k.property, zero_add,
    map_add, T'.proj_lift, hz, add_zero]

theorem siteOf_parentDist (X : TorusChain) (i : ℕ) {g : StepGrid}
    (hT : (X.per i).IsCoarse g (X.per (i + 1))) (Y : X.Grp (i + 1)) (k : g.block) :
    X.liftParentDist g i ((X.per i).siteOf g (X.per (i + 1)) Y k) Y ≤ g.centreDist k 0 := by
  let T := X.per i
  let T' := X.per (i + 1)
  let x := T.siteOf g T' Y k
  have hp : T.proj (T.lift x - (g.mat *ᵥ T'.lift Y + k)) = 0 := by
    rw [map_sub, T.proj_lift, ← Periods.siteOf, sub_self]
  obtain ⟨z, hz, he⟩ := (hT _).mp hp
  have he' : T.lift x = (k : Lattice) + g.mat *ᵥ (T'.lift Y + z) := by
    rw [Matrix.mulVec_add, ← he]
    abel
  let Y' := T'.lift Y + z
  have hy : T'.proj Y' = Y := by
    dsimp only [Y']
    rw [map_add, T'.proj_lift, hz, add_zero]
  refine (ciInf_le (f := fun Z : {Z : Lattice // T'.proj Z = Y} => g.centreDist (T.lift x) Z)
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨Y', hy⟩).trans_eq ?_
  change g.centreDist (T.lift x) Y' = _
  rw [he']
  unfold StepGrid.centreDist StepGrid.centre
  simp only [Matrix.mulVec_zero, Pi.add_apply, Int.cast_add, Pi.zero_apply, Int.cast_zero, add_zero]
  congr 1
  ring

end SigmaModel.LiftFlat
