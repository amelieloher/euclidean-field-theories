module

public import SigmaModel.Proofs.Mob.Nested.CellSums
public import SigmaModel.Proofs.Screen.PairScore.Geometry
public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic

/-! Degree-one harmonic means on embedded rectangular cells (L5273, L5282). -/

public section

namespace SigmaModel.MobNested

open CostAngleChord

/-- Projecting lifted descendants into an embedded rectangle preserves their sum. -/
theorem descendant_sum {t w d : ℕ} [NeZero t] [NeZero w]
    {E : Type*} [AddCommMonoid E] (Y : Lattice) (ht : d ≤ t) (hw : d ≤ w)
    (f : Site t w → E) :
    ∑ x ∈ spinDescendants d Y none, f ((Periods.square t w).proj x) =
    ∑ x ∈ square ((((d : ℤ) * Y 0 : ℤ) : ZMod t),
      (((d : ℤ) * Y 1 : ℤ) : ZMod w)) d, f x := by
  rw [square_sum _ (Or.inr ht) (Or.inr hw)]
  unfold spinDescendants spinCellOffsets
  rw [Finset.sum_image]
  · apply Fintype.sum_equiv (finTwoArrowEquiv (Fin d))
    intro x
    congr 1
    ext <;> simp [mobSite, Periods.square, finTwoArrowEquiv]
  · intro x _ y _ h
    funext i
    apply Fin.ext
    have he := congrFun h i
    change (d : ℤ) * Y i + (x i).val = (d : ℤ) * Y i + (y i).val at he
    omega

/-- The first harmonic mean is the isometric image of the microscopic mean. -/
theorem harmonic_mean_eq {n d k : ℕ} (t w : ℕ → ℕ)
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (Y : Lattice) (ht : d ≤ t k) (hw : d ≤ w k)
    (Z : ℝ) (q : Config (Site (t k) (w k)) n) :
    spinMeanHarmonic 1 k d Z (rectChain t w) Y none q =
    degreeOneIso n (mobMean Z (square ((((d : ℤ) * Y 0 : ℤ) : ZMod (t k)),
      (((d : ℤ) * Y 1 : ℤ) : ZMod (w k))) d) q) := by
  classical
  unfold spinMeanHarmonic spinCellMean mobMean
  dsimp only
  rw [SpinMeanProof.descendants_card, ScreenPairScore.square_card (Or.inr ht) (Or.inr hw)]
  simp only [Option.isNone_none, ite_true, harmonic_one_eq, map_smul, map_sum,
    smul_smul, mul_inv]
  congr 1
  exact descendant_sum Y ht hw (fun x => degreeOneIso n (q x : Amb n))

end SigmaModel.MobNested
