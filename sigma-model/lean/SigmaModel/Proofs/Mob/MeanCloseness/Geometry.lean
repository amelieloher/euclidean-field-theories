module

public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Screen.PairScore.Geometry

/-! Descendant square readouts for MobMeanCloseness, L5151–L5156 and L5282. -/

public section

namespace SigmaModel.MobMeanProof

open Classical

theorem descendants_image {t w d : ℕ} (Y : Lattice) :
    (spinDescendants d Y none).image (Periods.square t w).proj =
      square (Periods.square t w |>.proj (fun i => (d : ℤ) * Y i)) d := by
  ext x
  simp only [spinDescendants, spinCellOffsets, Finset.mem_image, Finset.mem_univ, true_and,
    square, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨(u 0).val, (u 1).val, ⟨(u 0).isLt, (u 1).isLt⟩, ?_⟩
    simp [Periods.square, Int.cast_add]
  · rintro ⟨i, k, ⟨hi, hk⟩, rfl⟩
    let u : Fin 2 → Fin d := ![⟨i, hi⟩, ⟨k, hk⟩]
    refine ⟨_, ⟨u, rfl⟩, ?_⟩
    simp [Periods.square, u, Int.cast_add]

/-- The degree-one harmonic mean on an embedded rectangular cell is its vector average. -/
theorem harmonic_mean_eq {t w n d : ℕ} [NeZero t] [NeZero w]
    (ht : d ≤ t) (hw : d ≤ w) (Y : Lattice) (Z : ℝ)
    (q : Config (Site t w) n) :
    Z⁻¹ • spinCellMean d Y none (fun x => harmonic 1 (q ((Periods.square t w).proj x))) =
      CostAngleChord.degreeOneIso n
        (mobMean Z (square ((Periods.square t w).proj (fun i => (d : ℤ) * Y i)) d) q) := by
  let S := spinDescendants d Y none
  let T := Periods.square t w
  let a := T.proj (fun i => (d : ℤ) * Y i)
  have hS : S.card = d ^ 2 := by simp [S, SpinMeanProof.descendants_card]
  have hQ := ScreenPairScore.square_card (Or.inr ht) (Or.inr hw) a
  have him : S.image T.proj = square a d := descendants_image Y
  have hinj : Set.InjOn T.proj S := Finset.card_image_iff.mp (by rw [him, hQ, hS])
  have hsum : (∑ x ∈ S, (q (T.proj x) : Amb n)) = ∑ x ∈ square a d, (q x : Amb n) := by
    rw [← him, Finset.sum_image hinj]
  simp only [spinCellMean, CostAngleChord.harmonic_one_eq, ← map_sum, ← map_smul]
  change CostAngleChord.degreeOneIso n (Z⁻¹ • ((S.card : ℝ)⁻¹ •
    ∑ x ∈ S, (q (T.proj x) : Amb n))) = _
  rw [hsum, smul_smul, ← mul_inv, mobMean, hS, hQ]

end SigmaModel.MobMeanProof
