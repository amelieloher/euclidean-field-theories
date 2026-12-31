module

public import SigmaModel.Proofs.Count.TransferSmooth.JetBudget
public import SigmaModel.Statements.Count.NearParts

/-! # Smooth list distances with their exact fixed-depth normalizer (L7062–L7071). -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransfer

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {e v : Amb n}

theorem raw_distance_eq (f : IsFrame e v) (X Y : StepData) (U : Periods G)
    (U' : Periods G') (s : StepScales n) (i : ℕ) (a : CountRemainder n G) :
    countRawDistance false 32 f X Y U U' s i a =
      max (CountRemainder.smoothNorm Periods.plane 7 (s.M (i+1)) (s.u (i+1)) 32
        ((X.onPlane a.bulk).smoothOut-(Y.onPlane a.bulk).smoothOut))
        (CountRemainder.smoothNorm U' 7 (s.M (i+1)) (s.u (i+1)) 32
          ((X.onTorus U U' a.smooth a.cover).smoothOut -
            (Y.onTorus U U' a.smooth a.cover).smoothOut)) / ENNReal.ofReal (s.δ (i+1)) := by
  change max (max _ (max (CountRemainder.smoothNorm U' 7 _ _ 32 (0-0)) _) / _)
    (max (CountRemainder.coverNorm Periods.plane _ 32 (0 : WeightFamily ℂ n Lattice))
      (max (CountRemainder.coverNorm U' _ 32 (0 : WeightFamily ℂ n G'))
        (CountRemainder.coverNorm U' _ 32 (0 : WeightFamily ℂ n G')))/_) = _
  simp only [sub_zero,smoothNorm_zero,coverNorm_zero,ENNReal.zero_div,zero_le,max_eq_right,
    max_eq_left]
  rfl

theorem restored_distance_eq (f : IsFrame e v) (X Y : StepData) (U : Periods G)
    (U' : Periods G') (s : StepScales n) (i : ℕ) (a : CountRemainder n G) :
    let R := X.restoration a.bulk f
    let S := Y.restoration a.bulk f
    countRestoredDistance false f X Y U U' s i a =
      max (CountRemainder.smoothNorm Periods.plane 7 (s.M (i+1)) (s.u (i+1)) 32
        (R.smoothOn Periods.plane R.raw - S.smoothOn Periods.plane S.raw))
        (CountRemainder.smoothNorm U' 7 (s.M (i+1)) (s.u (i+1)) 32
          (R.smoothOn U' (X.onTorus U U' a.smooth a.cover).smoothOut -
            S.smoothOn U' (Y.onTorus U U' a.smooth a.cover).smoothOut)) /
        ENNReal.ofReal (s.δ (i+1)) := by
  change max (max _ (max (CountRemainder.smoothNorm U' 7 _ _ 32 (0-0)) _) / _)
    (max (CountRemainder.coverNorm Periods.plane _ 32 (0 : WeightFamily ℂ n Lattice))
      (max (CountRemainder.coverNorm U' _ 32 (0 : WeightFamily ℂ n G'))
        (CountRemainder.coverNorm U' _ 32 (0 : WeightFamily ℂ n G')))/_) = _
  simp only [sub_zero,smoothNorm_zero,coverNorm_zero,ENNReal.zero_div,zero_le,max_eq_right,
    max_eq_left]
  rfl

end SigmaModel.CountTransfer
