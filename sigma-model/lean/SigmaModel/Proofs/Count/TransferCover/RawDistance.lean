module

public import SigmaModel.Statements.Count.NearParts

/-! The unnormalised component estimates supplied by the raw and strength
distances (L7064–L7071). -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

variable {n : ℕ} {e v : Amb n} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Read the plane and torus smooth coefficient difference budgets. -/
theorem rawSmoothNorm_le (h : IsFrame e v) (X Y : StepData)
    (U : Periods G) (U' : Periods G') (s : StepScales n) (i : ℕ) (a : CountRemainder n G)
    (p η : ℝ) (hδ : 0 < s.δ (i + 1)) (hη : 0 ≤ η)
    (hd : countRawDistance false p h X Y U U' s i a ≤ ENNReal.ofReal η) :
    CountRemainder.smoothNorm Periods.plane 7 (s.M (i + 1)) (s.u (i + 1)) p
      ((X.onPlane a.bulk).smoothOut - (Y.onPlane a.bulk).smoothOut) ≤
        ENNReal.ofReal (η * s.δ (i + 1)) ∧
    CountRemainder.smoothNorm U' 7 (s.M (i + 1)) (s.u (i + 1)) p
      ((X.onTorus U U' a.smooth a.cover).smoothOut -
        (Y.onTorus U U' a.smooth a.cover).smoothOut) ≤
        ENNReal.ofReal (η * s.δ (i + 1)) := by
  unfold countRawDistance CountRemainder.atLevel CountRemainder.norm at hd
  have hbound := (le_max_left _ _).trans hd
  rw [ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hη] at hbound
  exact ⟨(le_max_left _ _).trans hbound,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hbound⟩

/-- Read the plane and torus raw signed coefficient difference budgets. -/
theorem rawCoverNorm_le (h : IsFrame e v) (X Y : StepData)
    (U : Periods G) (U' : Periods G') (s : StepScales n) (i : ℕ) (a : CountRemainder n G)
    (p η : ℝ) (hω : 0 < s.ω (i + 1)) (hη : 0 ≤ η)
    (hd : countRawDistance true p h X Y U U' s i a ≤ ENNReal.ofReal η) :
    CountRemainder.coverNorm Periods.plane (s.M (i + 1)) p
      ((X.onPlane a.bulk).coverOut - (Y.onPlane a.bulk).coverOut) ≤
        ENNReal.ofReal (η * s.ω (i + 1)) ∧
    CountRemainder.coverNorm U' (s.M (i + 1)) p
      ((X.onTorus U U' a.smooth a.cover).coverOut -
        (Y.onTorus U U' a.smooth a.cover).coverOut) ≤
        ENNReal.ofReal (η * s.ω (i + 1)) := by
  unfold countRawDistance CountRemainder.atLevel CountRemainder.norm at hd
  have hbound := (le_max_right _ _).trans hd
  rw [ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hω)) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hη] at hbound
  exact ⟨(le_max_left _ _).trans hbound,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hbound⟩

end SigmaModel.CountTransferCover
