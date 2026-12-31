module

public import KPZ.Defs.Sec09a.Setting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith

/-!
# Displacement within a segment

The continuous maximum in Step 3 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Partition

/-- Maximum displacement from the left end of a compact interval. -/
@[expose] public noncomputable def maxDisplacement (a b : ℝ) (X : Path) : ℝ :=
  ‖X.restrict (Icc a b) - ContinuousMap.const (Icc a b) (X a)‖

public theorem continuous_maxDisplacement (a b : ℝ) : Continuous (maxDisplacement a b) :=
  ((ContinuousMap.continuous_restrict _).sub
    (ContinuousMap.continuous_const'.comp (continuous_eval_const a))).norm

public theorem maxDisplacement_nonneg (a b : ℝ) (X : Path) : 0 ≤ maxDisplacement a b X :=
  norm_nonneg _

public theorem norm_sub_le_maxDisplacement {a b u : ℝ} (hu : u ∈ Icc a b) (X : Path) :
    ‖X u - X a‖ ≤ maxDisplacement a b X :=
  ContinuousMap.norm_coe_le_norm (X.restrict (Icc a b) - ContinuousMap.const (Icc a b) (X a)) ⟨u, hu⟩

public theorem maxDisplacement_le {a b : ℝ} (X : Path) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u ∈ Icc a b, ‖X u - X a‖ ≤ M) : maxDisplacement a b X ≤ M :=
  (ContinuousMap.norm_le _ hM).2 fun u => h u u.property

public theorem ofReal_maxDisplacement_sq (a b : ℝ) (X : Path) :
    ENNReal.ofReal (maxDisplacement a b X ^ 2) =
      ⨆ r ∈ Icc a b, ENNReal.ofReal (‖X r - X a‖ ^ 2) := by
  let f := X.restrict (Icc a b) - ContinuousMap.const (Icc a b) (X a)
  have he (u : Icc a b) : f u = X u - X a := rfl
  change ENNReal.ofReal (‖f‖ ^ 2) = _
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ContinuousMap.enorm_eq_iSup_enorm,
    ENNReal.iSup_pow_of_ne_zero (by norm_num : (2 : ℕ) ≠ 0)]
  simp_rw [← ofReal_norm, he, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact iSup_subtype'' (Icc a b) (fun u => ENNReal.ofReal (‖X u - X a‖ ^ 2))

public theorem maxDisplacement_clamp {a b : ℝ} (hab : a ≤ b) (X : Path) :
    maxDisplacement a b (Path.clamp a b X) = maxDisplacement a b X := by
  unfold maxDisplacement
  congr 1
  apply ContinuousMap.ext
  intro u
  change X (max a (min b u)) - X (max a (min b a)) = X u - X a
  rw [min_eq_right u.property.2, max_eq_right u.property.1, min_eq_right hab, max_self]

/-- A displacement on two consecutive intervals is bounded by the maximum of the two shorter
displacements plus the first increment. -/
public theorem maxDisplacement_split {a b c : ℝ} (X : Path) :
    maxDisplacement a c X ≤
      Real.sqrt (maxDisplacement a b X ^ 2 + maxDisplacement b c X ^ 2) + ‖X b - X a‖ := by
  let A := maxDisplacement a b X
  let B := maxDisplacement b c X
  have ha : A ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq (show 0 ≤ A from maxDisplacement_nonneg a b X)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hb : B ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq (show 0 ≤ B from maxDisplacement_nonneg b c X)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  refine maxDisplacement_le X (by positivity) fun u hu => ?_
  by_cases hub : u ≤ b
  · exact (norm_sub_le_maxDisplacement ⟨hu.1, hub⟩ X).trans
      (ha.trans (le_add_of_nonneg_right (norm_nonneg _)))
  · calc
      _ ≤ ‖X u - X b‖ + ‖X b - X a‖ := by rw [← sub_add_sub_cancel (X u) (X b) (X a)]; exact norm_add_le _ _
      _ ≤ _ := add_le_add_left ((norm_sub_le_maxDisplacement ⟨le_of_not_ge hub, hu.2⟩ X).trans hb) _

end KPZ.Partition
