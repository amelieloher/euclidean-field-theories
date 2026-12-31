module

public import SigmaModel.Proofs.Loc.Chords.ChartChord
public import SigmaModel.Proofs.Loc.Chords.Moments
public import SigmaModel.Proofs.Loc.Chords.Paths

/-! Weighted moment of the coarse prediction in the chord recurrence (L3090–L3094). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocChordWindow

open Bg Bg.PathGeometry

private noncomputable def bondValue {n t w : ℕ} (b : ℝ)
    (e : EdgeOf (Site t w)) (q : Config (Site t w) n) : ℝ :=
  Real.sqrt b * ‖(Periods.square t w).diff q e‖

private theorem bondMeasurable {n t w : ℕ} [NeZero t] [NeZero w]
    (b : ℝ) (e : EdgeOf (Site t w)) :
    Measurable (bondValue (n := n) b e) := by
  apply Continuous.measurable
  unfold bondValue Periods.diff
  fun_prop

private theorem projPath {n t w : ℕ} [NeZero t] [NeZero w]
    (b : ℝ) (x Y : Site t w) (q : Config (Site t w) n) :
    ‖Real.sqrt b • spinProj (q x) (q Y : Amb n)‖ ≤
      ∑ j, bondValue b (pathBond x Y j) q := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hproj : spinProj (q x) (q Y : Amb n) =
      spinProj (q x) ((q Y : Amb n) - (q x : Amb n)) := by
    rw [proj_sub, proj_self, sub_zero]
  rw [hproj]
  exact (mul_le_mul_of_nonneg_left ((proj_norm _ _).trans (pathChord q x Y))
    (Real.sqrt_nonneg _)).trans_eq (by simp only [bondValue, Finset.mul_sum])

private theorem coarsePathCost {Ω : Type*} [MeasurableSpace Ω] {n t w : ℕ}
    [NeZero t] [NeZero w] {μ : Measure Ω} {W : Ω → ℝ} {p : ℝ}
    (hW : Measurable W) (hp : 1 ≤ p) (b : ℝ) {V : Ω → Config (Site t w) n}
    (hV : Measurable V) (x Y : Site t w) :
    locMoment μ p W (fun q => ∑ j, bondValue b (pathBond x Y j) (V q)) ≤
      (siteDist x Y : ℝ≥0∞) * (⨆ e, locMoment μ p W (fun q => bondValue b e (V q))) := by
  refine (moment_sum hp hW _ _ (fun j => (bondMeasurable b (pathBond x Y j)).comp hV)).trans ?_
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    le_iSup (fun e => locMoment μ p W (fun q => bondValue b e (V q))) (pathBond x Y j))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    path_length, Function.comp_def] using h

theorem coarsePredictionMoment {Ω : Type*} [MeasurableSpace Ω] {n t w : ℕ}
    [NeZero t] [NeZero w] {μ : Measure Ω} {W : Ω → ℝ} {p : ℝ}
    (hW : Measurable W) (hp : 1 ≤ p) (b : ℝ) {V : Ω → Config (Site t w) n}
    (hV : Measurable V) (x : Site t w) (a : Site t w → ℝ) :
    locMoment μ p W (fun q =>
      ∑ Y, |a Y| * ‖Real.sqrt b • spinProj (V q x) (V q Y : Amb n)‖) ≤
      ENNReal.ofReal (∑ Y, |a Y| * (siteDist x Y : ℝ)) *
      (⨆ e, locMoment μ p W (fun q => Real.sqrt b * ‖(Periods.square t w).diff (V q) e‖)) := by
  let pathCost (Y : Site t w) (q : Ω) : ℝ := ∑ j, bondValue b (pathBond x Y j) (V q)
  have hmc Y : Measurable (pathCost Y) :=
    Finset.measurable_sum _ fun j _ => (bondMeasurable b (pathBond x Y j)).comp hV
  have hpq Y q : 0 ≤ pathCost Y q := by dsimp [pathCost, bondValue]; positivity
  refine (moment_mono_of_abs (zero_le_one.trans hp) (Z := fun q => ∑ Y, |a Y| * pathCost Y q)
    ?_).trans ((moment_sum hp hW _ _ (fun Y => measurable_const.mul (hmc Y))).trans ?_)
  · intro q
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (Finset.sum_nonneg fun Y _ =>
      mul_nonneg (abs_nonneg (a Y)) (hpq Y q))]
    exact Finset.sum_le_sum fun Y _ =>
      mul_le_mul_of_nonneg_left (projPath b x Y (V q)) (abs_nonneg _)
  · change (∑ Y, locMoment μ p W (fun q => |a Y| * pathCost Y q)) ≤ _
    rw [ENNReal.ofReal_sum_of_nonneg (fun Y _ => by positivity), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro Y _
    rw [moment_scale (zero_lt_one.trans_le hp) hW (hmc Y) (abs_nonneg _),
      ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
    exact mul_le_mul_right (coarsePathCost hW hp b hV x Y) _

end SigmaModel.LocChordWindow
