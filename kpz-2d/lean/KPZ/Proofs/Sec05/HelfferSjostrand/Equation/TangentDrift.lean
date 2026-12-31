module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.JetMoments
import KPZ.Proofs.Sec05.HelfferSjostrand.Periodic

/-!
# The drift of the tangent process in (2.4)

The exponential ratio has a deterministic bound from the supremum-norm
contraction of the tangent flow. Its drift is therefore of polynomial
growth in the spatial jets of the two heights.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Equation

open Foundations Foundations.FlowExistence

/-- The spatial derivatives of orders zero, one and two of both heights. -/
public abbrev PairJets (l : ℝ≥0∞) := SpatialJets l × SpatialJets l

/-- The ratio `e^{H' - H}` of the exponentiated heights, obtained from their values and clipped at
`M`. -/
public noncomputable def clippedRatio {l : ℝ≥0∞} (M : ℝ) (J : PairJets l) :
    C(Representatives l, ℝ) :=
  (⟨fun x => min (Real.exp x) M, Real.continuous_exp.min continuous_const⟩ : C(ℝ, ℝ)).comp
    (jetValue J.2 - jetValue J.1)

public theorem continuous_clippedRatio {l : ℝ≥0∞} (M : ℝ) :
    Continuous (clippedRatio (l := l) M) :=
  (ContinuousMap.continuous_postcomp _).comp
    ((continuous_jetValue.comp continuous_snd).sub (continuous_jetValue.comp continuous_fst))

public theorem norm_clippedRatio_le {l : ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) (J : PairJets l) :
    ‖clippedRatio M J‖ ≤ M := by
  apply (ContinuousMap.norm_le _ hM).mpr
  intro x
  change ‖min (Real.exp (jetValue J.2 x - jetValue J.1 x)) M‖ ≤ M
  rw [Real.norm_of_nonneg (le_min (Real.exp_nonneg _) hM)]
  exact min_le_right _ _

public theorem clippedRatio_jetsOn {l : ℝ≥0∞} {u w : Height}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    {M : ℝ} (x : Representatives l) (hb : Real.exp (w x - u x) ≤ M) :
    clippedRatio M (jetsOn l u, jetsOn l w) x = Real.exp (w x - u x) := by
  change min (Real.exp (jetValue (jetsOn l w) x - jetValue (jetsOn l u) x)) M = _
  rw [jetValue_jetsOn hw, jetValue_jetsOn hu, min_eq_left hb]

/-- Drift of the ratio in the integrated tangent equation. -/
@[expose] public noncomputable def tangentDriftOfJets {l : ℝ≥0∞} (c M : ℝ) (J : PairJets l) :
    C(Representatives l, ℝ) :=
  clippedRatio M J * (driftOfJets c J.2 - driftOfJets c J.1)

public theorem continuous_tangentDriftOfJets {l : ℝ≥0∞} (c M : ℝ) :
    Continuous (tangentDriftOfJets (l := l) c M) :=
  (continuous_clippedRatio M).mul
    (((continuous_driftOfJets c).comp continuous_snd).sub
      ((continuous_driftOfJets c).comp continuous_fst))

public theorem norm_tangentDriftOfJets_le {l : ℝ≥0∞} (c : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (J : PairJets l) :
    ‖tangentDriftOfJets c M J‖ ≤ (M * (2 + |c|)) * (1 + ‖J‖) ^ 2 := by
  have h₁ : ‖J.1‖ ≤ ‖J‖ := norm_fst_le J
  have h₂ : ‖J.2‖ ≤ ‖J‖ := norm_snd_le J
  have hb (u : SpatialJets l) (hu : ‖u‖ ≤ ‖J‖) :
      ‖driftOfJets c u‖ ≤ ‖J‖ + ‖J‖ ^ 2 + |c| / 2 :=
    (norm_driftOfJets_le c u).trans
      (add_le_add (add_le_add hu (pow_le_pow_left₀ (norm_nonneg _) hu _)) le_rfl)
  have hn := (norm_sub_le (driftOfJets c J.2) (driftOfJets c J.1)).trans
    (add_le_add (hb _ h₂) (hb _ h₁))
  have hs : ‖driftOfJets c J.2 - driftOfJets c J.1‖ ≤ (2 + |c|) * (1 + ‖J‖) ^ 2 := by
    refine hn.trans ?_
    have ha : 0 ≤ |c| * (‖J‖ ^ 2 + 2 * ‖J‖) := by positivity
    nlinarith only [ha, norm_nonneg J]
  refine (norm_mul_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (norm_clippedRatio_le hM J) hs (norm_nonneg _) hM

/-- The shifted height `h' = h + log(a + ‖a‖ + 1)` is smooth and periodic, and `a + ‖a‖ + 1 > 0`. -/
public theorem exists_shiftedHeight {l : ℝ≥0∞} {h : Height} {a : PeriodicHeight l}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (ha : ContDiff ℝ (⊤ : ℕ∞) (a.1 : Plane → ℝ))
    (hper : IsPeriodic l h) :
    ∃ h' : Height, ContDiff ℝ (⊤ : ℕ∞) h' ∧ IsPeriodic l h' ∧
      (∀ x, 0 < a.1 x + (‖a‖ + 1)) ∧ (∀ x, h' x = h x + Real.log (a.1 x + (‖a‖ + 1))) := by
  have hn (x : Plane) := (abs_le.mp (PeriodicHeight.abs_apply_le_norm a x)).1
  have hp (x : Plane) : 0 < a.1 x + (‖a‖ + 1) := by linarith only [hn x]
  have hs := hh.add ((ha.add contDiff_const).log fun x => (hp x).ne')
  refine ⟨⟨_, hs.continuous⟩, hs, ?_, hp, fun _ => rfl⟩
  intro b hb x
  change h (x + b) + Real.log (a.1 (x + b) + (‖a‖ + 1)) =
    h x + Real.log (a.1 x + (‖a‖ + 1))
  rw [hper b hb x, a.isPeriodic b hb x]

end KPZ.HelfferSjostrand.Equation
