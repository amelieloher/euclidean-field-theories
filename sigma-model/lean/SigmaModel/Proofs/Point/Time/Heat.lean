module

public import SigmaModel.Statements.Point.Tail
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Model.Closable.ModelClosable

/-! Diagonal correlation regularity for PointTimeAnchor and PointTimeIntegral (L7856–L7869). -/

public section

open MeasureTheory

namespace SigmaModel.PointTime

/-- The one-site harmonic autocorrelation of a closed gradient form is continuous,
nonnegative and nonincreasing. -/
theorem diagonal_regular {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (hG : Bg.Spectrum.IsClosedGraph (gradGraph μ)) (l : ℕ) (x : ι) :
    Continuous (fun t => corrHarmonic μ l t x x) ∧
      (∀ t, 0 ≤ corrHarmonic μ l t x x) ∧
      Antitone (fun t => corrHarmonic μ l t x x) := by
  obtain ⟨hc, _, _, hp, hm, _⟩ := ModelHeatSemigroup.proof μ hG
  unfold corrHarmonic
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_finsetSum
    intro i _
    exact Complex.continuous_re.comp (continuous_const.inner (hc _))
  · intro t
    exact Finset.sum_nonneg fun i _ => (hp t).1.re_inner_nonneg_right _
  · intro s t hst
    exact Finset.sum_le_sum fun i _ => hm (harmonicL2 μ l x i) hst

/-- The gradient graph is closed for every positive-temperature model law. -/
theorem model_closed {n R : ℕ} {a β : ℝ} (hn : 3 ≤ n) (hβ : 0 < β)
    {μ : Measure (Config (Site R R) n)} (hμ : IsModelLaw n a β R μ) :
    Bg.Spectrum.IsClosedGraph (gradGraph μ) := by
  cases hμ with
  | torus R h3 _ => exact (ModelClosable.proof.1 n hn β hβ).1 R R h3 h3
  | plane μ h => exact ModelClosable.proof.2 n hn β hβ μ h

end SigmaModel.PointTime
