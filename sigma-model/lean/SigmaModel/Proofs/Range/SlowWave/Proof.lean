module

public import SigmaModel.Proofs.Main.Closed.TheoremF
public import SigmaModel.Proofs.Point.Limit.TwoTime
public import SigmaModel.Proofs.Range.SlowWave.Average
public import SigmaModel.Proofs.Range.SlowWave.Wave

/-!
# u.inputs.slowWave: SlowAverageSpin and SlowSpinWave without open inputs

P2:L87, P2:L110, P2:L141, P2:L862. The only main input is Theorem F of Paper 1.
-/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel

/-- `SlowAverageSpin.Stmt` without open inputs. -/
theorem SlowAverageSpin.proof : SlowAverageSpin.Stmt :=
  SlowAverageSpin.proof_of TheoremF.proof

/-- `SlowSpinWave.Stmt` without open inputs. -/
theorem SlowSpinWave.proof : SlowSpinWave.Stmt :=
  SlowSpinWave.proof_of SlowAverageSpin.proof

/-- `autoCorrelation` is the correlation `𝔼[conj F(q(0)) · F(q(t))]` along the stationary process of Paper 1,
L225–L226, for every realisation of this process. -/
theorem SlowWave.autoCorrelation_process {n R : ℕ} [NeZero R] (hn : 3 ≤ n) (hR : 3 ≤ R)
    {β : ℝ} (hβ : 0 < β) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : IsLangevin β R P q)
    (F : C(Config (Site R R) n, ℂ)) (t : ℝ≥0) :
    autoCorrelation (torusLaw β R R n) F t = (∫ o, star (F (q 0 o)) * F (q t o) ∂P).re :=
  congrArg Complex.re (PointTwoTime.proof n R hn hR β hβ Ω P q hq F F t).symm

end SigmaModel
