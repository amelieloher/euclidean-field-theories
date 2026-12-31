module

public import SigmaModel.Statements.Gap.Lower
import SigmaModel.Proofs.Point.Limit.Geometry
import SigmaModel.Proofs.Point.SlowTests.PlaneLimit
import all SigmaModel.Proofs.Range.PlaneTests.Pairs

/-!
# RelaxGapPlane (P2:L6330, L243–L246 and L307–L320 of Paper 1)

At fixed temperature the torus variance and gradient energy converge by finite-site
weak convergence. The projection onto the torus is injective on the cylinder support
for all sufficiently large sides.
-/

public section

open MeasureTheory Filter

namespace SigmaModel

/-- The eventual torus inequality passes to every periodic plane limit. -/
theorem RelaxGapPlane.proof : RelaxGapPlane.Stmt := by
  intro n hn β K _ _ R₀ htorus μ _ hμ F p hpVal hpGrad
  have hn' : 0 < n := by omega
  obtain ⟨q₀⟩ := nonempty_of_isProbabilityMeasure μ
  rw [PointSlow.var_ae μ hpVal]
  have hp : p.snd = (PointSlow.cylinderPair μ F).snd :=
    Lp.ext (hpGrad.trans (PointSlow.cylinderPair_grad μ F).symm)
  rw [hp, PointSlow.cylinderPair_energy]
  refine le_of_tendsto_of_tendsto (PointSlow.variance_limit hn' hμ F)
    ((PointSlow.energy_limit hμ F (q₀ 0)).const_mul K) ?_
  filter_upwards [eventually_ge_atTop R₀, PointLimit.eventually_injOn_toTorus F.sites]
    with m hm hInj
  let G := RangePlaneTests.lift (m + 3) F 0
  let pR := RangePlaneTests.torusPair β m F 0
  have h := htorus (m + 3) (by omega) (by omega) G pR
    (PointSlow.cylinderPair_val _ G) (PointSlow.cylinderPair_grad _ G)
  have hval : pR.fst =ᵐ[torusLaw β (m + 3) (m + 3) n]
      fun q => F.val (q ∘ toTorus (m + 3)) := by
    simpa only [sub_zero] using RangePlaneTests.torusPair_val β m F 0
  rw [PointSlow.var_ae _ hval, RangePlaneTests.torusPair_energy β m F 0 hInj] at h
  exact h

end SigmaModel
