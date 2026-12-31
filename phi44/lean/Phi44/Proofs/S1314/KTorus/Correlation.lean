module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Exist.GibbsData

/-! The correlation in (e.AR) is an integral of an integrable product on the torus. -/

public section

open MeasureTheory

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L]

theorem torusCorrelation_integrable (hstation : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g)
    {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ} {φ : ℝ → Ω → TorusField L}
    (hsol : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {t : ℝ} (ht : 0 ≤ t) (x : TorusSite L) :
    Integrable (fun ω => φ 0 ω 0 * φ t ω x) P := by
  have hd := Bridge.torus_density (L := L) m g hg
  have hmom (y : TorusSite L) : MemLp (fun ψ : TorusField L => ψ y) 2 (torusGibbs L m g) := by
    simpa only [pow_one] using S12Exist.torusPower_memLp m g hg hd y 1
  have htLaw := (hstation L m g hg Ω P ξ φ hsol).1 t ht
  exact (hsol.initial_law.memLp_comp (hmom 0)).integrable_mul (htLaw.memLp_comp (hmom x))

end Phi44.Proofs.KTorus
