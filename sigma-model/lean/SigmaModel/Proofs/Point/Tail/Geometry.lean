module

public import SigmaModel.Proofs.Point.Axial.HarmonicIntegral
public import SigmaModel.Proofs.Bg.Oper.Reflection.Swap
public import SigmaModel.Proofs.Mob.Radial.TorusTranslation

/-! Static harmonic correlation symmetries for PointTail, L7813–L7841. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.PointTail

variable {n : ℕ}

/-- Static correlations are symmetric in the sites. -/
theorem corr_zero_symm {ι : Type*} [MeasurableSpace ι]
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (x y : ι) :
    corrHarmonic μ l 0 x y = corrHarmonic μ l 0 y x := by
  simp only [PointAxial.corrHarmonic_zero_integral, real_inner_comm]

/-- Simultaneous translation of both sites preserves the static correlation. -/
theorem corr_zero_translate {t w : ℕ} [NeZero t] [NeZero w]
    (hn : 2 ≤ n) (β : ℝ) (l : ℕ) (x y z : Site t w) :
    corrHarmonic (torusLaw β t w n) l 0 (z + x) (z + y) =
      corrHarmonic (torusLaw β t w n) l 0 x y := by
  let F (q : Config (Site t w) n) :=
    inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q y : Amb n))
  have hF : Continuous F :=
    ((PointAxial.harmonic_sphere (l := l) hn).1.comp (continuous_apply x)).inner
      ((PointAxial.harmonic_sphere (l := l) hn).1.comp (continuous_apply y))
  have h := MobRadialBounds.torusLaw_translate (n := n) (by omega : 0 < n) β z
  simp only [PointAxial.corrHarmonic_zero_integral]
  conv_rhs =>
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.measurable.aestronglyMeasurable]
  rfl

/-- Exchanging the axes preserves the static correlation on a square. -/
theorem corr_zero_swap {R : ℕ} [NeZero R] (hn : 2 ≤ n) (β : ℝ)
    (l : ℕ) (x y : Site R R) :
    corrHarmonic (torusLaw β R R n) l 0 (x.2, x.1) (y.2, y.1) =
      corrHarmonic (torusLaw β R R n) l 0 x y := by
  let F (q : Config (Site R R) n) :=
    inner ℝ (harmonic l (q x : Amb n)) (harmonic l (q y : Amb n))
  have hF : Continuous F :=
    ((PointAxial.harmonic_sphere (l := l) hn).1.comp (continuous_apply x)).inner
      ((PointAxial.harmonic_sphere (l := l) hn).1.comp (continuous_apply y))
  have h := Bg.TorusLawSwap.proof R R n β (by omega : 0 < n)
  simp only [PointAxial.corrHarmonic_zero_integral]
  conv_rhs =>
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.measurable.aestronglyMeasurable]

end SigmaModel.PointTail

