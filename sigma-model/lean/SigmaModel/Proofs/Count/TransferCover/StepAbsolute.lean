module

public import SigmaModel.Proofs.Count.TransferCover.EnergyReadout
public import SigmaModel.Proofs.Count.TransferCover.TowerFrame
public import SigmaModel.Proofs.Count.TransferCover.RowInputs
public import SigmaModel.Proofs.Count.TransferCover.CoverReadout

/-! Absolute bounds for the two towers at a fixed remaining depth, L7055–L7071. -/

public section

open scoped ENNReal

namespace SigmaModel.CountTransferCover

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- All bounds on one input needed by the retained-cover comparison. -/
structure AbsoluteStep (X : StepData) (U : Periods G) (U' : Periods G')
    (a : CountRemainder n G) {e v : Amb n} (h : IsFrame e v)
    (σ : ℕ → ℕ → ℝ) (A : ℝ) : Prop where
  rows : RowInputs (X.restoration a.bulk h) σ A
  rawPlane : ∀ P J V, ‖(X.onPlane a.bulk).coverOut P J V‖ ≤ A
  rawTorus : ∀ P J V, ‖(X.onTorus U U' a.smooth a.cover).coverOut P J V‖ ≤ A
  emptyPlane : ∀ P J V, P = ∅ → (X.onPlane a.bulk).coverOut P J V = 0
  emptyTorus : ∀ P J V, P = ∅ → (X.onTorus U U' a.smooth a.cover).coverOut P J V = 0
  changePlane : ∀ P V, ‖(X.restoration a.bulk h).changeOn Periods.plane
    (X.onPlane a.bulk).smoothOut P V‖ ≤ A
  changeTorus : ∀ P V, ‖(X.restoration a.bulk h).changeOn U'
    (X.onTorus U U' a.smooth a.cover).smoothOut P V‖ ≤ A
  coverPlane : CountRemainder.coverNorm Periods.plane X.M' 33
    ((X.restoration a.bulk h).coverOn Periods.plane
      (X.onPlane a.bulk).smoothOut (X.onPlane a.bulk).coverOut) ≤ ENNReal.ofReal A
  coverTorus : CountRemainder.coverNorm U' X.M' 33
    ((X.restoration a.bulk h).coverOn U'
      (X.onTorus U U' a.smooth a.cover).smoothOut
      (X.onTorus U U' a.smooth a.cover).coverOut) ≤ ENNReal.ofReal A
  supportPlane : ∀ P J V, ((X.restoration a.bulk h).coverOn Periods.plane
    (X.onPlane a.bulk).smoothOut (X.onPlane a.bulk).coverOut) P J V ≠ 0 →
    Periods.plane.sites J ⊆ P
  supportTorus : ∀ P J V, ((X.restoration a.bulk h).coverOn U'
    (X.onTorus U U' a.smooth a.cover).smoothOut
    (X.onTorus U U' a.smooth a.cover).coverOut) P J V ≠ 0 → U'.sites J ⊆ P

/-- The bounds which can be chosen using only fixed-depth parameters. -/
structure StepCaps (X : StepData) (A Kr Kc : ℝ) (m : ℕ) : Prop where
  positive : 0 < X.u'
  invScale : (X.u' ^ 2)⁻¹ ≤ A
  raw : X.eps ^ (1 / 4 : ℝ) ≤ A
  rawCover : X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p) ≤ A
  change : Kc * X.eps ^ (1 / 4 : ℝ) * X.big ^ m ≤ A
  restored : Kr * X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p) ≤ A
  strength : 0 < X.b
  strengthUpper : 5 * X.b / 4 ≤ A
  strengthLower : A⁻¹ ≤ X.b / 2
  c₀ : |X.S.c₀| ≤ A
  dStar : |X.S.dStar * X.u'| ≤ A

theorem absoluteStep_of (X : StepData) (U : Periods G) (U' : Periods G')
    (a : CountRemainder n G) {e v : Amb n} (h : IsFrame e v)
    (σ : ℕ → ℕ → ℝ) (A Ke Kr Kc Klog : ℝ) (m mlog : ℕ)
    (hA : 1 ≤ A) (hKe : Ke ≤ A)
    (hcaps : StepCaps X A Kr Kc m)
    (hrawP : rawConclusion mlog Klog X a.bulk (X.onPlane a.bulk))
    (hrawT : rawConclusion mlog Klog X a.bulk (X.onTorus U U' a.smooth a.cover))
    (henergy : energyConclusion 0 Ke X a.bulk (X.onPlane a.bulk))
    (hchangeP : changeConclusion m Kc X a.bulk (X.onPlane a.bulk))
    (hchangeT : changeConclusion m Kc X a.bulk (X.onTorus U U' a.smooth a.cover))
    (hrestP : restoredConclusion 0 Kr X a.bulk (X.onPlane a.bulk))
    (hrestT : restoredConclusion 0 Kr X a.bulk (X.onTorus U U' a.smooth a.cover))
    (hroot : ∀ e', (Summable fun f => ‖rootRow (X.restoration a.bulk h) e' f‖) ∧
      (∑' f, ‖rootRow (X.restoration a.bulk h) e' f‖) ≤ A)
    (hcoef : CoefBound (X.restoration a.bulk h).poly σ A) :
    AbsoluteStep X U U' a h σ A := by
  let R := X.restoration a.bulk h
  have hA0 : 0 ≤ A := by linarith
  have hRraw : R.raw.IsRegular Periods.plane 8 R.M R.u 32 (X.eps ^ (1 / 4 : ℝ)) := hrawP.1
  have hRP := hrestP e v h
  have hRT := hrestT e v h
  have he := energy_conclusion_actual X a.bulk (X.onPlane a.bulk) Ke henergy h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hcaps.positive, hcaps.invScale,
      (TermFamily.isRegular_iff _).mp hRraw |>.2.1,
      (regular_smoothNorm_le hRraw (by norm_num) le_rfl).trans
        (ENNReal.ofReal_le_ofReal hcaps.raw),
      he.localEnergy, fun μ Y => ?_, hroot, hcoef, ?_, ?_, hcaps.c₀, hcaps.dStar⟩
    · exact ⟨(he.slope μ Y).1, (he.slope μ Y).2.trans hKe⟩
    · calc
        ‖R.strength‖ = ‖R.strength - (X.b : ℂ) + (X.b : ℂ)‖ := by rw [sub_add_cancel]
        _ ≤ ‖R.strength - (X.b : ℂ)‖ + ‖(X.b : ℂ)‖ := norm_add_le _ _
        _ ≤ 5 * X.b / 4 := by
          rw [Complex.norm_real, Real.norm_of_nonneg hcaps.strength.le]
          linarith [hRP.1]
        _ ≤ A := hcaps.strengthUpper
    · exact hcaps.strengthLower.trans ((half_le_re hcaps.strength.le hRP.1).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  · exact regular_cover_value hrawP.2.2.2.1 hA0 hcaps.rawCover (by norm_num)
  · exact regular_cover_value hrawT.2.2.2.1 hA0 hcaps.rawCover (by norm_num)
  · exact WeightFamily.IsRegular.empty_support hrawP.2.2.2.1
  · exact WeightFamily.IsRegular.empty_support hrawT.2.2.2.1
  · exact fun P V => (hchangeP e v h P V).trans hcaps.change
  · exact fun P V => (hchangeT e v h P V).trans hcaps.change
  · exact (regular_coverNorm_le hRP.2 (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal hcaps.restored)
  · exact (regular_coverNorm_le hRT.2 (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal hcaps.restored)
  · exact fun P J V hne => (hRP.2.active P J V hne).2.1
  · exact fun P J V hne => (hRT.2.active P J V hne).2.1

end SigmaModel.CountTransferCover


