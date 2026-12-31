module

public import Phi44.Statements.S1314.DynLimit
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Restriction of lattice white noise to a torus

The centered box gives the counting-measure identification used to extend
torus test functions by zero in Lemma 13.1 (paper, lines 4468–4469).
-/

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs

/-- Shift by half the side before taking the nonnegative representative, then shift back. -/
private def boxRepresentative (L : ℕ) (y : TorusSite L) : Site :=
  fun k => ((y k + (L / 2 : ℕ) : ZMod L).val : ℤ) - ((L / 2 : ℕ) : ℤ)

private theorem boxRepresentative_mem (L : ℕ) [NeZero L] (y : TorusSite L) :
    InTorusBox L (boxRepresentative L y) := by
  intro k
  have h := ZMod.val_lt (y k + (L / 2 : ℕ) : ZMod L)
  unfold boxRepresentative
  omega

private theorem toTorusSite_boxRepresentative (L : ℕ) [NeZero L] (y : TorusSite L) :
    toTorusSite L (boxRepresentative L y) = y := by
  funext k
  change ((↑(y k + (L / 2 : ℕ) : ZMod L).val - ((L / 2 : ℕ) : ℤ) : ℤ) :
    ZMod L) = y k
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id,
    add_sub_cancel_right]

private theorem boxRepresentative_toTorusSite (L : ℕ) [NeZero L] {x : Site}
    (hx : InTorusBox L x) : boxRepresentative L (toTorusSite L x) = x := by
  funext k
  obtain ⟨hl, hu⟩ := hx k
  change (((x k : ZMod L) + (L / 2 : ℕ)).val : ℤ) - ((L / 2 : ℕ) : ℤ) = x k
  rw [← Int.cast_natCast (R := ZMod L), ← Int.cast_add, ZMod.val_intCast,
    Int.emod_eq_of_lt (by omega) (by omega)]
  exact add_sub_cancel_right _ _

private def timeBox (L : ℕ) : Set (ℝ × Site) :=
  Prod.snd ⁻¹' {x | InTorusBox L x}

private theorem measurableSet_timeBox (L : ℕ) : MeasurableSet (timeBox L) :=
  (Set.to_countable _).measurableSet.preimage measurable_snd

/-- Reduction modulo the side sends counting measure on the box to counting measure on the torus. -/
private theorem measurePreserving_toTorusSite (L : ℕ) [NeZero L] :
    MeasurePreserving (toTorusSite L)
      (Measure.count.restrict {x | InTorusBox L x}) Measure.count := by
  have hm : Measurable (toTorusSite L) := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton fun y => ?_⟩
  have hpre :
      toTorusSite L ⁻¹' {y} ∩ {x | InTorusBox L x} = {boxRepresentative L y} := by
    ext x
    constructor
    · rintro ⟨hxy, hx⟩
      change toTorusSite L x = y at hxy
      change x = boxRepresentative L y
      rw [← hxy, boxRepresentative_toTorusSite L hx]
    · intro hx
      change x = boxRepresentative L y at hx
      subst x
      exact ⟨toTorusSite_boxRepresentative L y, boxRepresentative_mem L y⟩
  rw [Measure.map_apply hm (measurableSet_singleton y),
    Measure.restrict_apply ((measurableSet_singleton y).preimage hm), hpre,
    Measure.count_singleton, Measure.count_singleton]

private theorem measurePreserving_timeReduction (L : ℕ) [NeZero L] :
    MeasurePreserving (Prod.map id (toTorusSite L))
      (latticeNoiseIntensity.restrict (timeBox L)) (torusNoiseIntensity L) := by
  let μ : Measure ℝ := volume.restrict (Set.Ici 0)
  have h := (MeasurePreserving.id μ).prod (measurePreserving_toTorusSite L)
  have hre : latticeNoiseIntensity.restrict (timeBox L) =
      μ.prod (Measure.count.restrict {x | InTorusBox L x}) := by
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Set.univ_prod]
    rfl
  rw [hre]
  exact h

private noncomputable def extendTest (L : ℕ) (h : ℝ × TorusSite L → ℝ) : ℝ × Site → ℝ :=
  (timeBox L).indicator (h ∘ Prod.map id (toTorusSite L))

private theorem memLp_extendTest (L : ℕ) [NeZero L] {h : ℝ × TorusSite L → ℝ}
    (hh : MemLp h 2 (torusNoiseIntensity L)) :
    MemLp (extendTest L h) 2 latticeNoiseIntensity :=
  (memLp_indicator_iff_restrict (measurableSet_timeBox L)).2
    (hh.comp_measurePreserving (measurePreserving_timeReduction L))

/-- The extension preserves the squared L² norm, with both square integrands integrable. -/
private theorem integral_sq_extendTest (L : ℕ) [NeZero L] {h : ℝ × TorusSite L → ℝ}
    (hh : MemLp h 2 (torusNoiseIntensity L)) :
    (∫ z, extendTest L h z ^ 2 ∂latticeNoiseIntensity) =
      ∫ z, h z ^ 2 ∂torusNoiseIntensity L := by
  have hs : (fun z => extendTest L h z ^ 2) =
      (timeBox L).indicator ((fun z => h z ^ 2) ∘ Prod.map id (toTorusSite L)) := by
    funext z
    by_cases hz : z ∈ timeBox L
    · simp only [extendTest, Set.indicator_of_mem hz, Function.comp_apply]
    · simp only [extendTest, Set.indicator_of_notMem hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hp := measurePreserving_timeReduction L
  rw [hs, integral_indicator (measurableSet_timeBox L), ← hp.map_eq]
  exact (integral_map hp.aemeasurable (hp.map_eq.symm ▸ hh.integrable_sq.aestronglyMeasurable)).symm

private theorem extendTest_linear (L : ℕ) (a : ℝ) (h k : ℝ × TorusSite L → ℝ) :
    extendTest L (a • h + k) = a • extendTest L h + extendTest L k := by
  funext z
  by_cases hz : z ∈ timeBox L
  · simp only [extendTest, Set.indicator_of_mem hz, Function.comp_apply, Pi.add_apply, Pi.smul_apply]
  · simp only [extendTest, Set.indicator_of_notMem hz, Pi.add_apply, Pi.smul_apply, smul_zero, add_zero]

private theorem restrictNoise_apply_extendTest (L : ℕ) {Ω : Type*}
    (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (h : ℝ × TorusSite L → ℝ) :
    restrictNoise L ξ h = ξ (extendTest L h) := by
  classical
  unfold restrictNoise
  congr 1
  funext z
  by_cases hz : InTorusBox L z.2
  · have hz' : z ∈ timeBox L := hz
    rw [ite_eq_left hz, extendTest, Set.indicator_of_mem hz']
    rfl
  · have hz' : z ∉ timeBox L := hz
    simp only [extendTest, ite_eq_right hz, Set.indicator_of_notMem hz']

private noncomputable def extendNoiseTest (L : ℕ) [NeZero L] (h : NoiseTest (torusNoiseIntensity L)) :
    NoiseTest latticeNoiseIntensity :=
  ⟨extendTest L h.1, memLp_extendTest L h.2⟩

private theorem measurable_restrictCoordinates (L : ℕ) [NeZero L] :
    Measurable (fun (u : NoiseTest latticeNoiseIntensity → ℝ)
      (h : NoiseTest (torusNoiseIntensity L)) => u (extendNoiseTest L h)) :=
  measurable_pi_iff.mpr fun h => measurable_pi_apply (extendNoiseTest L h)

/-- The lattice noise induces torus white noise and preserves independence of the initial field. -/
public theorem restrictNoiseIsWhite : Phi44.RestrictNoiseIsWhite.Stmt := by
  intro L _ Ω _ P ξ hξ
  constructor
  · constructor
    · intro h hh
      rw [restrictNoise_apply_extendTest, ← integral_sq_extendTest L hh]
      exact hξ.hasLaw _ (memLp_extendTest L hh)
    · intro a h k hh hk
      simp only [restrictNoise_apply_extendTest, extendTest_linear]
      exact hξ.linear a _ _ (memLp_extendTest L hh) (memLp_extendTest L hk)
  · intro β _ X hX
    have hind := hX.comp measurable_id (measurable_restrictCoordinates L)
    have hcoord :
        noiseLpCoordinates (torusNoiseIntensity L) (restrictNoise L ξ) =
          (fun (u : NoiseTest latticeNoiseIntensity → ℝ)
            (h : NoiseTest (torusNoiseIntensity L)) => u (extendNoiseTest L h)) ∘
              noiseLpCoordinates latticeNoiseIntensity ξ := by
      funext ω h
      exact congrFun (restrictNoise_apply_extendTest L ξ h.1) ω
    rw [hcoord]
    exact hind

end Phi44.Proofs
