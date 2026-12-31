module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith

/-!
# `GapAverage`: lifting a marginal at bounded entropy

P2:L5826–5835. Let `ν` be a probability, `r` a measurable map and `π` a probability with
`π ≤ e^A • ν.map r`. Changing `ν` by the density of `π` evaluated at `r` gives a probability
with marginal `π` and relative entropy at most `A`.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.GapAverage

/-- A probability with a density at most `e^A` has relative entropy at most `A`. -/
theorem klDiv_le_of_rnDeriv_le {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : μ ≪ ν) {A : ℝ}
    (h : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ ENNReal.ofReal (Real.exp A)) :
    klDiv μ ν ≤ ENNReal.ofReal A := by
  set f : Ω → ℝ := fun x => (μ.rnDeriv ν x).toReal with hf
  have hfi : Integrable f ν := Measure.integrable_toReal_rnDeriv
  have hf1 : ∫ x, f x ∂ν = 1 := by
    rw [hf, Measure.integral_toReal_rnDeriv hac]
    exact probReal_univ
  have hgi : Integrable (fun x => f x * (A - 1) + 1) ν :=
    (hfi.mul_const _).add (integrable_const 1)
  have hle : ∀ᵐ x ∂ν, klFun (f x) ≤ f x * (A - 1) + 1 := by
    filter_upwards [h] with x hx
    have h0 : 0 ≤ f x := ENNReal.toReal_nonneg
    have h1 : f x ≤ Real.exp A := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hx
    have h2 : f x * Real.log (f x) ≤ f x * A := by
      rcases h0.eq_or_lt with h3 | h3
      · simp [← h3]
      · exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp h3).mpr h1) h0
    rw [klFun_apply]
    linarith
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal (f x * (A - 1) + 1) ∂ν :=
        lintegral_mono_ae (hle.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
    _ = ENNReal.ofReal (∫ x, (f x * (A - 1) + 1) ∂ν) := by
        refine (ofReal_integral_eq_lintegral_ofReal hgi (hle.mono fun x hx => ?_)).symm
        exact (klFun_nonneg ENNReal.toReal_nonneg).trans hx
    _ = ENNReal.ofReal A := by
        rw [integral_add (hfi.mul_const _) (integrable_const 1), integral_mul_const, hf1,
          integral_const, probReal_univ]
        congr 1
        simp

/-- A marginal dominated by `e^A` times that of `ν` is the marginal of a probability with
relative entropy at most `A`. -/
theorem exists_lift {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (r : Ω → Y) (hr : Measurable r) (π : Measure Y)
    [IsProbabilityMeasure π] {A : ℝ} (h : π ≤ ENNReal.ofReal (Real.exp A) • ν.map r) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ μ.map r = π ∧ klDiv μ ν ≤ ENNReal.ofReal A := by
  have : IsProbabilityMeasure (ν.map r) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have hac : π ≪ ν.map r :=
    (Measure.absolutelyContinuous_of_le h).trans Measure.smul_absolutelyContinuous
  set g := π.rnDeriv (ν.map r) with hg
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  have hgle : ∀ᵐ y ∂ν.map r, g y ≤ ENNReal.ofReal (Real.exp A) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hgm fun s hs _ => ?_
    rw [hg, Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    exact h s
  have hmap : (ν.withDensity (g ∘ r)).map r = π := by
    refine Eq.trans ?_ (Measure.withDensity_rnDeriv_eq π (ν.map r) hac)
    ext s hs
    rw [Measure.map_apply hr hs, withDensity_apply _ (hr hs), withDensity_apply _ hs,
      ← hg, setLIntegral_map hs hgm hr]
    rfl
  have hprob : IsProbabilityMeasure (ν.withDensity (g ∘ r)) := by
    constructor
    have h1 := congrArg (fun m : Measure Y => m Set.univ) hmap
    rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ] at h1
    exact h1.trans measure_univ
  refine ⟨_, hprob, hmap, klDiv_le_of_rnDeriv_le _ _ (withDensity_absolutelyContinuous _ _) ?_⟩
  filter_upwards [Measure.rnDeriv_withDensity ν (hgm.comp hr),
    ae_of_ae_map hr.aemeasurable hgle] with x h1 h2
  rw [h1]
  exact h2

end SigmaModel.GapAverage
