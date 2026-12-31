module

public import SigmaModel.Statements.Screen.Fixed
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import SigmaModel.Proofs.Bg.Laws.Tower.Disintegration
import SigmaModel.Proofs.Bg.Laws.Tower.Tower
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Disintegration at the fixed spins
The unnormalised weight in `ScreenFixDual` moves to the exterior marginal by
its dependence on the fixed spins, L5820–L5822.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ScreenFixing

open Bg FormCalc

variable {t w n : ℕ} {X E I : Finset (Site t w)}

abbrev ExteriorSpins (I : Finset (Site t w)) (n : ℕ) :=
  Config {x : Site t w // x ∉ I} n

/-- Fill the unused coordinates in the exterior data with a fixed configuration. -/
def fillInside (I : Finset (Site t w)) (η : Config (Site t w) n)
    (ξ : ExteriorSpins I n) : Config (Site t w) n :=
  fun x => if hx : x ∈ I then η x else ξ ⟨x, hx⟩

theorem continuous_fillInside (I : Finset (Site t w)) (η : Config (Site t w) n) :
    Continuous (fillInside I η) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ I
  · simpa [fillInside, hx] using (continuous_const : Continuous (fun _ : ExteriorSpins I n => η x))
  · simpa [fillInside, hx] using (continuous_apply (⟨x, hx⟩ : {x // x ∉ I})
      : Continuous (fun ξ : ExteriorSpins I n => ξ ⟨x, hx⟩))

/-- Combine exterior and active coordinates into a full configuration. -/
def joinSpins (I : Finset (Site t w)) (η : Config (Site t w) n)
    (z : ExteriorSpins I n × Config I n) : Config (Site t w) n :=
  glue I z.2 (fillInside I η z.1)

theorem continuous_joinSpins (I : Finset (Site t w)) (η : Config (Site t w) n) :
    Continuous (joinSpins I η) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ I
  · simpa [joinSpins, glue, hx, Function.comp_def] using
      (continuous_apply (⟨x, hx⟩ : I)).comp continuous_snd
  · simpa [joinSpins, glue, hx, Function.comp_def] using
      ((continuous_apply x).comp (continuous_fillInside I η)).comp continuous_fst

/-- Split a configuration into its active coordinates and their exterior. -/
def splitSpins (I : Finset (Site t w)) (q : Config (Site t w) n) :
    ExteriorSpins I n × Config I n :=
  (exterior I q, I.restrict q)

theorem continuous_splitSpins (I : Finset (Site t w)) :
    Continuous (splitSpins I : Config (Site t w) n → _) :=
  (continuous_pi fun _ => continuous_apply _).prodMk
    (I.continuous_restrict (A := fun _ => Sph n))

theorem joinSpins_splitSpins (I : Finset (Site t w)) (η q : Config (Site t w) n) :
    joinSpins I η (splitSpins I q) = q := by
  funext x
  by_cases hx : x ∈ I <;> simp [joinSpins, splitSpins, exterior, glue, fillInside, hx]

private theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {k : A → B} (hk : Measurable k) {v : B → ℝ≥0∞} (hv : Measurable v) :
    (μ.withDensity (v ∘ k)).map k = (μ.map k).withDensity v := by
  ext S hS
  rw [Measure.map_apply hk hS, withDensity_apply _ (hk hS), withDensity_apply _ hS,
    setLIntegral_map hS hv hk]
  rfl

/-- Weighted Gibbs disintegration at (I=X\setminus E). -/
theorem fixing_jointLaw (hn : 0 < n) (β : ℝ) (X E : Finset (Site t w))
    (η : Config (Site t w) n) {J : Config (Site t w) n → ℝ} (hJ : Continuous J)
    (hJE : ∀ q q', Set.EqOn q q' E → J q = J q') :
    let I := X \ E
    let μ := condUpdate β X η
    let ν := screenWeightedLaw β X η J
    let m₀ := μ.map (exterior I)
    let j := fun ξ => J (fillInside I η ξ)
    ∃ κ : Kernel (ExteriorSpins I n) (Config I n), IsMarkovKernel κ ∧
      (∀ q, κ (exterior I q) = condLaw β I q) ∧
      m₀.compProd κ = μ.map (splitSpins I) ∧
      (m₀.withDensity fun ξ => ENNReal.ofReal (j ξ)).compProd κ =
        ν.map (splitSpins I ∘ fun q => glue X q η) := by
  dsimp only
  let I := X \ E
  let μ := condUpdate β X η
  let ν := screenWeightedLaw β X η J
  let j := fun ξ => J (fillInside I η ξ)
  let m₀ := μ.map (exterior I)
  have hX : IsProbabilityMeasure (condLaw β X η) := isProbabilityMeasure_condLaw hn β X η
  have hglue := (continuous_glue X η).measurable
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hglue.aemeasurable).2 hX
  obtain ⟨κ, hκ, hκe, hκμ⟩ := CondLawDisintegration.proof n t w hn β I
  have hjoint : m₀.compProd κ = μ.map (splitSpins I) :=
    hκμ μ (CondTower.proof n t w hn β I X Finset.sdiff_subset η).1
  refine ⟨κ, hκ, hκe, hjoint, ?_⟩
  have hj : Measurable (fun ξ => ENNReal.ofReal (j ξ)) :=
    (hJ.comp (continuous_fillInside I η)).measurable.ennreal_ofReal
  have hsplit := (continuous_splitSpins (n := n) I).measurable
  have hw : (fun q : Config X n => ENNReal.ofReal (J (glue X q η))) =
      (fun z : ExteriorSpins I n × Config I n => ENNReal.ofReal (j z.1)) ∘
        (splitSpins I ∘ fun q => glue X q η) := by
    funext q
    congr 1
    apply hJE
    intro x hx
    have hxi : x ∉ I := fun hxI => (Finset.mem_sdiff.mp hxI).2 hx
    change _ = fillInside I η (exterior I (glue X q η)) x
    simp [fillInside, exterior, hxi]
  rw [Measure.withDensity_compProd hj, hjoint]
  change _ = ((condLaw β X η).withDensity _).map
    (splitSpins I ∘ fun q => glue X q η)
  rw [hw]
  have hmap := map_density (condLaw β X η) (hsplit.comp hglue) (hj.comp measurable_fst)
  refine Eq.trans ?_ hmap.symm
  rw [← Measure.map_map hsplit hglue]
  rfl


end SigmaModel.ScreenFixing
