module

public import Phi44.Statements.S1314.DynLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Stationary-initialized torus solutions for the infinite-volume comparison

A white noise on the lattice provides a white noise on a torus by choosing
one lattice representative per torus site. An independent Gibbs initial
field is supplied by the second coordinate of a product probability space.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs

private def torusRepresentatives (L : ℕ) : TorusSite L → Site :=
  fun x k => (x k).val

private theorem toTorusSite_representative (L : ℕ) [NeZero L] (x : TorusSite L) :
    toTorusSite L (torusRepresentatives L x) = x := by
  funext k
  simp [toTorusSite, torusRepresentatives]

private theorem map_count_representatives (L : ℕ) [NeZero L] :
    (Measure.count.restrict (Set.range (torusRepresentatives L))).map (toTorusSite L) =
      Measure.count := by
  apply Measure.ext_of_singleton
  intro x
  have hm : Measurable (toTorusSite L) := measurable_of_countable _
  rw [Measure.map_apply hm (MeasurableSet.singleton x),
    Measure.restrict_apply (hm (MeasurableSet.singleton x))]
  have hs : toTorusSite L ⁻¹' {x} ∩ Set.range (torusRepresentatives L) =
      {torusRepresentatives L x} := by
    ext y
    constructor
    · rintro ⟨hy, ⟨k, rfl⟩⟩
      change toTorusSite L (torusRepresentatives L k) = x at hy
      rw [toTorusSite_representative] at hy
      subst k
      rfl
    · intro hy
      obtain rfl : y = torusRepresentatives L x := hy
      exact ⟨toTorusSite_representative L x, ⟨x, rfl⟩⟩
  rw [hs, Measure.count_singleton, Measure.count_singleton]

private def torusTestSupport (L : ℕ) : Set (ℝ × Site) :=
  Set.univ ×ˢ Set.range (torusRepresentatives L)

private theorem measurableSet_torusTestSupport (L : ℕ) : MeasurableSet (torusTestSupport L) :=
  MeasurableSet.univ.prod (Set.to_countable _).measurableSet

private theorem measurePreserving_torusProjection (L : ℕ) [NeZero L] :
    MeasurePreserving (Prod.map id (toTorusSite L))
      (latticeNoiseIntensity.restrict (torusTestSupport L)) (torusNoiseIntensity L) := by
  have hm : Measurable (toTorusSite L) := measurable_of_countable _
  refine ⟨measurable_id.prodMap hm, ?_⟩
  rw [latticeNoiseIntensity, torusTestSupport, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, map_count_representatives]
  rfl

private noncomputable def liftTorusTest (L : ℕ) (h : ℝ × TorusSite L → ℝ) : ℝ × Site → ℝ :=
  (torusTestSupport L).indicator (h ∘ Prod.map id (toTorusSite L))

private theorem memLp_liftTorusTest (L : ℕ) [NeZero L] {h : ℝ × TorusSite L → ℝ}
    (hh : MemLp h 2 (torusNoiseIntensity L)) :
    MemLp (liftTorusTest L h) 2 latticeNoiseIntensity :=
  (memLp_indicator_iff_restrict (measurableSet_torusTestSupport L)).mpr
    (hh.comp_measurePreserving (measurePreserving_torusProjection L))

private theorem integral_sq_liftTorusTest (L : ℕ) [NeZero L] {h : ℝ × TorusSite L → ℝ}
    (hh : MemLp h 2 (torusNoiseIntensity L)) :
    (∫ t, liftTorusTest L h t ^ 2 ∂latticeNoiseIntensity) =
      ∫ t, h t ^ 2 ∂torusNoiseIntensity L := by
  have heq : (fun t => liftTorusTest L h t ^ 2) =
      (torusTestSupport L).indicator ((fun t => h t ^ 2) ∘ Prod.map id (toTorusSite L)) := by
    funext t
    by_cases ht : t ∈ torusTestSupport L <;> simp [liftTorusTest, ht]
  rw [heq, integral_indicator (measurableSet_torusTestSupport L)]
  have hm := measurePreserving_torusProjection L
  have hsq : AEMeasurable (fun t => h t ^ 2) (torusNoiseIntensity L) :=
    hh.aemeasurable.pow_const 2
  rw [← hm.map_eq] at hsq
  simpa only [hm.map_eq, Function.comp_apply] using
    (integral_map hm.measurable.aemeasurable hsq.aestronglyMeasurable).symm

/-- Every lattice white noise induces torus white noise by testing on one
representative of each torus site. -/
theorem exists_torus_whiteNoise {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} (hξ : IsWhiteNoise latticeNoiseIntensity ξ P)
    (L : ℕ) [NeZero L] :
    ∃ ξL, IsWhiteNoise (torusNoiseIntensity L) ξL P := by
  refine ⟨fun h => ξ (liftTorusTest L h), ⟨?_, ?_⟩⟩
  · intro h hh
    simpa only [integral_sq_liftTorusTest L hh] using hξ.hasLaw _ (memLp_liftTorusTest L hh)
  · intro a h k hh hk
    have hl : liftTorusTest L (a • h + k) = a • liftTorusTest L h + liftTorusTest L k := by
      funext t
      by_cases ht : t ∈ torusTestSupport L <;> simp [liftTorusTest, ht]
    rw [hl]
    exact hξ.linear _ _ _ (memLp_liftTorusTest L hh) (memLp_liftTorusTest L hk)

/-- The normalized torus Gibbs measure is a probability measure for positive coupling. -/
theorem analytic_torusGibbs_probability (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g) :
    IsProbabilityMeasure (torusGibbs L mass g) := by
  apply isProbabilityMeasure_tilted
  let c := (1 - mass / 2) ^ 2 / g
  let f (z : ℝ) := Real.exp (c - z ^ 2)
  have hf : Integrable f := by
    simpa only [f, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  have hprod : Integrable (fun s : TorusField L => ∏ i, f (s i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ => f) (fun _ => hf)
  apply hprod.mono'
  · unfold gibbsEnergy torusGrad
    fun_prop
  · filter_upwards [] with s
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [gibbsEnergy, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hq : 0 ≤ g / 4 * (s i ^ 2 - 2 * (1 - mass / 2) / g) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hgrad : 0 ≤ ∑ j, torusGrad L s i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hquart : -mass / 2 * s i ^ 2 - g / 4 * s i ^ 4 ≤ c - s i ^ 2 := by
      dsimp [c]
      field_simp [hg.ne'] at hq ⊢
      nlinarith only [hq]
    nlinarith only [hquart, hgrad]

/-- Supply the torus solutions in the first conclusion of
`InfiniteVolume.partLimits.Stmt` using a product with the Gibbs law. -/
theorem exists_torus_solution_from_lattice_noise
    (hExists : TorusLangevinExists.Stmt) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : (ℝ × Site → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) (L : ℕ) [NeZero L]
    (mass g : ℝ) (hg : 0 < g) :
    ∃ ξL φL, IsTorusLangevinSolution L mass g (torusGibbs L mass g) ξL φL
      (P.prod (torusGibbs L mass g)) := by
  let μ := torusGibbs L mass g
  have : IsProbabilityMeasure μ := analytic_torusGibbs_probability L mass g hg
  obtain ⟨η, hη⟩ := exists_torus_whiteNoise hξ L
  classical
  let ηm (h : ℝ × TorusSite L → ℝ) : Ω → ℝ :=
    if hh : MemLp h 2 (torusNoiseIntensity L) then (hη.hasLaw h hh).aemeasurable.mk (η h)
    else 0
  have hmEq (h : ℝ × TorusSite L → ℝ) (hh : MemLp h 2 (torusNoiseIntensity L)) :
      ηm h =ᵐ[P] η h := by
    simpa only [ηm, dite_eq_left hh] using (hη.hasLaw h hh).aemeasurable.ae_eq_mk.symm
  have hmMeas (h : ℝ × TorusSite L → ℝ) (hh : MemLp h 2 (torusNoiseIntensity L)) :
      Measurable (ηm h) := by
    simpa only [ηm, dite_eq_left hh] using (hη.hasLaw h hh).aemeasurable.measurable_mk
  have hηm : IsWhiteNoise (torusNoiseIntensity L) ηm P := by
    constructor
    · intro h hh
      exact (hη.hasLaw h hh).congr (hmEq h hh)
    · intro a h k hh hk
      filter_upwards [hmEq _ ((hh.const_smul a).add hk), hmEq h hh, hmEq k hk,
        hη.linear a h k hh hk] with ω hl heh hek hlin
      show ηm (a • h + k) ω = a * ηm h ω + ηm k ω
      rw [hl, heh, hek]
      exact hlin
  let ηL (h : ℝ × TorusSite L → ℝ) (ω : Ω × TorusField L) := ηm h ω.1
  have hηL : IsWhiteNoise (torusNoiseIntensity L) ηL (P.prod μ) := by
    constructor
    · intro h hh
      exact (hηm.hasLaw h hh).comp (measurePreserving_fst (μ := P) (ν := μ)).hasLaw
    · intro a h k hh hk
      exact (measurePreserving_fst (μ := P) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
        (hηm.linear a h k hh hk)
  have hmeas : Measurable (noiseLpCoordinates (torusNoiseIntensity L) ηm) :=
    Measurable.of_eval fun h => hmMeas h.1 h.2
  have hindep : IndepFun Prod.snd (noiseLpCoordinates (torusNoiseIntensity L) ηL) (P.prod μ) :=
    (indepFun_prod (X := noiseLpCoordinates (torusNoiseIntensity L) ηm) (Y := id)
      hmeas measurable_id).symm
  obtain ⟨φL, _, hφ⟩ := hExists L mass g hg _ (P.prod μ) ηL Prod.snd μ hηL
    (measurePreserving_snd (μ := P) (ν := μ)).hasLaw hindep
  exact ⟨ηL, φL, hφ⟩

end Phi44.Proofs
