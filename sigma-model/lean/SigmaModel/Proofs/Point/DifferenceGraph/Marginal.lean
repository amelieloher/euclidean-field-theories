module

public import SigmaModel.Proofs.Bg.Laws.Tower.Disintegration
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-! Finite Gibbs marginals for RangeDifferenceGraph (L7400, L7429–L7431).
The comparison constants may depend on the finite set and the temperature. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

namespace DifferenceGraph

private theorem normalize_compare {α : Type*} [MeasurableSpace α]
    {ν ρ : Measure α} [IsProbabilityMeasure ρ] {c : ℝ≥0∞}
    (hc : c ≠ 0) (ht : c ≠ ∞) (h₁ : ν ≤ c • ρ) (h₂ : ρ ≤ c • ν) :
    normalize ν ≤ c ^ 2 • ρ ∧ ρ ≤ c ^ 2 • normalize ν := by
  have hmass : ν Set.univ ≤ c := by simpa using h₁ Set.univ
  have hmass' : c⁻¹ ≤ ν Set.univ := by
    have h := h₂ Set.univ
    rw [measure_univ, Measure.smul_apply, smul_eq_mul] at h
    calc
      c⁻¹ = c⁻¹ * 1 := by simp
      _ ≤ c⁻¹ * (c * ν Set.univ) := mul_le_mul' le_rfl h
      _ = ν Set.univ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc ht, one_mul]
  have hn : ν Set.univ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp [ht]) hmass')
  have hnt : ν Set.univ ≠ ∞ := ne_top_of_le_ne_top ht hmass
  constructor
  · intro s
    have hi : (ν Set.univ)⁻¹ ≤ c := by simpa using ENNReal.inv_le_inv.mpr hmass'
    calc
      normalize ν s = (ν Set.univ)⁻¹ * ν s := rfl
      _ ≤ c * (c * ρ s) := mul_le_mul' hi (h₁ s)
      _ = (c ^ 2 • ρ) s := by rw [Measure.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  · intro s
    calc
      ρ s ≤ c * ν s := h₂ s
      _ = c * (ν Set.univ * normalize ν s) := by
        rw [normalize, Measure.smul_apply, smul_eq_mul,
          ← mul_assoc (ν Set.univ), ENNReal.mul_inv_cancel hn hnt, one_mul]
      _ ≤ c * (c * normalize ν s) := mul_le_mul' le_rfl (mul_le_mul' hmass le_rfl)
      _ = (c ^ 2 • normalize ν) s := by
        rw [Measure.smul_apply, smul_eq_mul, pow_two, mul_assoc]

/-- The Gibbs conditional laws on a finite set have uniform two-sided domination
by product area. -/
theorem conditional_domination {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ η : Config (Site t w) n,
      condLaw β Q η ≤ c • productUnif Q n ∧
      productUnif Q n ≤ c • condLaw β Q η := by
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif Q n) := by unfold productUnif; infer_instance
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_energyOn (n := n) β Q).continuousOn
  let c := ENNReal.ofReal (Real.exp B)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos B)).ne'
  have ht : c ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨c ^ 2, ENNReal.pow_ne_top ht, fun η => ?_⟩
  let ρ := productUnif Q n
  let f (q : Config Q n) := ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η)))
  have hf : Measurable f :=
    (Real.continuous_exp.comp ((continuous_energyOn β Q).comp
      (continuous_glue Q η)).neg).measurable.ennreal_ofReal
  have hb (q : Config Q n) := abs_le.mp (by
    simpa only [Real.norm_eq_abs] using hB (glue Q q η) (Set.mem_univ _) :
      |energyOn β Q (glue Q q η)| ≤ B)
  change normalize (ρ.withDensity f) ≤ c ^ 2 • ρ ∧
    ρ ≤ c ^ 2 • normalize (ρ.withDensity f)
  apply normalize_compare hc ht
  · rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun q =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [(hb q).1])))
  · rw [← withDensity_smul _ hf]
    conv_lhs => rw [← withDensity_one (μ := ρ)]
    apply withDensity_mono
    refine .of_forall fun q => ?_
    change 1 ≤ c * f q
    change 1 ≤ ENNReal.ofReal (Real.exp B) *
      ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η)))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [← ENNReal.ofReal_one, ← Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [(hb q).2]))

/-- The marginal of any finite set of a Gibbs law is equivalent to product area,
with finite domination constants in both directions. -/
theorem marginal_domination {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] (hμ : Bg.IsGibbsLaw β μ)
    (Q : Finset (Site t w)) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      μ.map Q.restrict ≤ c • productUnif Q n ∧
      productUnif Q n ≤ c • μ.map Q.restrict := by
  obtain ⟨c, ht, hcomp⟩ := conditional_domination hn β Q
  obtain ⟨κ, hκ, he, hj⟩ := Bg.CondLawDisintegration.proof n t w hn β Q
  have hx : Measurable (Bg.exterior Q : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)
  have hr : Measurable (Q.restrict : Config (Site t w) n → Config Q n) :=
    Finset.measurable_restrict Q
  have heval (s : Set (Config Q n)) (hs : MeasurableSet s) :
      μ.map Q.restrict s = ∫⁻ q, condLaw β Q q s ∂μ := by
    have h := congrArg (fun M : Measure
      (Config {x : Site t w // x ∉ Q} n × Config Q n) => M (Set.univ ×ˢ s))
      (hj μ (hμ.2 Q))
    rw [Measure.compProd_apply_prod MeasurableSet.univ hs, Measure.restrict_univ,
      lintegral_map (κ.measurable_coe hs) hx,
      Measure.map_apply (hx.prodMk hr) (MeasurableSet.univ.prod hs)] at h
    simpa only [he, Set.mk_preimage_prod, Set.preimage_univ, Set.univ_inter,
      Measure.map_apply hr hs] using h.symm
  refine ⟨c, ht, ?_, ?_⟩
  · apply Measure.le_iff.mpr
    intro s hs
    rw [heval s hs]
    calc
      _ ≤ ∫⁻ _q, (c • productUnif Q n) s ∂μ :=
        lintegral_mono fun q => (hcomp q).1 s
      _ = _ := by simp
  · apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul, heval s hs, ← lintegral_const_mul'']
    calc
      productUnif Q n s = ∫⁻ _q, productUnif Q n s ∂μ := by simp
      _ ≤ _ := lintegral_mono fun q => (hcomp q).2 s
    exact ((κ.measurable_coe hs).comp hx).aemeasurable.congr
      (ae_of_all _ fun q => congrArg (fun m : Measure (Config Q n) => m s) (he q))

end DifferenceGraph

end SigmaModel

