module

public import SigmaModel.Proofs.Point.HeatPlane.Weighted
public import SigmaModel.Proofs.Point.OffSupport.OffSupport
public import SigmaModel.Proofs.FormCalc.Partial.Fibre
public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances

/-! RangeHeatPlane (L7452, L7490–L7491): the conditional weighted bound in the ambient law. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.HeatPlane

open Bg FormCalc

local instance {t w n : ℕ} (μ : Measure (Config (Site t w) n)) (S : Set (Site t w)) :
    CompleteSpace (partialGraph μ S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable {n t w : ℕ} {β : ℝ}
  {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

private theorem supported_fibre (A I : Finset (Site t w)) (hAI : A ⊆ I)
    (F : Config A n → ℂ) (hF : Measurable F) (η : Config (Site t w) n)
    (fI : FunL2 (condLaw β I η))
    (hfI : fI =ᵐ[condLaw β I η] fun q => F (A.restrict (glue I q η))) :
    RangeSupported (Finset.univ.filter fun x : I => (x : Site t w) ∈ A) fI := by
  classical
  let S := Finset.univ.filter fun x : I => (x : Site t w) ∈ A
  let e : A → S := fun a => ⟨⟨a, hAI a.property⟩, by simp [S]⟩
  refine ⟨fun q => F (fun a => q (e a)), hF.comp (Measurable.of_eval fun _ =>
    measurable_pi_apply _), ?_⟩
  filter_upwards [hfI] with q hq
  rw [hq]
  congr 1
  funext a
  exact glue_of_mem q η (hAI a.property)

private theorem fibre_bound {C : ℝ}
    (hOff : ∀ (n t w : ℕ), 3 ≤ n →
      (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
      ∀ (β : ℝ), 0 < β → ∀ (P A : Finset (Site t w)), A ⊆ P →
      ∀ (g : P → Amb n) (c : ℝ),
      let μ := expLaw (fun u => pairPotential β (bondCount (Subtype.val : P → Site t w)) g u + c)
      ∀ (α τ : ℝ), 0 ≤ α → 0 < τ → ∀ (f : FunL2 μ) (d : FormL2 μ),
        RangeSupported (Finset.univ.filter fun x : P => (x : Site t w) ∈ A) f →
        WithLp.toLp 2 (heat μ τ f, d) ∈ gradGraph μ →
        let K := C * β * (Real.exp α - 1) ^ 2
        rangeWeightedNorm (fun x : P => rangeWeight A α x - 1) d ^ 2 ≤
          ENNReal.ofReal (K * Real.exp (K * τ) * ‖f‖ ^ 2))
    (hn : 3 ≤ n) (ht : t = 0 ∨ 3 ≤ t) (hw : w = 0 ∨ 3 ≤ w) (hβ : 0 < β)
    (A I : Finset (Site t w)) (hAI : A ⊆ I) (α τ : ℝ) (hα : 0 ≤ α) (hτ : 0 < τ)
    (η : Config (Site t w) n) (fI : FunL2 (condLaw β I η))
    (dI : FormL2 (condLaw β I η))
    (hf : RangeSupported (Finset.univ.filter fun x : I => (x : Site t w) ∈ A) fI)
    (hd : WithLp.toLp 2 (heat (condLaw β I η) τ fI, dI) ∈ gradGraph (condLaw β I η)) :
    let K := C * β * (Real.exp α - 1) ^ 2
    rangeWeightedNorm (fun x : I => rangeWeight A α x - 1) dI ^ 2 ≤
      ENNReal.ofReal (K * Real.exp (K * τ) * ‖fI‖ ^ 2) := by
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w (by omega) β).1 I η
  have he : condLaw β I η = expLaw (fun u =>
      pairPotential β (bondCount (Subtype.val : I → Site t w)) (exteriorField I η) u + c) := by
    simpa [withDensity_one] using hc (fun _ => 0) continuous_const
  revert fI dI
  rw [he]
  exact hOff n t w hn ht hw β hβ I A hAI (exteriorField I η) c α τ hα hτ

omit [IsProbabilityMeasure μ] in
private theorem fibre_energy_eq (hn : 0 < n) (I : Finset (Site t w)) (η : Config (Site t w) n)
    (wgt : Site t w → ℝ) (d : FormL2 μ) (dI : FormL2 (condLaw β I η))
    (hdI : dI =ᵐ[(condLaw β I η).prod Measure.count]
      fun a => d (glue I a.1 η, (a.2 : Site t w))) :
    rangeWeightedNorm (wgt ∘ Subtype.val) dI ^ 2 =
      ∫⁻ q, ∑ x : I, ENNReal.ofReal (‖wgt x • d (glue I q η, x)‖ ^ 2)
        ∂condLaw β I η := by
  let ν := condLaw β I η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β I η
  rw [weighted_sq_sum, tsum_fintype, lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    apply lintegral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hdI] with q hq
    rw [Measure.ae_count_iff.mp hq x]
    rfl
  · intro x _
    exact (((Lp.stronglyMeasurable d).measurable.comp
      ((continuous_glue I η).measurable.prodMk measurable_const)).const_smul (wgt x)).norm
      |>.pow_const 2 |>.ennreal_ofReal

private theorem integrate_bound (hn : 0 < n) (hμ : IsGibbsLaw β μ)
    (I : Finset (Site t w)) (wgt : Site t w → ℝ) (f : FunL2 μ) (d : FormL2 μ)
    (hd : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ I → d z = 0) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ η ∂μ, let ν := condLaw β I η
      ∃ (fI : FunL2 ν) (dI : FormL2 ν),
        (fI =ᵐ[ν] fun q => f (glue I q η)) ∧
        (dI =ᵐ[ν.prod Measure.count] fun a => d (glue I a.1 η, (a.2 : Site t w))) ∧
        rangeWeightedNorm (wgt ∘ Subtype.val) dI ^ 2 ≤ ENNReal.ofReal (M * ‖fI‖ ^ 2)) :
    rangeWeightedNorm wgt d ^ 2 ≤ ENNReal.ofReal (M * ‖f‖ ^ 2) := by
  let E (q : Config (Site t w) n) :=
    ∑ x : I, ENNReal.ofReal (‖wgt x • d (q, x)‖ ^ 2)
  let F (q : Config (Site t w) n) := ENNReal.ofReal (‖f q‖ ^ 2)
  have hE : Measurable E := by
    apply Finset.measurable_sum
    intro x _
    exact (((Lp.stronglyMeasurable d).measurable.comp
      (measurable_id.prodMk measurable_const)).const_smul (wgt x)).norm.pow_const 2
      |>.ennreal_ofReal
  have hF : Measurable F := (Lp.stronglyMeasurable f).measurable.norm.pow_const 2
    |>.ennreal_ofReal
  rw [weighted_sq_region I wgt d hd, ← CostAdjoint.lintegral_cond I hn (hμ.2 I) E hE,
    ENNReal.ofReal_mul hM, ConditionalWave.lp_lintegral_sq f,
    ← CostAdjoint.lintegral_cond I hn (hμ.2 I) F hF]
  rw [← lintegral_const_mul _ (by
    obtain ⟨κ, _, hk⟩ := CondUpdateKernel.proof n t w hn β I
    have he (η : Config (Site t w) n) :
        (∫⁻ q, F (glue I q η) ∂condLaw β I η) = ∫⁻ q, F q ∂κ η := by
      rw [hk, condUpdate, lintegral_map hF (continuous_glue I η).measurable]
    simp_rw [he]
    exact hF.lintegral_kernel)]
  apply lintegral_mono_ae
  filter_upwards [hbound] with η hη
  obtain ⟨fI, dI, hfI, hdI, hb⟩ := hη
  rw [fibre_energy_eq hn I η wgt d dI hdI, ENNReal.ofReal_mul hM,
    ConditionalWave.lp_lintegral_sq fI] at hb
  rw [lintegral_congr_ae (hfI.mono fun q hq =>
    congrArg (fun v : ℂ => ENNReal.ofReal (‖v‖ ^ 2)) hq)] at hb
  exact hb

/-- The finite conditional off-support estimate integrated in the Gibbs law. -/
theorem conditional_bound (hCond : RangeConditionalHeat.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n t w : ℕ), 3 ≤ n →
      (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
      ∀ (β : ℝ), 0 < β →
      ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ], IsGibbsLaw β μ →
      ∀ (A I : Finset (Site t w)), A ⊆ I →
      ∀ (α τ : ℝ), 0 ≤ α → 0 < τ → ∀ (f : FunL2 μ) (d : FormL2 μ),
      RangeSupported A f →
      WithLp.toLp 2 (graphHeat (partialGraph μ (I : Set _)) τ f, d) ∈
        partialGraph μ (I : Set _) →
      let K := C * β * (Real.exp α - 1) ^ 2
      rangeWeightedNorm (fun x => rangeWeight A α x - 1) d ^ 2 ≤
        ENNReal.ofReal (K * Real.exp (K * τ) * ‖f‖ ^ 2) := by
  obtain ⟨C, hC, hOff⟩ := RangeHeatOffSupport.proof
  refine ⟨C, hC, ?_⟩
  intro n t w hn ht hw β hβ μ _ hμ A I hAI α τ hα hτ f d hf hd K
  let G := partialGraph μ (I : Set (Site t w))
  obtain ⟨d', hd', hfib⟩ := hCond n t w hn β τ hβ hτ μ hμ I f
  have hG := ((PartialGraphClosed.proof n t w (by omega) β μ hμ).2 (I : Set _)).1
  have hdiff : WithLp.toLp 2 ((0 : FunL2 μ), d - d') ∈ G := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using G.sub_mem hd hd'
  have hdd' : d = d' := sub_eq_zero.mp (hG.single_valued _ hdiff)
  subst d'
  have hM : 0 ≤ K * Real.exp (K * τ) := by dsimp [K]; positivity
  apply integrate_bound (by omega) hμ I (fun x => rangeWeight A α x - 1) f d
    (PartialGraphClosed.supported _ _ hd) _ hM
  obtain ⟨F, hF, hfF⟩ := hf
  filter_upwards [hfib, ConditionalWave.ae_glue (by omega) I (hμ.2 I) hfF]
    with η hη hFη
  obtain ⟨fI, dI, hfI, _, hdI, hgraph⟩ := hη
  refine ⟨fI, dI, hfI, hdI, ?_⟩
  have hs := supported_fibre A I hAI F hF η fI (hfI.trans hFη)
  exact fibre_bound hOff hn ht hw hβ A I hAI α τ hα hτ η fI dI hs hgraph

end SigmaModel.HeatPlane
