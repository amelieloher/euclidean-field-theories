module

public import SigmaModel.Proofs.Point.FreeHeat.HeatInputs
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.Proof
public import SigmaModel.Proofs.Model.Closable.Core

/-! Closed scalar gradient for arbitrary Gibbs laws in PointFreeHeatApprox,
L239–L246 and L7400. Restriction to single-site conditional laws suffices. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.FreeHeat

open FormCalc Bg Spectrum ConditionalWave

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)}
    [IsProbabilityMeasure μ]

private theorem conditional_single_valued (hn : 0 < n) (Q : Finset (Site t w))
    (η : Config (Site t w) n) :
    ∀ d : FormSp ℂ (condLaw β Q η) 1,
      WithLp.toLp 2 ((0 : FormSp ℂ (condLaw β Q η) 0), d) ∈
        extGraph ℂ (condLaw β Q η) (fun _ => 1) 0 → d = 0 := by
  let U := pairPotential β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η)
  let V := Bg.CostSmooth.normalizedPotential U
  have hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V :=
    (Tools.pairPotential_contDiff _ _ _).add contDiff_const
  have he : condLaw β Q η = expLaw V := Bg.CostSmooth.condLaw_normalizedPotential hn β Q η
  rw [he]
  exact (ExtGraphClosed.proof ℂ Q n 0 V hV (fun _ => 1)).1

private theorem component_zero_fibre (hn : 0 < n) (hμ : IsGibbsLaw β μ)
    (d : FormL2 μ) (hg : WithLp.toLp 2 ((0 : FunL2 μ), d) ∈ gradGraph μ)
    (x : Site t w) :
    ∀ᵐ η ∂μ, ∀ᵐ q ∂condLaw β {x} η, d (glue {x} q η, x) = 0 := by
  let Q : Finset (Site t w) := {x}
  have hx : x ∈ Q := by simp [Q]
  have hF := ae_glue hn Q (hμ.2 Q) (Lp.coeFn_zero ℂ 2 μ)
  have hD := GradientFibre.proof n t w hn β μ Q (hμ.2 Q) 0 d hg
  filter_upwards [hF, hD] with η hη h
  let ν := condLaw β Q η
  let f := fun q => funArr (ι := Q) (n := n) ((0 : FunL2 μ) (glue Q q η))
  let g := fun q => oneArr fun (y : Q) (i : Fin n) => d (glue Q q η, (y : Site t w)) i
  have hscalar : cls ν f = 0 := by
    apply (Penalty.functionIso (μ := ν)).symm.injective
    rw [map_zero]
    apply Lp.ext
    have hη' : (fun q => (0 : FunL2 μ) (glue Q q η)) =ᵐ[ν] (fun _ => (0 : ℂ)) := hη
    exact (scalar_rep h.1).trans (hη'.trans (Lp.coeFn_zero ℂ 2 ν).symm)
  have hd := h.2.2
  change WithLp.toLp 2 (cls ν f, cls ν g) ∈ extGraph ℂ ν (fun _ => 1) 0 at hd
  rw [hscalar] at hd
  have hd0 := conditional_single_valued hn Q η _ hd
  have hrep := form_rep (A := fun q y => d (glue Q q η, (y : Site t w))) h.2.1
  change Penalty.siteEmbedding (cls ν g) =ᵐ[ν.prod Measure.count] _ at hrep
  rw [hd0, map_zero] at hrep
  have hzero := Measure.ae_ae_of_ae_prod ((Lp.coeFn_zero _ 2 _).symm.trans hrep)
  filter_upwards [hzero] with q hq
  exact (Measure.ae_count_iff.mp hq ⟨x, hx⟩).symm

private theorem component_zero (hn : 0 < n) (hμ : IsGibbsLaw β μ)
    (d : FormL2 μ) (hg : WithLp.toLp 2 ((0 : FunL2 μ), d) ∈ gradGraph μ)
    (x : Site t w) : ∀ᵐ q ∂μ, d (q, x) = 0 := by
  obtain ⟨K, _, hKe⟩ := CondUpdateKernel.proof n t w hn β {x}
  have hK : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hKe] using hμ.2 {x}
  let P (q : Config (Site t w) n) : Prop := d (q, x) = 0
  change ∀ᵐ q ∂μ, P q
  rw [← hK]
  have hm : MeasurableSet {q | P q} :=
    measurableSet_eq_fun ((Lp.stronglyMeasurable d).measurable.comp
      (measurable_id.prodMk measurable_const)) measurable_const
  apply Measure.ae_comp_of_ae_ae hm
  filter_upwards [component_zero_fibre hn hμ d hg x] with η hη
  rw [hKe, condUpdate]
  exact (ae_map_iff (continuous_glue {x} η).measurable.aemeasurable hm).mpr hη

/-- The full gradient of any probability Gibbs law is a closed, single-valued
operator with dense domain. -/
theorem gibbs_closed (hn : 0 < n) (hμ : IsGibbsLaw β μ) :
    IsClosedGraph (gradGraph μ) := by
  refine ⟨Submodule.isClosed_topologicalClosure _, ?_, ModelClosable.dense_domain μ⟩
  intro d hg
  have ha := ae_all_iff.mpr (component_zero hn hμ d hg)
  have hb := (Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := (Measure.count : Measure (Site t w)))).ae ha
  apply Lp.ext
  have hc : (d : Config (Site t w) n × Site t w → EuclideanSpace ℂ (Fin n)) =ᵐ[
      μ.prod Measure.count] 0 := hb.mono fun z hz => hz z.2
  exact hc.trans (Lp.coeFn_zero _ _ _).symm

end SigmaModel.FreeHeat
