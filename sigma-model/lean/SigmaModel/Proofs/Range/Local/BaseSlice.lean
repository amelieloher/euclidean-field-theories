module

public import SigmaModel.Proofs.Range.Local.Wedge
public import SigmaModel.Proofs.Point.WaveLayer.WeightedFibre
public import SigmaModel.Proofs.Point.WaveLocal.GibbsAE
public import SigmaModel.Proofs.Point.DifferenceGraph.Marginal
public import SigmaModel.Proofs.Bg.Forms.Smoothing.Measure
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.FormCalc.Restrict.Potential
public import SigmaModel.Proofs.Bg.Forms.Core.Proof
import all SigmaModel.Proofs.Bg.Forms.Core.Proof

/-!
# One exterior configuration for all partial gradients (P2:L6526–L6535)

Let `f` be a function of the spins of `J`, with the partial gradient `d` in the spins of `S`. The
conditional laws given the spins off `J` have comparable densities, and the closed gradient of a
conditional law is single-valued. Hence the components of `d` in `J` are functions of the spins of `J`,
and they are given by the slice of `d` at almost every exterior configuration.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.RangeLocal

open Bg FormCalc FormCalc.Restrict DifferenceGraph Bg.FormSmoothing

variable {n t w : ℕ}

theorem conditional_comparable (hn : 0 < n) (β : ℝ) (J : Finset (Site t w)) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ η η' : Config (Site t w) n, condLaw β J η ≤ c • condLaw β J η' := by
  obtain ⟨c, hc, h⟩ := conditional_domination (n := n) hn β J
  refine ⟨c * c, ENNReal.mul_ne_top hc hc, fun η η' => (h η).1.trans ?_⟩
  rw [mul_smul]
  gcongr
  exact (h η').2

theorem marginal_comparable (hn : 0 < n) {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (hμ : IsGibbsLaw β μ) (J : Finset (Site t w)) (η : Config (Site t w) n) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ.map J.restrict ≤ c • condLaw β J η := by
  obtain ⟨c, hc, h, -⟩ := marginal_domination hn β μ hμ J
  obtain ⟨c', hc', h'⟩ := conditional_domination (n := n) hn β J
  refine ⟨c * c', ENNReal.mul_ne_top hc hc', h.trans ?_⟩
  rw [mul_smul]
  gcongr
  exact (h' η).2

theorem arr_injective {ι : Type} [Fintype ι] {p : ℕ} {A B : Idx ι n p → ℂ} (h : arr A = arr B) : A = B := by
  funext I
  have h1 := norm_entry_sub_le A B I
  rw [h, sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- The closed gradient of a function is the same for two exterior configurations. -/
private theorem gradient_unique (hn : 0 < n) (β : ℝ) (J : Finset (Site t w)) (η η' : Config (Site t w) n)
    (s : J → ℝ) {f : Config J n → Idx J n 0 → ℂ} {D D' : Config J n → Idx J n 1 → ℂ}
    {V : FormSp ℂ (condLaw β J η) 0} {T : FormSp ℂ (condLaw β J η) 1}
    {V' : FormSp ℂ (condLaw β J η') 0} {T' : FormSp ℂ (condLaw β J η') 1}
    (hV : IsClass V f) (hT : IsClass T D) (hG : WithLp.toLp 2 (V, T) ∈ extGraph ℂ (condLaw β J η) s 0)
    (hV' : IsClass V' f) (hT' : IsClass T' D')
    (hG' : WithLp.toLp 2 (V', T') ∈ extGraph ℂ (condLaw β J η') s 0) :
    D =ᵐ[condLaw β J η] D' := by
  obtain ⟨c, hc, hcmp⟩ := conditional_comparable (n := n) hn β J
  have hle := hcmp η η'
  have hac := Measure.absolutelyContinuous_of_le_smul hle
  have h1 := reclass_graph hc hle s hG'
  have h2 : reclass hc hle V' = V :=
    eq_of_isClass (W := f) ((reclass_ae hc hle V').trans (hac.ae_eq hV')) hV
  have h3 : IsClass (reclass hc hle T') D' := (reclass_ae hc hle T').trans (hac.ae_eq hT')
  rw [h2] at h1
  have h4 : T = reclass hc hle T' := by
    obtain ⟨e, he⟩ := condLaw_potential hn β J η
    have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => bondPotential β J η u + e) :=
      (bondPotential_smooth β J η).add contDiff_const
    generalize reclass hc hle T' = R at h1
    clear h2 h3 hac hle
    generalize condLaw β J η = ν at *
    subst he
    exact graph_output_eq (ExtGraphClosed.proof ℂ J n 0 _ hU s).1 hG h1
  filter_upwards [hT, h3] with q hq hq'
  exact arr_injective (hq.symm.trans (by rw [h4]; exact hq'))

open Classical in
/-- Finitely many functions `g_s` of the spins of `J` with partial gradients `d_s`. For almost every
exterior configuration `η`, the slices of `d_s` at `η` are the closed gradients of `g_s` in the
conditional law, and they give the components of `d_s` in `J` at almost every configuration. -/
theorem ae_base_slice (hn : 0 < n) {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
    (J : Finset (Site t w)) (hμ : μ.bind (condUpdate β J) = μ) (S : Set (Site t w)) (f : FunL2 μ)
    (d : FormL2 μ) (g : Config J n → ℂ) (hfg : f =ᵐ[μ] fun q => g (J.restrict q))
    (hfd : WithLp.toLp 2 (f, d) ∈ partialGraph μ S) :
    ∀ᵐ η ∂μ, let D := fun q => oneArr fun (z : J) (j : Fin n) => d (glue J q η, (z : Site t w)) j
      (∃ (V : FormSp ℂ (condLaw β J η) 0) (T : FormSp ℂ (condLaw β J η) 1),
        IsClass V (fun q => funArr (g q)) ∧ IsClass T D ∧
        WithLp.toLp 2 (V, T) ∈ extGraph ℂ (condLaw β J η) (fun x => if x.val ∈ S then 1 else 0) 0) ∧
      ∀ᵐ q ∂μ, ∀ (z : J) (j : Fin n), d (q, (z : Site t w)) j = D (J.restrict q) fun _ => (z, j) := by
  have hrestrict (η : Config (Site t w) n) (q : Config J n) : J.restrict (glue J q η) = q := by
    funext x
    exact glue_of_mem q η x.property
  have h1 : ∀ᵐ η ∂μ, ∃ (V : FormSp ℂ (condLaw β J η) 0) (T : FormSp ℂ (condLaw β J η) 1),
      IsClass V (fun q => funArr (g q)) ∧
      IsClass T (fun q => oneArr fun (z : J) (j : Fin n) => d (glue J q η, (z : Site t w)) j) ∧
      WithLp.toLp 2 (V, T) ∈ extGraph ℂ (condLaw β J η) (fun x => if x.val ∈ S then 1 else 0) 0 := by
    filter_upwards [WaveLayer.partial_fibre hn β J hμ S f d hfd,
      ConditionalWave.ae_glue hn J hμ hfg] with η hη hg
    refine ⟨_, _, ?_, hη.2.1, hη.2.2⟩
    refine hη.1.trans (hg.mono fun q hq => ?_)
    rw [hrestrict] at hq
    simp only [hq]
  filter_upwards [h1] with η hη
  refine ⟨hη, ?_⟩
  obtain ⟨V, T, hV, hT, hG⟩ := hη
  have hd (z : J) (j : Fin n) : Measurable fun q : Config (Site t w) n => d (q, (z : Site t w)) j :=
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp
      ((Lp.stronglyMeasurable d).measurable.comp (measurable_id.prodMk measurable_const)))
  refine gibbs_ae_of_resample hn J hμ ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun z => MeasurableSet.iInter fun j => ?_
    refine measurableSet_eq_fun (hd z j) ?_
    exact (hd z j).comp ((continuous_glue J η).measurable.comp J.measurable_restrict)
  · filter_upwards [h1] with η' hη'
    obtain ⟨V', T', hV', hT', hG'⟩ := hη'
    filter_upwards [gradient_unique hn β J η' η _ hV' hT' hG' hV hT hG] with q hq z j
    rw [hrestrict]
    exact congrFun hq fun _ => (z, j)

end SigmaModel.RangeLocal
