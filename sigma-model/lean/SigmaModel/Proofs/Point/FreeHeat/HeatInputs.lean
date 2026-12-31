module

public import SigmaModel.Proofs.Point.FreeHeat.Generator
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential

/-! Support transfer and the free heat calculus for PointFreeHeatApprox,
L7458–L7463 and survey §3.3. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FreeHeat

open FormCalc Bg Spectrum

noncomputable section

variable {n t w : ℕ}

theorem free_probability (hn : 0 < n) (β : ℝ) (I : Finset (Site t w)) :
    IsProbabilityMeasure (rangeFreeLaw (n := n) β I) := by
  rw [freeLaw_eq hn β I]
  apply Bg.CostSmooth.normalizedLaw_probability hn
  unfold pairPotential
  fun_prop

/-- The free normalized pair potential is smooth, so its scalar graph is closed and dense. -/
theorem free_closed (hn : 0 < n) (β : ℝ) (I : Finset (Site t w)) :
    IsClosedGraph (gradGraph (rangeFreeLaw (n := n) β I)) := by
  let U : (I → Amb n) → ℝ :=
    pairPotential β (bondCount (Subtype.val : I → Site t w)) (fun _ => 0)
  let V := Bg.CostSmooth.normalizedPotential U
  have hU := Tools.pairPotential_contDiff β (bondCount (Subtype.val : I → Site t w))
    (fun _ => (0 : Amb n))
  have hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V := hU.add contDiff_const
  rw [freeLaw_eq hn β I]
  change IsClosedGraph (gradGraph (expLaw V))
  let : IsFiniteMeasure (expLaw V) := Codifferential.finite_expLaw hV.continuous
  obtain ⟨hsingle, hdense, _⟩ := ExtGraphClosed.proof ℂ I n 0 V hV (fun _ => 1)
  refine ⟨Submodule.isClosed_topologicalClosure _, ?_, ?_⟩
  · intro d hd
    obtain ⟨T, rfl, hT⟩ := (Penalty.gradient_mem_iff _ d).mp hd
    rw [map_zero] at hT
    rw [hsingle T hT, map_zero]
  · let J : FunL2 (expLaw V) ≃ₗᵢ[ℂ] FormSp ℂ (expLaw V) 0 := Penalty.functionIso
    apply (J.toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr hdense).mono
    rintro f ⟨T, hT⟩
    exact ⟨Penalty.siteEmbedding T, (Penalty.gradient_mem_iff f _).mpr ⟨T, rfl, hT⟩⟩

/-- Local support transfers to a free region using reverse marginal domination. -/
theorem supported_free {μ : Measure (Config (Site t w) n)} (I A : Finset (Site t w))
    (hAI : A ⊆ I) {ν : Measure (Config I n)} {c : ENNReal}
    (hle : ν ≤ c • μ.map I.restrict) (f : FunL2 μ) (fI : FunL2 ν)
    (hf : RangeSupported A f) (he : f =ᵐ[μ] fun q => fI (I.restrict q)) :
    RangeSupported (Finset.univ.filter fun x : I => (x : Site t w) ∈ A) fI := by
  classical
  obtain ⟨F, hm, hF⟩ := hf
  let B := Finset.univ.filter fun x : I => (x : Site t w) ∈ A
  let j (x : A) : B := ⟨⟨x, hAI x.property⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, x.property⟩⟩
  let H (r : Config B n) := F fun x => r (j x)
  have hH : Measurable H := hm.comp (Measurable.of_eval fun x => measurable_pi_apply (j x))
  refine ⟨H, hH, ?_⟩
  apply (Measure.absolutelyContinuous_of_le_smul hle).ae_eq
  apply (ae_map_iff (Finset.measurable_restrict I).aemeasurable
    (measurableSet_eq_fun (Lp.stronglyMeasurable fI).measurable
      (hH.comp (Finset.measurable_restrict B)))).mpr
  exact he.symm.trans hF

/-- Constants are fixed under the heat of a closed scalar graph. -/
theorem heat_constant {ι : Type} [MeasurableSpace ι] {μ : Measure (Config ι n)}
    [IsFiniteMeasure μ] (hG : IsClosedGraph (gradGraph μ))
    (f : FunL2 μ) (c : ℂ) (hf : f =ᵐ[μ] fun _ => c) (τ : ℝ) :
    heat μ τ f = f := by
  let e : FunL2 μ := (memLp_const (μ := μ) (p := 2) (1 : ℂ)).toLp _
  have he := (memLp_const (μ := μ) (p := 2) (1 : ℂ)).coeFn_toLp
  have hfe : f = c • e := by
    apply Lp.ext
    filter_upwards [hf, he, Lp.coeFn_smul c e] with q hq heq hs
    rw [hq, hs]
    change c = c * e q
    rw [show e q = 1 from heq]
    simp
  rw [hfe, map_smul, (ModelHeatSemigroup.proof μ hG).2.2.2.2.2 τ e he]

/-- The empty support consists of constant functions. -/
theorem empty_supported_constant {ι : Type} {μ : Measure (Config ι n)} (f : FunL2 μ)
    (hf : RangeSupported (∅ : Finset ι) f) : ∃ c : ℂ, f =ᵐ[μ] fun _ => c := by
  obtain ⟨F, _, hF⟩ := hf
  let q₀ : Config (∅ : Finset ι) n := fun x => (Finset.notMem_empty _ x.property).elim
  refine ⟨F q₀, hF.mono fun q hq => ?_⟩
  rw [hq]
  change F ((∅ : Finset ι).restrict q) = F q₀
  rw [show (∅ : Finset ι).restrict q = q₀ from funext fun x =>
    (Finset.notMem_empty _ x.property).elim]

end

end SigmaModel.FreeHeat

