module

public import SigmaModel.Statements.Point.RangeHeat
public import SigmaModel.Proofs.Point.ConditionalHeat.GraphHeat
public import SigmaModel.Proofs.Point.ConditionalWave.ConditionalWave
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives

/-!
# RangeConditionalHeat (L7458–L7463, L7490)
The continuous spectral heat multiplier restricts to the conditional fibre,
and the partial graph restricts its gradient.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace SigmaModel

open Bg Spectrum FormCalc ConditionalWave ConditionalHeat

attribute [local instance] ConditionalWave.partial_complete

private theorem conditional_heat
    (hPF : PartialFibre.Stmt) (hPC : PartialGraphClosed.Stmt) :
    RangeConditionalHeat.Stmt := by
  intro n t w hn β τ hβ hτ μ _ hμ Q f
  dsimp only
  have hn' : 0 < n := by omega
  let G := partialGraph μ (Q : Set (Site t w))
  have hG : IsClosedGraph G := ((hPC n t w hn' β μ hμ).2 _).1
  obtain ⟨P, hP⟩ := SpectrumCalculus.proof (FunL2 μ) (FormL2 μ) G hG
  have he := graphHeat_eq hP hτ
  obtain ⟨d, hd, _⟩ := SpectrumSmoothing.proof (FunL2 μ) (FormL2 μ) G P hP τ f hτ
  have hd' : WithLp.toLp 2 (graphHeat G τ f, d) ∈ G := by rwa [he]
  refine ⟨d, hd', ?_⟩
  let m (r : ℝ≥0) := Real.exp (-τ * (r : ℝ))
  have hm : Continuous m := by fun_prop
  have hb : ∀ r, |m r| ≤ 1 := by
    intro r
    rw [abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) r.2)
  have hs := symbol_restrict Q hPF hn' (hμ.2 Q) P hP m hm 1 hb f
  have hgraph := ((hPF n t w hn' β μ Q (hμ.2 Q) _ d).mp hd').2
  have hm_eq : Spectrum.heatSymbol τ = fun r => (m r : ℂ) := by
    funext r
    simp [Spectrum.heatSymbol, m, max_eq_left hτ.le]
  filter_upwards [scalarRead_ae Q hn' (hμ.2 Q) f, hs, hgraph,
    scalarRead_ae Q hn' (hμ.2 Q) (graphHeat G τ f)] with η hF hs hgraph hRead
  let ν := condLaw β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn' β Q η
  obtain ⟨PI, hPI⟩ :=
    SpectrumCalculus.proof (FunL2 ν) (FormL2 ν) _ (conditional_closed hn' β Q η)
  let fI := scalarRead Q (β := β) f η
  let T := cls ν (fun q => oneArr fun (x : Q) i => d (glue Q q η, (x : Site t w)) i)
  have hI : SigmaModel.heat ν τ fI = scalarRead Q (graphHeat G τ f) η := by
    rw [SigmaModel.heat, graphHeat_eq hPI hτ, Spectrum.heat, hm_eq, he,
      Spectrum.heat, hm_eq]
    exact hs PI hPI
  refine ⟨fI, Penalty.siteEmbedding T, hF, hI.symm ▸ hRead, form_rep hgraph.2.1, ?_⟩
  rw [hI]
  apply (Penalty.gradient_mem_iff _ _).mpr
  refine ⟨T, rfl, ?_⟩
  rw [scalarRead, LinearIsometryEquiv.apply_symm_apply]
  exact hgraph.2.2

/-- The conditional heat and its gradient agree with the partial heat almost everywhere. -/
theorem RangeConditionalHeat.proof_of
    (hPF : PartialFibre.Stmt) (hPC : PartialGraphClosed.Stmt) :
    RangeConditionalHeat.Stmt := conditional_heat hPF hPC

end SigmaModel
