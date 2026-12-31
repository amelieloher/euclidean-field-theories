module

public import SigmaModel.Proofs.Point.WaveLayer.JoinFinite
public import SigmaModel.Proofs.Point.FreeHeat.GraphLift
public import SigmaModel.Proofs.Point.DifferenceGraph.Marginal
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientGraph

/-! Combining interior and exterior scalar derivatives for local functions, L7436.
Use the common finite-fibre smoothing and lift its gradient graph. -/

public section

open MeasureTheory Filter
open scoped ENNReal
namespace SigmaModel.WaveLayer

open FormCalc Bg ConditionalWave

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "pair" => WithLp.toLp 2

private theorem marginal_fibre_le (hn : 0 < n) (hμ : IsGibbsLaw β μ)
    (J : Finset (Site t w)) (η : Ω) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ.map J.restrict ≤ c • condLaw β J η := by
  obtain ⟨c,hc,hc₁,_⟩ := DifferenceGraph.marginal_domination hn β μ hμ J
  obtain ⟨k,hk,hk₁⟩ := DifferenceGraph.conditional_domination hn β J
  refine ⟨c*k, ENNReal.mul_ne_top hc hk, ?_⟩
  exact hc₁.trans (by
    rw [← smul_smul]
    intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl ((hk₁ η).2 A))

private theorem lift_local_full (hn : 0 < n) (hμ : IsGibbsLaw β μ)
    (J : Finset (Site t w)) (η : Ω) (f : FunL2 μ)
    (F : Config J n → ℂ) (hf : f =ᵐ[μ] fun q => F (J.restrict q))
    (fJ : FunL2 (condLaw β J η)) (hfJ : fJ =ᵐ[condLaw β J η] F)
    (d : FormL2 (condLaw β J η)) (hd : pair (fJ,d) ∈ gradGraph (condLaw β J η)) :
    ∃ a : FormL2 μ, pair (f,a) ∈ gradGraph μ := by
  obtain ⟨c,hc,hdom⟩ := marginal_fibre_le hn hμ J η
  have h := FreeHeat.lift_graph J hc hdom hd
  have hrep := FreeHeat.pullLp_ae (Finset.measurable_restrict J) hc hdom fJ
  have hmp : Measure.QuasiMeasurePreserving J.restrict μ (condLaw β J η) :=
    ⟨Finset.measurable_restrict J, Measure.absolutelyContinuous_of_le_smul hdom⟩
  have he : FreeHeat.pullLp (Finset.measurable_restrict J) hc hdom fJ = f :=
    Lp.ext (hrep.trans ((hmp.ae_eq_comp hfJ).trans hf.symm))
  rw [he] at h
  exact ⟨_, h⟩

open Classical in
private theorem combine_fibre (hn : 2 ≤ n) (hμ : IsGibbsLaw β μ)
    (J : Finset (Site t w)) (S : Set (Site t w)) (η : Ω)
    (f : FunL2 μ) (F : Config J n → ℂ) (hF : f =ᵐ[μ] fun q => F (J.restrict q))
    (fJ : FormSp ℂ (condLaw β J η) 0)
    (dJ eJ : FormSp ℂ (condLaw β J η) 1)
    (hrep : IsClass fJ (fun q => funArr (F q)))
    (hd : pair (fJ,dJ) ∈ extGraph ℂ (condLaw β J η)
      (fun x => if x.val ∈ S then 1 else 0) 0)
    (he : pair (fJ,eJ) ∈ extGraph ℂ (condLaw β J η)
      (fun x => if x.val ∈ Sᶜ then 1 else 0) 0) :
    ∃ a : FormL2 μ, pair (f,a) ∈ gradGraph μ := by
  let ν := condLaw β J η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw (by omega) β J η
  let ws : J → ℝ := fun x => if x.val ∈ S then 1 else 0
  let wc : J → ℝ := fun x => if x.val ∈ Sᶜ then 1 else 0
  have hsum (x : J) : ws x + wc x = 1 := by
    by_cases hx : x.val ∈ S <;> simp [ws,wc,hx]
  obtain ⟨k,hk⟩ := (LawInstances.proof n t w (by omega) β).1 J η
  let U := fun u => pairPotential β (bondCount (Subtype.val : J → Site t w))
    (exteriorField J η) u + k
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := (Tools.pairPotential_contDiff _ _ _).add contDiff_const
  have hν : ν = expLaw U := by
    simpa [U,withDensity_one] using hk (fun _ => 0) continuous_const
  have hjoin : pair (fJ,dJ+eJ) ∈ extGraph ℂ ν (fun _ => 1) 0 :=
    join_finite hn U hU hν ws wc hsum fJ dJ eJ hd he
  let fJ' := Penalty.functionIso.symm fJ
  have hgrad : pair (fJ',Penalty.siteEmbedding (dJ+eJ)) ∈ gradGraph ν := by
    apply (Penalty.gradient_mem_iff _ _).mpr
    exact ⟨_,rfl, by simpa only [fJ', LinearIsometryEquiv.apply_symm_apply] using hjoin⟩
  exact lift_local_full (by omega) hμ J η f F hF fJ' (scalar_rep hrep) _ hgrad

/-- A scalar supported on a finite set with both complementary partial derivatives
is in the full closed gradient domain. -/
theorem join_local_domain (hn : 2 ≤ n) (hμ : IsGibbsLaw β μ)
    (J : Finset (Site t w)) (S : Set (Site t w))
    (f : FunL2 μ) (hf : RangeSupported J f) (d e : FormL2 μ)
    (hd : pair (f,d) ∈ partialGraph μ S)
    (he : pair (f,e) ∈ partialGraph μ Sᶜ) :
    ∃ a : FormL2 μ, pair (f,a) ∈ gradGraph μ := by
  classical
  obtain ⟨F, _, hF⟩ := hf
  have h₁ := partial_fibre (by omega) β J (hμ.2 J) S f d hd
  have h₂ := partial_fibre (by omega) β J (hμ.2 J) Sᶜ f e he
  have h₃ := ae_glue (by omega) J (hμ.2 J) hF
  obtain ⟨η,hη₁,hη₂,hη₃⟩ := (h₁.and (h₂.and h₃)).exists
  let ν := condLaw β J η
  dsimp only at hη₁ hη₂
  let fJ := cls ν (fun q => funArr (f (glue J q η)))
  let dJ := cls ν (fun q => oneArr fun x i => d (glue J q η, (x : Site t w)) i)
  let eJ := cls ν (fun q => oneArr fun x i => e (glue J q η, (x : Site t w)) i)
  have hrep : IsClass fJ (fun q => funArr (F q)) := by
    apply hη₁.1.trans
    filter_upwards [hη₃] with q hq
    have hh : J.restrict (glue J q η) = q := funext fun x => glue_of_mem q η x.property
    rw [hq, hh]
  apply combine_fibre hn hμ J S η f F hF fJ dJ eJ hrep hη₁.2.2
  convert hη₂.2.2 using 1
  congr 1
  funext x
  by_cases hx : x.val ∈ S <;> simp [hx]

omit [IsProbabilityMeasure μ] in
private theorem graph_unique {G : Submodule ℂ (RangeState μ)}
    (hG : Spectrum.IsClosedGraph G) (f : FunL2 μ) (d e : FormL2 μ)
    (hd : pair (f,d) ∈ G) (he : pair (f,e) ∈ G) : d = e := by
  have h : pair ((0 : FunL2 μ),d-e) ∈ G := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using G.sub_mem hd he
  exact sub_eq_zero.mp (hG.single_valued _ h)

/-- The full derivative is the sum of its two complementary pieces. -/
theorem join_local (hn : 2 ≤ n) (hμ : IsGibbsLaw β μ) (J : Finset (Site t w))
    (S : Set (Site t w)) (hS : Spectrum.IsClosedGraph (partialGraph μ S))
    (hSc : Spectrum.IsClosedGraph (partialGraph μ Sᶜ))
    (f : FunL2 μ) (hf : RangeSupported J f) (d e : FormL2 μ)
    (hd : pair (f,d) ∈ partialGraph μ S)
    (he : pair (f,e) ∈ partialGraph μ Sᶜ) :
    pair (f,d+e) ∈ gradGraph μ := by
  obtain ⟨g,hg⟩ := join_local_domain hn hμ J S f hf d e hd he
  have h := (partial_univ (μ := μ)).symm ▸ hg
  have h₁ := partial_mask Set.univ S (Set.subset_univ _) _ h
  have h₂ := partial_mask Set.univ Sᶜ (Set.subset_univ _) _ h
  rw [maskPair_apply] at h₁ h₂
  have hd' := graph_unique hS f d _ hd h₁
  have he' := graph_unique hSc f e _ he h₂
  rw [hd', he', mask_compl]
  exact hg

end SigmaModel.WaveLayer


