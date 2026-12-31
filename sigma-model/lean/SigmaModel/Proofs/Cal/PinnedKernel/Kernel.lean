module

public import SigmaModel.Proofs.Cal.PinnedKernel.Weights
public import SigmaModel.Proofs.Cal.PinnedKernel.Disintegration
public import SigmaModel.Proofs.Prob.Kernels.NormalizeKernel
public import SigmaModel.Proofs.Hist.EndKernels.Measure

/-!
# Disintegration of the pinned residual law
CalPinnedKernel, P2:L4654,L4672,L4898–4902. Split the product sphere area
into fixed and free coordinates, then cancel the fixed wall density.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel.CalPinnedKernel

open Compact Cal

noncomputable section

variable {g : Grid} {n : ℕ} (B : Finset g.Y)

open Input (Fixed Free Params)

private def fixedIndex : fixedSites g B ≃ {x : g.X // x ∉ freeSites g B} :=
  Equiv.subtypeEquivRight fun _ => by simp [fixedSites]

private def freeIndex : freeSites g B ≃ {x : g.X // ¬ x ∉ freeSites g B} :=
  Equiv.subtypeEquivRight fun _ => not_not.symm

private def fillEquiv : Fixed (n := n) B × Free (n := n) B ≃ᵐ Config g.X n :=
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (fixedIndex B))
    (MeasurableEquiv.piCongrLeft (fun _ => Sph n) (freeIndex B))).trans
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : g.X => Sph n)
        (fun x => x ∉ freeSites g B)).symm

private theorem fillEquiv_apply (z : Fixed (n := n) B × Free (n := n) B) :
    fillEquiv B z = pinnedFill B z.2 z.1 := by
  funext x
  by_cases hx : x ∈ freeSites g B
  · have hh : ¬ x ∉ freeSites g B := not_not_intro hx
    change (if h : x ∉ freeSites g B then
        MeasurableEquiv.piCongrLeft (fun _ => Sph n) (fixedIndex B) z.1 ⟨x,h⟩
      else MeasurableEquiv.piCongrLeft (fun _ => Sph n) (freeIndex B) z.2 ⟨x,h⟩) =
      pinnedFill B z.2 z.1 x
    rw [dite_eq_right hh, pinnedFill_free B z.1 z.2 ⟨x,hx⟩]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
      (freeIndex B) z.2 ⟨x,hx⟩
  · have hx' : x ∈ fixedSites g B := by simp [fixedSites,hx]
    change (if h : x ∉ freeSites g B then
        MeasurableEquiv.piCongrLeft (fun _ => Sph n) (fixedIndex B) z.1 ⟨x,h⟩
      else MeasurableEquiv.piCongrLeft (fun _ => Sph n) (freeIndex B) z.2 ⟨x,h⟩) =
      pinnedFill B z.2 z.1 x
    rw [dite_eq_left hx, pinnedFill_fixed B z.1 z.2 ⟨x,hx'⟩]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n)
      (fixedIndex B) z.1 ⟨x,hx'⟩

private theorem fillEquiv_measure :
    MeasurePreserving (fillEquiv (n := n) B)
      ((productUnif (fixedSites g B) n).prod (productUnif (freeSites g B) n))
      (productUnif g.X n) := by
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  unfold productUnif fillEquiv
  exact (MeasurePreserving.symm _
    (measurePreserving_piEquivPiSubtypeProd (fun _ : g.X => sphUnif n)
      (fun x => x ∉ freeSites g B))).comp
      ((measurePreserving_piCongrLeft (fun _ => sphUnif n) (fixedIndex B)).prod
        (measurePreserving_piCongrLeft (fun _ => sphUnif n) (freeIndex B)))

variable (I : Input g n)

private def fixedFactor (V : Config g.Y n) (a : Fixed (n := n) B) : ℝ :=
  ∏ x : fixedSites g B, I.t.ξ ‖(a x : Amb n) - (I.S V x.val : Amb n)‖

private theorem continuous_fixedFactor (V : Config g.Y n) :
    Continuous (fixedFactor B I V) := by
  unfold fixedFactor
  refine continuous_finsetProd _ fun x _ =>
    (CompactTestSmoothness.proof I.t I.valid).1.continuous.comp ?_
  exact ((continuous_subtype_val.comp (continuous_apply x)).sub continuous_const).norm

private theorem fixedFactor_nonneg (V : Config g.Y n) (a : Fixed (n := n) B) :
    0 ≤ fixedFactor B I V a := by
  apply Finset.prod_nonneg
  intro x _
  unfold Tests.ξ
  split_ifs <;> positivity

private theorem fixedFactor_eq_zero {V : Config g.Y n} {a : Fixed (n := n) B}
    (h : ¬ pinnedAdmissible B I.t I.S V a) : fixedFactor B I V a = 0 := by
  unfold pinnedAdmissible at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
  by_contra hn
  exact hx.not_ge (HistoryObservationKernel.residual_le_of_xi_ne_zero I.t I.sigma_pos hn)

private theorem split_wall (V : Config g.Y n) (a : Fixed (n := n) B)
    (u : Free (n := n) B) :
    let q := pinnedFill B u a
    (∏ x, I.t.ξ (residualChord q (I.S V) x)) =
      fixedFactor B I V a * ∏ x ∈ freeSites g B, I.t.ξ (residualChord q (I.S V) x) := by
  dsimp only
  rw [← Finset.prod_sdiff (Finset.subset_univ (freeSites g B))]
  congr 1
  change (∏ x ∈ fixedSites g B, _) = _
  rw [Finset.prod_subtype _ (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro x _
  rw [residualChord, pinnedFill_fixed]

private abbrev factor (V : Config g.Y n) := g.regularFactor I.φ I.t I.b I.U I.S I.Z V

private def exteriorDensity (V : Config g.Y n) (a : Fixed (n := n) B) : ℝ≥0∞ :=
  ENNReal.ofReal (fixedFactor B I V a / factor I V)

private def residualDensity (V : Config g.Y n) : Config g.X n → ℝ≥0∞ :=
  (chart I.t.τ).indicator (fun q =>
    ENNReal.ofReal (g.regularIntegrand I.φ I.t I.b I.U I.S I.Z q V / factor I V))

private theorem split_density (V : Config g.Y n) (hV : V ∈ chart I.t.τ)
    (hf : 0 < factor I V) (z : Fixed (n := n) B × Free (n := n) B) :
    residualDensity I V (fillEquiv B z) =
      exteriorDensity B I V z.1 * I.density B (V,z.1) z.2 := by
  classical
  rw [fillEquiv_apply]
  have hreg :
      g.regularIntegrand I.φ I.t I.b I.U I.S I.Z (pinnedFill B z.2 z.1) V =
        I.freeFactor (freeSites g B) (pinnedFill B z.2 z.1,V) * fixedFactor B I V z.1 := by
    unfold Grid.regularIntegrand Input.freeFactor
    rw [split_wall]
    ring
  by_cases ha : pinnedAdmissible B I.t I.S V z.1
  · have hp : (V,z.1) ∈ I.good B := ⟨hV,ha⟩
    by_cases hq : pinnedFill B z.2 z.1 ∈ chart I.t.τ
    · rw [residualDensity, Set.indicator_of_mem hq, hreg]
      simp only [Input.density, hp, ite_true, Input.weight, pinnedWeight, hq, exteriorDensity]
      rw [← ENNReal.ofReal_mul (div_nonneg (fixedFactor_nonneg B I V z.1) hf.le)]
      congr 1
      unfold Input.freeFactor
      ring
    · rw [residualDensity, Set.indicator_of_notMem hq]
      simp only [Input.density, hp, ite_true, Input.weight, pinnedWeight, hq, ite_false,
        ENNReal.ofReal_zero, mul_zero]
  · have hc : exteriorDensity B I V z.1 = 0 := by
      rw [exteriorDensity, fixedFactor_eq_zero B I ha, zero_div, ENNReal.ofReal_zero]
    rw [hc, zero_mul, residualDensity]
    by_cases hq : pinnedFill B z.2 z.1 ∈ chart I.t.τ
    · rw [Set.indicator_of_mem hq, hreg, fixedFactor_eq_zero B I ha, mul_zero,
        zero_div, ENNReal.ofReal_zero]
    · exact Set.indicator_of_notMem hq _

private theorem residual_disintegration (hn : 0 < n) (V : Config g.Y n)
    (hV : V ∈ chart I.t.τ) (hf : 0 < factor I V)
    (L : Kernel (Params (n := n) B) (Free (n := n) B)) [IsMarkovKernel L]
    (K : Kernel (Params (n := n) B) (Config g.X n)) [IsMarkovKernel K]
    (hL : ∀ p, L p = normalize
      ((productUnif (freeSites g B) n).withDensity (I.density B p)))
    (hK : ∀ p, K p = (L p).map (fun u => pinnedFill B u p.2)) :
    let ρ := g.conditionalFine I.φ I.t I.b I.U I.S I.Z V
    let read := fun q : Config g.X n => fun x : fixedSites g B => q x.val
    ρ.map (fun q => (read q,q)) =
      (ρ.map read) ⊗ₘ (K.comap (fun a => (V,a)) measurable_prodMk_left) := by
  dsimp only
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let μ := productUnif (fixedSites g B) n
  let ν := productUnif (freeSites g B) n
  have : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  have : IsProbabilityMeasure ν := by unfold ν productUnif; infer_instance
  let Vembed : Fixed (n := n) B → Params (n := n) B := fun a => (V,a)
  have hembed : Measurable Vembed := measurable_prodMk_left
  let c := exteriorDensity B I V
  have hc : Measurable c := ((continuous_fixedFactor B I V).measurable.div_const _).ennreal_ofReal
  let w : Fixed (n := n) B → Free (n := n) B → ℝ≥0∞ := fun a => I.density B (V,a)
  let arg : Fixed (n := n) B × Free (n := n) B → Params (n := n) B × Free (n := n) B :=
    fun z => (Vembed z.1, z.2)
  have harg : Measurable arg :=
    (hembed.comp (measurable_fst : Measurable
      (Prod.fst : Fixed (n := n) B × Free (n := n) B → Fixed (n := n) B))).prodMk measurable_snd
  have hw : Measurable (Function.uncurry w) := by
    change Measurable (Function.uncurry (I.density B) ∘ arg)
    exact (I.measurable_density B).comp harg
  let J : Measure (Fixed (n := n) B × Free (n := n) B) :=
    (μ.prod ν).withDensity (fun z => c z.1 * w z.1 z.2)
  let LV : Kernel (Fixed (n := n) B) (Free (n := n) B) := L.comap Vembed hembed
  let KV : Kernel (Fixed (n := n) B) (Config g.X n) := K.comap Vembed hembed
  have hj : J = J.map Prod.fst ⊗ₘ LV :=
    disintegrate_weighted_product μ ν LV hw hc
      (fun a => (I.density_mass B hn (V,a)).1) (fun a => (I.density_mass B hn (V,a)).2)
      (fun a => hL (V,a))
  have hm : g.conditionalFine I.φ I.t I.b I.U I.S I.Z V = J.map (fillEquiv B) := by
    rw [Grid.conditionalFine, ← withDensity_indicator (CompactLaws.isOpen_chart _).measurableSet]
    change (productUnif g.X n).withDensity (residualDensity I V) = _
    rw [← (fillEquiv_measure (n := n) B).map_eq, HistEndKernels.withDensity_map_equiv]
    exact congrArg (fun f => ((μ.prod ν).withDensity f).map (fillEquiv B))
      (funext (split_density B I V hV hf))
  let read (q : Config g.X n) : Fixed (n := n) B := fun x => q x.val
  have hr : Measurable read := Measurable.of_eval fun x => measurable_pi_apply x.val
  have hread (z : Fixed (n := n) B × Free (n := n) B) : read (fillEquiv B z) = z.1 := by
    funext x
    rw [fillEquiv_apply]
    exact pinnedFill_fixed B z.1 z.2 x
  have hfst : read ∘ fillEquiv (n := n) B = Prod.fst := funext hread
  have hpair : (fun q => (read q,q)) ∘ fillEquiv B = fun z => (z.1,fillEquiv B z) :=
    funext fun z => Prod.ext (hread z) rfl
  have hpr : Measurable (fun q : Config g.X n => (read q,q)) := hr.prodMk measurable_id
  let ρ := g.conditionalFine I.φ I.t I.b I.U I.S I.Z V
  change ρ.map (fun q => (read q,q)) = ρ.map read ⊗ₘ KV
  change ρ = J.map (fillEquiv B) at hm
  rw [hm, Measure.map_map hpr (fillEquiv B).measurable,
    hpair, Measure.map_map hr (fillEquiv B).measurable, hfst]
  conv_lhs => rw [hj]
  exact map_compProd_reconstruct _ LV KV (fillEquiv B).measurable fun a => by
    rw [Kernel.comap_apply, Kernel.comap_apply, hK]
    simp only [Vembed, fillEquiv_apply]

/-- Jointly measurable pinned laws and the disintegration of the residual measure. -/
theorem exists_pinned_kernel (hn : 0 < n)
    (hfactor : ∀ V : Config g.Y n, V ∈ chart I.t.τ →
      0 < g.regularFactor I.φ I.t I.b I.U I.S I.Z V) :
    ∃ K : Kernel (Params (n := n) B) (Config g.X n), IsMarkovKernel K ∧
      ∀ V ∈ chart I.t.τ,
        (∀ a, pinnedAdmissible B I.t I.S V a →
          Integrable (I.weight B (V,a)) (productUnif (freeSites g B) n) ∧
          0 < ∫ u, I.weight B (V,a) u ∂productUnif (freeSites g B) n ∧
          K (V,a) = pinnedLaw B I.φ I.t I.b I.U I.S I.Z V a) ∧
        let ν := g.conditionalFine I.φ I.t I.b I.U I.S I.Z V
        let read := fun q : Config g.X n => fun x : fixedSites g B => q x.val
        ν.map (fun q => (read q,q)) =
          (ν.map read) ⊗ₘ (K.comap (fun a => (V,a)) measurable_prodMk_left) := by
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let ν := productUnif (freeSites g B) n
  have : IsProbabilityMeasure ν := by unfold ν productUnif; infer_instance
  obtain ⟨L, hL, hLn⟩ := ProbNormalizeKernel.proof (Params (n := n) B) (Free (n := n) B)
    ν (I.density B) (I.measurable_density B)
    (fun p => (I.density_mass B hn p).1) (fun p => (I.density_mass B hn p).2)
  let K := ((Kernel.deterministic Prod.snd measurable_snd) ×ₖ L).map (fillEquiv B)
  have hK (p : Params (n := n) B) :
      K p = (L p).map (fun u => pinnedFill B u p.2) := by
    unfold K
    rw [Kernel.map_apply _ (fillEquiv B).measurable, Kernel.prod_apply,
      Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_map (fillEquiv B).measurable measurable_prodMk_left]
    congr 1
    funext u
    exact fillEquiv_apply B (p.2,u)
  have hKM : IsMarkovKernel K := by
    refine ⟨fun p => ?_⟩
    rw [hK]
    have hp : Measurable (fun u : Free (n := n) B => pinnedFill B u p.2) :=
      ((continuous_pinnedFill B).comp (continuous_const.prodMk continuous_id)).measurable
    exact (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  refine ⟨K, hKM, fun V hV => ⟨?_, ?_⟩⟩
  · intro a ha
    have hp : (V,a) ∈ I.good B := ⟨hV,ha⟩
    obtain ⟨hi,hp'⟩ := I.fibre_integral B hn (V,a) hp
    refine ⟨hi,hp',?_⟩
    classical
    rw [hK, hLn, pinnedLaw]
    have hd : I.density B (V,a) = fun u => ENNReal.ofReal (I.weight B (V,a) u) := by
      funext u
      simp only [Input.density, hp, ite_true]
    rw [hd]
  · exact residual_disintegration B I hn V hV (hfactor V hV) L K hLn hK

end
end SigmaModel.CalPinnedKernel
