module

public import SigmaModel.Proofs.Cal.EntropyTransfer.Variation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Local approximants of kernels and retained auxiliary data
Used for `CalEntropyTransfer`, P2:L4795–4801, L4815: a kernel which on a set of full measure is
almost determined by a coarse reading of the input is almost a kernel of that reading; the bound
of the conditional law against such a kernel; auxiliary data in the lowest universe.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalEntropyTransfer

/-- A kernel which varies by at most `δ` among the points of `F` with one reading `u` is within
`δ` of a kernel of `u`, almost everywhere for a law carried by `F`. -/
theorem exists_local_approx {V U X : Type*} [MeasurableSpace V] [StandardBorelSpace V]
    [Nonempty V] [MeasurableSpace U] [MeasurableEq U] [MeasurableSpace X]
    (ρ : Measure V) [IsProbabilityMeasure ρ] {u : V → U} (hu : Measurable u)
    (K : Kernel V X) [IsMarkovKernel K] {F : Set V} (hF : MeasurableSet F) (h0 : ρ Fᶜ = 0)
    {δ : ℝ≥0∞} (h : ∀ v ∈ F, ∀ v' ∈ F, u v = u v' → Bg.tv (K v) (K v') ≤ δ) :
    ∃ κ : Kernel U X, IsMarkovKernel κ ∧ ∀ᵐ v ∂ρ, Bg.tv (K v) (κ (u v)) ≤ δ := by
  have hg : Measurable (fun v => (u v, v)) := hu.prodMk measurable_id
  have := isProbabilityMeasure_map' ρ hg
  obtain ⟨σ, hσm, hσ⟩ : ∃ σ : Kernel U V,
      IsMarkovKernel σ ∧ ρ.map u ⊗ₘ σ = ρ.map (fun v => (u v, v)) := by
    refine ⟨(ρ.map (fun v => (u v, v))).condKernel, inferInstance, ?_⟩
    have hfst : (ρ.map (fun v => (u v, v))).fst = ρ.map u := by
      change (ρ.map (fun v => (u v, v))).map Prod.fst = _
      rw [Measure.map_map measurable_fst hg]
      rfl
    rw [← hfst]
    exact Measure.disintegrate _ _
  refine ⟨K ∘ₖ σ, inferInstance, ?_⟩
  have hFae : ∀ᵐ v ∂ρ, v ∈ F := ae_iff.mpr h0
  have hgood : MeasurableSet {p : U × V | p.2 ∈ F ∧ u p.2 = p.1} :=
    (hF.preimage measurable_snd).inter
      (measurableSet_eq_fun (hu.comp measurable_snd) measurable_fst)
  have hae : ∀ᵐ p ∂ρ.map u ⊗ₘ σ, p.2 ∈ F ∧ u p.2 = p.1 := by
    rw [hσ]
    refine (ae_map_iff hg.aemeasurable hgood).mpr ?_
    filter_upwards [hFae] with v hv
    exact ⟨hv, rfl⟩
  have h2 := ae_of_ae_map hu.aemeasurable (Measure.ae_ae_of_ae_compProd hae)
  filter_upwards [hFae, h2] with v hv hσv
  have hmix := (EntropyMixtureTV.proof V X (σ (u v)) (σ (u v))
    (Kernel.const V (K v)) K).1
  rw [Measure.const_comp, measure_univ, one_smul] at hmix
  rw [Kernel.comp_apply]
  refine hmix.trans ?_
  refine (lintegral_mono_ae (g := fun _ => δ) ?_).trans (by simp)
  filter_upwards [hσv] with v' hv'
  rw [Kernel.const_apply]
  exact h v hv v' hv'.1 hv'.2.symm

/-- The distance of the images of two laws is bounded by the differences of the expectations of
the indicators which factor through the map. -/
theorem tv_map_le_of_events {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : Ω → X}
    (hg : Measurable g) {b : ℝ}
    (h : ∀ U : Set X, MeasurableSet U → |μ.real (g ⁻¹' U) - ν.real (g ⁻¹' U)| ≤ b) :
    Bg.tv (μ.map g) (ν.map g) ≤ ENNReal.ofReal b := by
  refine Bg.TotalVariation.le_iff_event.mpr fun U hU => ?_
  rw [Measure.map_apply hg hU, Measure.map_apply hg hU]
  have hb := abs_le.mp (h U hU)
  have key : ∀ a c : Measure Ω, IsProbabilityMeasure a → IsProbabilityMeasure c →
      a.real (g ⁻¹' U) ≤ c.real (g ⁻¹' U) + b →
      a (g ⁻¹' U) ≤ c (g ⁻¹' U) + ENNReal.ofReal b := by
    intro a c _ _ hac
    rw [← ofReal_measureReal (μ := a), ← ofReal_measureReal (μ := c)]
    exact (ENNReal.ofReal_le_ofReal hac).trans ENNReal.ofReal_add_le
  exact ⟨key μ ν inferInstance inferInstance (by linarith [hb.2]),
    key ν μ inferInstance inferInstance (by linarith [hb.1])⟩

/-- The error of a local kernel under a changed law: the mean distance of the conditional law
from the reference kernel, and the error of the local description, P2:L4795–4801. -/
theorem local_error {Ω V Z O X Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSpace Z] [MeasurableSpace O] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U]
    (P R : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure R] (hac : R ≪ P)
    {v : Ω → V} (hv : Measurable v) {z : Ω → Z} (hz : Measurable z) {out : Ω → O}
    (hout : Measurable out)
    (η : Kernel (V × Z) O) [IsMarkovKernel η]
    (hη : R.map (fun w => ((v w, z w), out w)) = R.map (fun w => (v w, z w)) ⊗ₘ η)
    (K : Kernel V X) [IsMarkovKernel K] (κ : Kernel U X) [IsMarkovKernel κ]
    {u : V → U} (hu : Measurable u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hκ : ∀ᵐ x ∂P.map v, Bg.tv (K x) (κ (u x)) ≤ ENNReal.ofReal δ)
    {read : O → X} (hread : Measurable read) {keep : V × Z → Y} (hkeep : Measurable keep)
    (hcost : Measurable fun p : V × Z => Bg.tv ((η.map read) p) (K p.1)) :
    (Bg.tv (R.map (fun w => (keep (v w, z w), read (out w))))
        (lift κ ∘ₘ R.map (fun w => (keep (v w, z w), u (v w))))).toReal ≤
      (∫ p, (Bg.tv ((η.map read) p) (K p.1)).toReal ∂R.map (fun w => (v w, z w))) + δ := by
  have hvz : Measurable (fun w => (v w, z w)) := hv.prodMk hz
  have := isProbabilityMeasure_map' R hvz
  have hηm : IsMarkovKernel (η.map read) := Kernel.IsMarkovKernel.map _ hread
  have hg : Measurable (fun p : (V × Z) × X => (keep p.1, p.2)) :=
    (hkeep.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (Prod.map (id : V × Z → V × Z) read) := measurable_id.prodMap hread
  have hall : Measurable (fun w => ((v w, z w), out w)) := hvz.prodMk hout
  have e1 : R.map (fun w => (keep (v w, z w), read (out w))) =
      (R.map (fun w => (v w, z w)) ⊗ₘ η.map read).map (fun p => (keep p.1, p.2)) := by
    rw [Measure.compProd_map hread, ← hη, Measure.map_map hm hall,
      Measure.map_map hg (hm.comp hall)]
    rfl
  have hu' : Measurable (fun p : V × Z => u p.1) := hu.comp measurable_fst
  have e2 : lift κ ∘ₘ R.map (fun w => (keep (v w, z w), u (v w))) =
      (R.map (fun w => (v w, z w)) ⊗ₘ κ.comap (fun p => u p.1) hu').map
        (fun p => (keep p.1, p.2)) := by
    rw [← lift_bind _ κ hkeep hu', Measure.map_map (hkeep.prodMk hu') hvz]
    rfl
  have h1 : Bg.tv (R.map (fun w => (keep (v w, z w), read (out w))))
      (lift κ ∘ₘ R.map (fun w => (keep (v w, z w), u (v w)))) ≤
      (∫⁻ p, Bg.tv ((η.map read) p) (K p.1) ∂R.map (fun w => (v w, z w))) +
        ENNReal.ofReal δ := by
    rw [e1, e2]
    refine (Bg.TotalVariation.map _ _ hg).trans ((tv_compProd_le _ _ _).trans ?_)
    have hae : ∀ᵐ p ∂R.map (fun w => (v w, z w)),
        Bg.tv (K p.1) (κ (u p.1)) ≤ ENNReal.ofReal δ := by
      have hfst : (R.map (fun w => (v w, z w))).map Prod.fst = R.map v := by
        rw [Measure.map_map measurable_fst hvz]
        rfl
      have h := (hac.map hv).ae_le hκ
      rw [← hfst] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    refine le_of_le_of_eq (lintegral_mono_ae (g := fun p =>
      Bg.tv ((η.map read) p) (K p.1) + ENNReal.ofReal δ) ?_) ?_
    · filter_upwards [hae] with p hp
      rw [Kernel.comap_apply]
      exact (Bg.TotalVariation.triangle _ (K p.1) _).trans (add_le_add le_rfl hp)
    · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hb : ∀ p, Bg.tv ((η.map read) p) (K p.1) ≤ 1 := fun p => tv_le_one_of_prob _ _
  have hfin : (∫⁻ p, Bg.tv ((η.map read) p) (K p.1) ∂R.map (fun w => (v w, z w))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hb).trans ?_)
    simp
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ,
    ← integral_toReal hcost.aemeasurable
      (Filter.Eventually.of_forall fun p => (hb p).trans_lt ENNReal.one_lt_top)] at h2
  exact h2

/-- A copy of the sample space which carries only the σ-algebra of the auxiliary data. -/
@[expose] def AuxCopy (Ω : Type) {Z : Type*} (_aux : Ω → Z) : Type := Ω

instance {Ω : Type} {Z : Type*} [MeasurableSpace Z] (aux : Ω → Z) :
    MeasurableSpace (AuxCopy Ω aux) :=
  MeasurableSpace.comap (fun w : Ω => aux w) inferInstance

/-- The Markov identity for the auxiliary data holds for its copy. -/
theorem markov_auxCopy {Ω V O : Type} {Z : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSpace O] [MeasurableSpace Z] (P : Measure Ω) [IsProbabilityMeasure P]
    {aux : Ω → Z} (haux : Measurable aux) {v : Ω → V} (hv : Measurable v) {out : Ω → O}
    (hout : Measurable out) (K : Kernel V O) [IsMarkovKernel K]
    (hK : P.map (fun w => ((v w, aux w), out w)) =
      P.map (fun w => (v w, aux w)) ⊗ₘ K.comap Prod.fst measurable_fst) :
    ∃ z : Ω → AuxCopy Ω aux, Measurable z ∧
      (∀ {Y : Type*} [MeasurableSpace Y] (k : Z → Y), Measurable k →
        Measurable fun a : AuxCopy Ω aux => k (aux a)) ∧
      (∀ w, aux (z w) = aux w) ∧
      P.map (fun w => ((v w, z w), out w)) =
        P.map (fun w => (v w, z w)) ⊗ₘ K.comap Prod.fst measurable_fst := by
  obtain ⟨z, hz⟩ : ∃ z : Ω → AuxCopy Ω aux, z = fun w => w := ⟨_, rfl⟩
  have haux' : Measurable (fun a : AuxCopy Ω aux => aux a) := comap_measurable _
  have hzm : Measurable z := by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := ht
    subst hz
    exact haux ht'
  have hza : ∀ w, aux (z w) = aux w := fun w => by subst hz; rfl
  refine ⟨z, hzm, fun k hk => hk.comp haux', hza, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : V × AuxCopy Ω aux → V × Z, g = fun p => (p.1, aux p.2) := ⟨_, rfl⟩
  have hgm : Measurable g := by
    subst hg
    exact measurable_fst.prodMk (haux'.comp measurable_snd)
  obtain ⟨G, hG⟩ : ∃ G : (V × AuxCopy Ω aux) × O → (V × Z) × O,
      G = fun p => (g p.1, p.2) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    subst hG
    exact (hgm.comp measurable_fst).prodMk measurable_snd
  have hcomap : (Prod.instMeasurableSpace : MeasurableSpace ((V × AuxCopy Ω aux) × O)) =
      MeasurableSpace.comap G Prod.instMeasurableSpace := by
    subst hG hg
    simp only [Prod.instMeasurableSpace, MeasurableSpace.prod,
      instMeasurableSpaceAuxCopy, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    erw [MeasurableSpace.comap_comp]
    rfl
  have hext : ∀ μ ν : Measure ((V × AuxCopy Ω aux) × O), μ.map G = ν.map G → μ = ν := by
    intro μ ν h
    refine Measure.ext fun t ht => ?_
    have ht2 : MeasurableSet[MeasurableSpace.comap G Prod.instMeasurableSpace] t := hcomap ▸ ht
    obtain ⟨t', ht', rfl⟩ := ht2
    rw [← Measure.map_apply hGm ht', ← Measure.map_apply hGm ht', h]
  refine hext _ _ ?_
  have hvz : Measurable (fun w => (v w, z w)) := hv.prodMk hzm
  have hva : Measurable (fun w => (v w, aux w)) := hv.prodMk haux
  have hleft : (P.map (fun w => ((v w, z w), out w))).map G =
      P.map (fun w => ((v w, aux w), out w)) := by
    rw [Measure.map_map hGm (hvz.prodMk hout)]
    refine congrArg (fun f => P.map f) (funext fun w => ?_)
    simp only [Function.comp, hG, hg, hza]
  rw [hleft, hK]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfG : Measurable (fun p => f (G p)) := hf.comp hGm
  rw [lintegral_map hf hGm, Measure.lintegral_compProd hf, Measure.lintegral_compProd hfG,
    lintegral_map hf.lintegral_kernel_prod_right' hva,
    lintegral_map hfG.lintegral_kernel_prod_right' hvz]
  refine lintegral_congr fun w => ?_
  simp only [hG, hg, Kernel.comap_apply, hza]

end SigmaModel.CalEntropyTransfer
