module

public import SigmaModel.Statements.Cal.ForwardLocalSteps
public import SigmaModel.Proofs.Cal.ForwardStage.RunLaw
public import SigmaModel.Proofs.Cal.ForwardStage.Restricted
public import SigmaModel.Proofs.Cal.ForwardStage.Seeds

/-!
# One marked forward stage, P2:L4633–4640, L4646
A local preparation adds the noises. A local readout takes the required spins or makes
the vertex draws from the endpoint. The comparison works for every coupling of input-seed laws.
-/

@[expose] public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.CalForwardStage

noncomputable section

variable {X Y J O β : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [MeasurableSpace β]
  {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ} {d : StepData X Y (Site R R) J n}

structure StageDraw (d : StepData X Y (Site R R) J n) (pO : O → Finset (Site R R))
    (law : Measure (Config X n × (O → β))) where
  prepare : Config X n × SiteUniforms R → State X Y n
  read : State X Y n × SiteUniforms R → O → β
  prepare_measurable : Measurable prepare
  read_measurable : Measurable read
  prepare_fst : ∀ z, (prepare z).1 = z.1
  prepare_law : ((law.map Prod.fst).prod (siteUniformLaw R)).map prepare = d.input
  prepare_local : ∀ (A : Finset (Site R R)) z z',
    (∀ x, d.block x ∈ A → z.1 x = z'.1 x) → (∀ y ∈ A, z.2 y = z'.2 y) →
    d.Agree A (prepare z) (prepare z')
  read_local : ∀ x z z', d.Agree (pO x) z.1 z'.1 →
    (∀ y ∈ pO x, z.2 y = z'.2 y) → read z x = read z' x
  read_law : ((d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, z.1))).prod
    (siteUniformLaw R)).map (fun z => (z.1.1, read (z.1.2,z.2))) = law

def StageDraw.seedInput {pO : O → Finset (Site R R)} {law : Measure (Config X n × (O → β))}
    (L : StageDraw d pO law)
    (z : Config X n × (Site R R → SiteSeed d)) :
    (State X Y n × Cal.Seeds d) × SiteUniforms R :=
  ((L.prepare (z.1, noiseUniforms d z.2), markUniforms d z.2), extraUniforms d z.2)

def StageDraw.base {pO : O → Finset (Site R R)} {law : Measure (Config X n × (O → β))}
    (_L : StageDraw d pO law) :=
  (law.map Prod.fst).prod (Measure.pi fun _ : Site R R => siteSeedLaw d)

omit [DecidableEq X] [DecidableEq Y] in
private theorem measurable_input {pO : O → Finset (Site R R)} {law : Measure (Config X n × (O → β))}
    (L : StageDraw d pO law) :
    Measurable L.seedInput := by
  have hm := (measurable_seedRead d).comp
    (measurable_snd : Measurable (Prod.snd : Config X n × _ → _))
  exact ((L.prepare_measurable.comp (measurable_fst.prodMk hm.fst.snd)).prodMk hm.fst.fst).prodMk
    hm.snd

omit [DecidableEq X] [DecidableEq Y] in
private theorem map_input {pO : O → Finset (Site R R)} {law : Measure (Config X n × (O → β))}
    (L : StageDraw d pO law)
    [IsProbabilityMeasure law] (h : RuleProperties d C P c₀ cPath) :
    L.base.map L.seedInput = (d.input.prod (Cal.seedLaw d)).prod (siteUniformLaw R) := by
  have := coordinate_probability d h
  have := seedLaw_probability d h
  let μ := law.map Prod.fst
  let U := siteUniformLaw R
  let M := Cal.seedLaw d
  let A := Measure.pi fun _ : Site R R => siteSeedLaw d
  have hA : IsProbabilityMeasure A := by unfold A siteSeedLaw; infer_instance
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let arrange : Config X n × ((Cal.Seeds d × SiteUniforms R) × SiteUniforms R) →
      ((Config X n × SiteUniforms R) × Cal.Seeds d) × SiteUniforms R :=
    fun z => (((z.1,z.2.1.2),z.2.1.1),z.2.2)
  have harr : MeasurePreserving arrange (μ.prod ((M.prod U).prod U))
      (((μ.prod U).prod M).prod U) := by
    have h₁ := (measurePreserving_prodAssoc μ (M.prod U) U).symm
    have h₂ := (measurePreserving_prodAssoc μ U M).symm
    have hswap : MeasurePreserving Prod.swap (M.prod U) (U.prod M) := Measure.measurePreserving_swap
    have h₃ := h₂.comp ((MeasurePreserving.id μ).prod hswap)
    exact (h₃.prod (MeasurePreserving.id U)).comp h₁
  let f : ((Config X n × SiteUniforms R) × Cal.Seeds d) × SiteUniforms R →
      (State X Y n × Cal.Seeds d) × SiteUniforms R :=
    Prod.map (Prod.map L.prepare id) id
  have hf : Measurable f :=
    (((L.prepare_measurable.comp measurable_fst).prodMk measurable_snd).comp
      measurable_fst).prodMk measurable_snd
  let g : Config X n × (Site R R → SiteSeed d) → _ := Prod.map id (seedRead d)
  have hg : Measurable g := measurable_fst.prodMk ((measurable_seedRead d).comp measurable_snd)
  change (μ.prod A).map (f ∘ arrange ∘ g) = _
  rw [← Measure.map_map hf (harr.measurable.comp hg), ← Measure.map_map harr.measurable hg]
  rw [show (μ.prod A).map g = μ.prod ((M.prod U).prod U) by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_seedRead d), Measure.map_id,
      show A.map (seedRead d) = _ from map_siteSeeds d h]]
  rw [harr.map_eq]
  change (((μ.prod U).prod M).prod U).map (Prod.map (Prod.map L.prepare id) id) =
    (d.input.prod M).prod U
  have hp : Measurable (Prod.map L.prepare (id : Cal.Seeds d → Cal.Seeds d)) :=
    (L.prepare_measurable.comp measurable_fst).prodMk measurable_snd
  rw [← Measure.map_prod_map _ _ hp measurable_id, Measure.map_id]
  rw [← Measure.map_prod_map _ _ L.prepare_measurable measurable_id, Measure.map_id]
  rw [show (μ.prod U).map L.prepare = d.input from L.prepare_law]

private theorem map_marked {pO : O → Finset (Site R R)} {law : Measure (Config X n × (O → β))}
    (L : StageDraw d pO law)
    [IsProbabilityMeasure law] (hn : 3 ≤ n) (hR : 3 ≤ R)
    (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) {G : Cal.Simulator d}
    (hG : G.Valid d) :
    L.base.map (fun z => (z.1, L.read (Cal.simOutput d G Finset.univ
      (L.seedInput z).1.1 (L.seedInput z).1.2, (L.seedInput z).2))) = law := by
  let F : State X Y n × Cal.Seeds d → Config X n × State X Y n :=
    fun z => (z.1.1, Cal.simOutput d G Finset.univ z.1 z.2)
  have hF : Measurable F := measurable_fst.fst.prodMk (measurable_simOutput h hG _)
  have hread : Measurable (fun z : (Config X n × State X Y n) × SiteUniforms R =>
      (z.1.1, L.read (z.1.2,z.2))) :=
    measurable_fst.fst.prodMk (L.read_measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  have hextra : Measurable (Prod.map F (id : SiteUniforms R → _)) :=
    (hF.comp measurable_fst).prodMk measurable_snd
  have hcomp : Measurable ((fun z : (Config X n × State X Y n) × SiteUniforms R =>
      (z.1.1, L.read (z.1.2,z.2))) ∘ Prod.map F id) := hread.comp hextra
  have hcomp' : (fun z : Config X n × (Site R R → SiteSeed d) =>
      (z.1, L.read (Cal.simOutput d G Finset.univ (L.seedInput z).1.1 (L.seedInput z).1.2,
        (L.seedInput z).2))) =
      ((fun z : (Config X n × State X Y n) × SiteUniforms R =>
        (z.1.1, L.read (z.1.2,z.2))) ∘ Prod.map F id) ∘ L.seedInput := by
    funext z
    change (_, _) = ((L.prepare (z.1, noiseUniforms d z.2)).1, _)
    rw [L.prepare_fst]
    rfl
  have := seedLaw_probability d h
  have hi : IsProbabilityMeasure (law.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure d.input := L.prepare_law ▸
    (Measure.isProbabilityMeasure_map_iff L.prepare_measurable.aemeasurable).mpr inferInstance
  have hprod := Measure.map_prod_map (d.input.prod (Cal.seedLaw d)) (siteUniformLaw R)
    hF (measurable_id : Measurable (id : SiteUniforms R → SiteUniforms R))
  rw [hcomp', ← Measure.map_map hcomp (measurable_input L), map_input L h,
    ← Measure.map_map hread hextra, ← hprod, Measure.map_id,
    show (d.input.prod (Cal.seedLaw d)).map F = _ from simulator_jointLaw hn hR h hs hG]
  exact L.read_law


omit [DecidableEq X] [DecidableEq Y] in
private theorem two_run_bound
    {pO : O → Finset (Site R R)} {law : Measure (Config X n × (O → β))}
    (L : StageDraw d pO law) [IsProbabilityMeasure law]
    (h : RuleProperties d C P c₀ cPath) {G : Cal.Simulator d} (hG : G.Valid d)
    (A : Finset (Site R R)) {m r : ℕ} (hm : m + 4 * ⌈logarithmic C P d.b⌉₊ ≤ r)
    (π : Measure ((Config X n × (Site R R → SiteSeed d)) ×
      (Config X n × (Site R R → SiteSeed d)))) [IsProbabilityMeasure π]
    (h₁ : π.map Prod.fst = L.base) (h₂ : π.map Prod.snd = L.base)
    (M : ℝ) (hbad : (d.input.prod (Cal.seedLaw d)).real (badSet G A m) ≤ M) :
    let F := fun z => L.read (Cal.simOutput d G Finset.univ (L.seedInput z).1.1
      (L.seedInput z).1.2, (L.seedInput z).2)
    π.real {z | (∀ x, d.block x ∈ Compact.neighbourhood A r → z.1.1 x = z.2.1 x) ∧
      (∀ y ∈ Compact.neighbourhood A r, z.1.2 y = z.2.2 y) ∧
      ∃ x, pO x ⊆ A ∧ F z.1 x ≠ F z.2 x} ≤ M + M := by
  let U := Compact.neighbourhood A r
  let S := Cal.selectNear d A m
  let f := fun z => (L.seedInput z).1
  have hf : Measurable f := (measurable_input L).fst
  have hbase : L.base.map f = d.input.prod (Cal.seedLaw d) := by
    rw [show L.base.map f = (L.base.map L.seedInput).map Prod.fst from
      (Measure.map_map measurable_fst (measurable_input L)).symm, map_input L h,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmap₁ : π.map (f ∘ Prod.fst) = d.input.prod (Cal.seedLaw d) := by
    rw [← Measure.map_map hf measurable_fst, h₁, hbase]
  have hmap₂ : π.map (f ∘ Prod.snd) = d.input.prod (Cal.seedLaw d) := by
    rw [← Measure.map_map hf measurable_snd, h₂, hbase]
  have hv := ae_simulator_valid h hG S
  have hv' : ∀ᵐ z ∂π, (G S (f z.1)).Valid ∧ (G S (f z.1)).1.1 = S := by
    have hm := HistoryRestrictedRun.measurableSet_valid (d := d) S
    change ∀ᵐ z ∂π, (fun t => G S t ∈ {g | g.Valid ∧ g.1.1 = S}) ((f ∘ Prod.fst) z)
    rw [← ae_map_iff (hf.comp measurable_fst).aemeasurable ((hG S).1 hm), hmap₁]
    exact hv
  let T := Config X n × (Site R R → SiteSeed d)
  let bad₁ : Set (T × T) := (f ∘ Prod.fst) ⁻¹' badSet G A m
  let bad₂ : Set (T × T) := (f ∘ Prod.snd) ⁻¹' badSet G A m
  have hme := measurableSet_bad h hG A m
  have hb₁ : π.real bad₁ ≤ M := by
    dsimp only [bad₁]
    rwa [measureReal_def, ← Measure.map_apply (hf.comp measurable_fst) hme,
      hmap₁, ← measureReal_def]
  have hb₂ : π.real bad₂ ≤ M := by
    dsimp only [bad₂]
    rwa [measureReal_def, ← Measure.map_apply (hf.comp measurable_snd) hme,
      hmap₂, ← measureReal_def]
  dsimp only
  refine le_trans ?_ ((measureReal_union_le bad₁ bad₂).trans (add_le_add hb₁ hb₂))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hv'] with z hz hz'
  classical
  refine of_not_not fun hgood => ?_
  have hbad₁ : d.Agree A (Cal.simOutput d G Finset.univ (f z.1).1 (f z.1).2)
      (Cal.simOutput d G S (f z.1).1 (f z.1).2) :=
    of_not_not (fun hn => hgood (Or.inl hn))
  have hbad₂ : d.Agree A (Cal.simOutput d G Finset.univ (f z.2).1 (f z.2).2)
      (Cal.simOutput d G S (f z.2).1 (f z.2).2) :=
    of_not_not (fun hn => hgood (Or.inr hn))
  have hprep := L.prepare_local U (z.1.1, noiseUniforms d z.1.2)
    (z.2.1, noiseUniforms d z.2.2) hz'.1
    (fun y hy => congrFun (hz'.2.1 y hy) (some none))
  have hrestrict := restricted_agree h hG A hm (z := f z.1) (z' := f z.2) hprep
    (fun j hj => congrFun (hz'.2.1 _ hj) (some (some j))) hz
  obtain ⟨x, hx, hneq⟩ := hz'.2.2
  apply hneq
  apply L.read_local
  · exact fun a ha => (hbad₁ a (hx ha)).trans
      ((hrestrict a (hx ha)).trans (hbad₂ a (hx ha)).symm)
  · intro y hy
    exact congrFun (hz'.2.1 y (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, y, hx hy, by simp [siteDist]⟩)) none

theorem StageDraw.localStage
    {pO : O → Finset (Site R R)} {law : Measure (Config X n × (O → β))}
    (L : StageDraw d pO law) [IsProbabilityMeasure law] (hn : 3 ≤ n) (hR : 3 ≤ R)
    (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {G : Cal.Simulator d} (hG : G.Valid d) (K c : ℝ) (r₀ : ℕ)
    (budget : ∀ r ≥ r₀, ∃ m : ℕ, m + 4 * ⌈logarithmic C P d.b⌉₊ ≤ r ∧
      ∀ A : Finset (Site R R),
        (d.input.prod (Cal.seedLaw d)).real (badSet G A m) ≤ K * A.card * Real.exp (-c*r) / 2) :
    Cal.LocalStage d.block pO law K c r₀ := by
  have := coordinate_probability d h
  have hν : IsProbabilityMeasure (siteSeedLaw d) := by unfold siteSeedLaw; infer_instance
  let F := fun z => L.read (Cal.simOutput d G Finset.univ (L.seedInput z).1.1
    (L.seedInput z).1.2, (L.seedInput z).2)
  have hm := measurable_input L
  have hF : Measurable F := L.read_measurable.comp
    (((measurable_simOutput h hG _).comp hm.fst).prodMk hm.snd)
  refine ⟨SiteSeed d, _, siteSeedLaw d, F, hν, hF, map_marked L hn hR h hs hG, ?_⟩
  intro π hπ h₁ h₂ A r hr
  obtain ⟨m, hm, hbad⟩ := budget r hr
  have hb := two_run_bound L h hG A hm π h₁ h₂ _ (hbad A)
  exact hb.trans (by ring_nf; rfl)

end
end SigmaModel.CalForwardStage





