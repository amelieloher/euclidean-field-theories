module

public import SigmaModel.Proofs.Hist.RegularFactor.RegularIntegral
public import SigmaModel.Proofs.Hist.RegularFactor.ParameterJets
public import SigmaModel.Statements.Hist.Trial

/-!
# Trials of the regular observation integral

Continuity of the integrated spin derivatives, and of the derivatives of the logarithm
of the positive integral, P2:L1815, L1878, L2481 and L3011.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Hist
open SigmaModel.CompactMinimumTools SigmaModel.HistoryRegularIntegral
open scoped Topology

namespace SigmaModel.HistoryTrialRegular

noncomputable section

variable {g : Grid} {n : ℕ} (A : RegularData g n)

abbrev stateChart : Set ((g.X ⊕ g.Y) → Amb n) :=
  ambientChart (splitState ⁻¹' {r | r.1 ∈ chart A.t.τ})

private theorem stateChart_open : IsOpen (stateChart A) := by
  apply isOpen_ambientChart
  change IsOpen ((fun q : Config (g.X ⊕ g.Y) n => fun x => q (.inl x)) ⁻¹' chart A.t.τ)
  apply (isOpen_chart A.t.τ).preimage
  exact continuous_pi fun x => continuous_apply (Sum.inl x : g.X ⊕ g.Y)

private theorem packed_mem {p : Coarse g n × Fine g n}
    (hV : ∀ Y, p.1 Y ≠ 0) (hq : p.2 ∈ ambientChart (chart A.t.τ)) :
    RegularData.packed p ∈ stateChart A :=
  ⟨Sum.rec hq.choose hV, hq.choose_spec⟩

variable {P : Type*} [TopologicalSpace P] {T : Set P} (Z : P → State g.X g.Y n → ℝ)
  (hZ : ∀ θ, Hist.SmoothOn (Z θ) {r | r.1 ∈ chart A.t.τ})

private def familyKernel (θ : P) := (A.withPartition (Z θ) (hZ θ)).kernel

include hZ in
private theorem continuous_partial_partition
    (hc : ∀ k : ℕ, ContinuousOn
      (fun p : P × ((g.X ⊕ g.Y) → Amb n) =>
        iteratedFDeriv ℝ k (normalizedExtension (Z p.1 ∘ splitState)) p.2)
      (T ×ˢ stateChart A)) (j : ℕ) :
    ContinuousOn (fun p : P × (Coarse g n × Fine g n) =>
      iteratedFDeriv ℝ j (fun w => normalizedExtension (Z p.1 ∘ splitState)
        (RegularData.packed (w, p.2.2))) p.2.1)
      (T ×ˢ (ambientChart (chart A.ρ) ×ˢ ambientChart (chart A.t.τ))) := by
  let f (p : P × (Coarse g n × Fine g n)) (w : Coarse g n) :=
    RegularData.packed (w, p.2.2)
  let G (p : P × (Coarse g n × Fine g n)) := normalizedExtension (Z p.1 ∘ splitState)
  let a (p : P × (Coarse g n × Fine g n)) := p.2.1
  change ContinuousOn (fun p => iteratedFDeriv ℝ j (G p ∘ f p) (a p)) _
  refine continuousOn_iterated_comp (f := f) (g := G) (a := a) ?_ ?_ ?_ ?_ j
  · intro p _
    exact (RegularData.packed_smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  · intro p hp
    exact (hZ p.1).contDiffAt ((stateChart_open A).mem_nhds
      (packed_mem A hp.2.1.choose hp.2.2))
  · intro k
    exact (continuousOn_section_jet isOpen_univ RegularData.packed_smooth.contDiffOn k).comp
      continuous_snd.continuousOn (fun _ _ => mem_univ _)
  · intro k
    exact (hc k).comp (continuous_fst.prodMk
      (RegularData.packed_smooth.continuous.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, packed_mem A hp.2.1.choose hp.2.2⟩)


include hZ in
private theorem continuous_partial_product
    (hc : ∀ k : ℕ, ContinuousOn
      (fun p : P × ((g.X ⊕ g.Y) → Amb n) =>
        iteratedFDeriv ℝ k (normalizedExtension (Z p.1 ∘ splitState)) p.2)
      (T ×ˢ stateChart A)) (j : ℕ) :
    ContinuousOn (fun p : P × (Coarse g n × Fine g n) =>
      iteratedFDeriv ℝ j (fun w => A.baseKernel (w, p.2.2) *
        normalizedExtension (Z p.1 ∘ splitState) (RegularData.packed (w, p.2.2))) p.2.1)
        (T ×ˢ (ambientChart (chart A.ρ) ×ˢ ambientChart (chart A.t.τ))) := by
  let f (p : P × (Coarse g n × Fine g n)) (w : Coarse g n) := A.baseKernel (w, p.2.2)
  let F (p : P × (Coarse g n × Fine g n)) (w : Coarse g n) :=
    normalizedExtension (Z p.1 ∘ splitState) (RegularData.packed (w, p.2.2))
  let a (p : P × (Coarse g n × Fine g n)) := p.2.1
  let U : Set (Coarse g n) := ambientChart (chart A.ρ)
  let W : Set (Fine g n) := ambientChart Set.univ
  have hU : IsOpen U := isOpen_ambientChart (isOpen_chart A.ρ)
  have hW : IsOpen W := isOpen_ambientChart isOpen_univ
  have hbase := A.baseKernel_smooth
  change ContinuousOn (fun p => iteratedFDeriv ℝ j (fun w => f p w * F p w) (a p)) _
  refine continuousOn_iterated_mul (f := f) (g := F) (a := a) ?_ ?_ ?_ ?_ j
  · intro p hp
    have hmem : p.2 ∈ U ×ˢ W := ⟨hp.2.1, ⟨hp.2.2.choose, trivial⟩⟩
    exact (hbase.contDiffAt ((hU.prod hW).mem_nhds hmem)).comp p.2.1
      (contDiffAt_id.prodMk contDiffAt_const)
  · intro p hp
    have hsm := (hZ p.1).contDiffAt ((stateChart_open A).mem_nhds
      (packed_mem A hp.2.1.choose hp.2.2))
    exact hsm.comp p.2.1
      (RegularData.packed_smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  · intro k
    exact (continuousOn_section_jet (hU.prod hW) hbase k).comp continuous_snd.continuousOn
      (fun _ hp => ⟨hp.2.1, ⟨hp.2.2.choose, trivial⟩⟩)
  · exact continuous_partial_partition A Z hZ hc


private theorem continuous_partial_kernel
    (hc : ∀ k : ℕ, ContinuousOn
      (fun p : P × ((g.X ⊕ g.Y) → Amb n) =>
        iteratedFDeriv ℝ k (normalizedExtension (Z p.1 ∘ splitState)) p.2)
      (T ×ˢ stateChart A)) (j : ℕ) :
    ContinuousOn (fun p : P × (Coarse g n × Fine g n) =>
      iteratedFDeriv ℝ j (fun w => familyKernel A Z hZ p.1 (w, p.2.2)) p.2.1)
      (T ×ˢ (ambientChart (chart A.ρ) ×ˢ ambientChart (univ : Set (Config g.X n)))) := by
  let U : Set (Coarse g n) := ambientChart (chart A.ρ)
  let V : Set (Fine g n) := ambientChart (chart A.t.τ)
  let W : Set (Fine g n) := ambientChart Set.univ
  let K := fun (p : P × (Coarse g n × Fine g n)) =>
    iteratedFDeriv ℝ j (fun w => familyKernel A Z hZ p.1 (w, p.2.2)) p.2.1
  have hU : IsOpen U := isOpen_ambientChart (isOpen_chart A.ρ)
  have hV : IsOpen V := isOpen_ambientChart (isOpen_chart A.t.τ)
  have hsub : V ⊆ W := fun _ hv => ⟨hv.choose, trivial⟩
  have hgood : ContinuousOn K (T ×ˢ (U ×ˢ V)) := by
    apply (continuous_partial_product A Z hZ hc j).congr
    intro p hp
    have heq : (fun w => familyKernel A Z hZ p.1 (w, p.2.2)) =ᶠ[𝓝 p.2.1]
        (fun w => A.baseKernel (w, p.2.2) *
          normalizedExtension (Z p.1 ∘ splitState) (RegularData.packed (w, p.2.2))) := by
      filter_upwards [hU.mem_nhds hp.2.1] with w hw
      exact A.kernel_withPartition (Z p.1) (hZ p.1) (w, p.2.2) hw.choose
    exact (heq.iteratedFDeriv ℝ j).eq_of_nhds
  intro p hp
  by_cases hf : p.2.2 ∈ V
  · refine (hgood p ⟨hp.1, hp.2.1, hf⟩).mono_of_mem_nhdsWithin ?_
    have hN := ((hU.prod hV).preimage continuous_snd).mem_nhds
      (show p.2 ∈ U ×ˢ V from ⟨hp.2.1, hf⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hN] with z hz hz'
    exact ⟨hz.1, hz'⟩
  · obtain ⟨N, hN, hNo, hpN⟩ := mem_nhds_iff.mp
      (A.kernel_eventually_zero hp.2.1 hp.2.2.choose hf)
    have hz (z : P × (Coarse g n × Fine g n)) (hzN : z.2 ∈ N) : K z = 0 := by
      have he : (fun w => familyKernel A Z hZ z.1 (w, z.2.2)) =ᶠ[𝓝 z.2.1]
          (fun _ => (0 : ℝ)) := by
        have hO := hNo.preimage (continuous_id.prodMk (continuous_const (y := z.2.2)))
        filter_upwards [hO.mem_nhds hzN] with x hx
        exact hN hx _ _
      change iteratedFDeriv ℝ j (fun w => familyKernel A Z hZ z.1 (w, z.2.2)) z.2.1 = 0
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
      simp
    apply ContinuousWithinAt.congr_of_eventuallyEq
      (continuousWithinAt_const (b := (0 : (Coarse g n) [×j]→L[ℝ] ℝ)))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((hNo.preimage continuous_snd).mem_nhds hpN)] with z hzN
      exact hz z hzN
    · exact hz p hpN


include hZ in
private theorem regular_partial_integral [FirstCountableTopology P] (hn : 0 < n)
    (hT : IsCompact T) (hc : ∀ k : ℕ, ContinuousOn
      (fun p : P × ((g.X ⊕ g.Y) → Amb n) =>
        iteratedFDeriv ℝ k (normalizedExtension (Z p.1 ∘ splitState)) p.2)
      (T ×ˢ stateChart A)) (v : Coarse g n) (hv : v ∈ ambientChart (chart A.ρ)) (j : ℕ) :
    ContinuousOn (fun θ => iteratedFDeriv ℝ j
      (normalizedExtension (g.regularFactor A.φ A.t A.b A.U A.S (Z θ))) v) T := by
  have := isProbabilityMeasure_sphUnif hn
  have hμ : IsProbabilityMeasure (productUnif g.X n) := by
    unfold productUnif
    infer_instance
  let H := fun (θ : P) (w : Coarse g n) (q : Config g.X n) =>
    familyKernel A Z hZ θ (w, fun x => (q x : Amb n))
  let U : Set (Coarse g n) := ambientChart (chart A.ρ)
  have hU : IsOpen U := isOpen_ambientChart (isOpen_chart A.ρ)
  have hs (θ : P) (_ : θ ∈ T) (q : Config g.X n) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => H θ w q) U :=
    ((A.withPartition (Z θ) (hZ θ)).kernel_smooth).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun w hw => ⟨hw, chart_ambient_coe _ (mem_univ q)⟩)
  have hcc (k : ℕ) : ContinuousOn
      (fun p : P × (Coarse g n × Config g.X n) =>
        iteratedFDeriv ℝ k (fun w => H p.1 w p.2.2) p.2.1) (T ×ˢ (U ×ˢ univ)) := by
    have hι : Continuous (fun q : Config g.X n => fun x => (q x : Amb n)) :=
      continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
    exact (continuous_partial_kernel A Z hZ hc k).comp
      (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (hι.comp (continuous_snd.comp continuous_snd)))).continuousOn
      (fun p hp => ⟨hp.1, hp.2.1, chart_ambient_coe _ (mem_univ p.2.2)⟩)
  refine (continuousOn_compact_integral_jet (μ := productUnif g.X n) hT hU hs hcc j v hv
    ).congr fun θ _ => ?_
  have he : normalizedExtension (g.regularFactor A.φ A.t A.b A.U A.S (Z θ)) =ᶠ[𝓝 v]
      (fun w => ∫ q, H θ w q ∂productUnif g.X n) := by
    filter_upwards [hU.mem_nhds hv] with w hw
    have hw' : w ∈ ambientChart (chart A.ρ) := hw
    rw [normalizedExtension_apply _ _ hw'.choose]
    simp_rw [H, familyKernel, (A.withPartition (Z θ) (hZ θ)).kernel_spin w hw'.choose]
    simp only [RegularData.withPartition]
    rw [integral_indicator (isOpen_chart A.t.τ).measurableSet]
    rfl
  exact (he.iteratedFDeriv ℝ j).eq_of_nhds

include hZ in
/-- The regular factor and its logarithm have parameter-continuous spin jets
when the partition has jointly continuous ambient jets. -/
theorem regular_trial_jets [FirstCountableTopology P] (hn : 0 < n)
    (hT : IsCompact T)
    (hc : ∀ k : ℕ, ContinuousOn
      (fun p : P × ((g.X ⊕ g.Y) → Amb n) =>
        iteratedFDeriv ℝ k (normalizedExtension (Z p.1 ∘ splitState)) p.2)
      (T ×ˢ stateChart A))
    (hpos : ∀ θ ∈ T, ∀ V ∈ chart A.ρ, 0 < g.regularFactor A.φ A.t A.b A.U A.S (Z θ) V)
    (V : Config g.Y n) (hV : V ∈ chart A.ρ) (j : ℕ)
    (I : Fin j → g.Y) (u : Fin j → Amb n) :
    ContinuousOn (fun θ => jet (g.regularFactor A.φ A.t A.b A.U A.S (Z θ)) V I u) T ∧
    ContinuousOn (fun θ => jet
      (fun w => -Real.log (g.regularFactor A.φ A.t A.b A.U A.S (Z θ) w) / A.b) V I u) T := by
  let v : Coarse g n := fun y => (V y : Amb n)
  have hv : v ∈ ambientChart (chart A.ρ) := chart_ambient_coe _ hV
  let R (θ : P) := normalizedExtension (g.regularFactor A.φ A.t A.b A.U A.S (Z θ))
  have hR (k : ℕ) : ContinuousOn (fun θ => iteratedFDeriv ℝ k (R θ) v) T :=
    regular_partial_integral A Z hZ hn hT hc v hv k
  let L : ℝ → ℝ := fun x => -Real.log x / A.b
  have hU : IsOpen (ambientChart (chart (R := g.coarse) (n := n) A.ρ)) :=
    isOpen_ambientChart (isOpen_chart A.ρ)
  have hsL : ContDiffOn ℝ (⊤ : ℕ∞) L (Ioi 0) :=
    ((((Real.contDiffOn_log (n := (⊤ : ℕ∞))).mono fun _ hr => ne_of_gt hr).neg).div_const _)
  have hp (θ : P) (hθ : θ ∈ T) : R θ v ∈ Ioi (0 : ℝ) := by
    change 0 < normalizedExtension (g.regularFactor A.φ A.t A.b A.U A.S (Z θ))
      (fun y => (V y : Amb n))
    rw [normalizedExtension_coe]
    exact hpos θ hθ V hV
  have hr0 : ContinuousOn (fun θ => R θ v) T :=
    ((continuous_eval_const (fun _ => 0)).comp_continuousOn (hR 0)).congr
      (fun θ _ => (iteratedFDeriv_zero_apply (fun _ => 0)).symm)
  have hLc (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k L) (Ioi 0) := by
    refine (hsL.continuousOn_iteratedFDerivWithin
      (by simp : (k : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)) isOpen_Ioi.uniqueDiffOn).congr fun x hx => ?_
    exact (iteratedFDerivWithin_of_isOpen k isOpen_Ioi hx).symm
  have hL := continuousOn_iterated_comp (a := fun _ : P => v) (f := R) (g := fun _ => L)
    (fun θ _ => ((A.withPartition (Z θ) (hZ θ)).regular_smooth hn).contDiffAt (hU.mem_nhds hv))
    (fun θ hθ => hsL.contDiffAt (isOpen_Ioi.mem_nhds (hp θ hθ)))
    hR (fun k => (hLc k).comp hr0 hp) j
  let w : Fin j → Coarse g n := fun k => Pi.single (I k) (u k)
  refine ⟨(continuous_eval_const w).comp_continuousOn (hR j),
    ((continuous_eval_const w).comp_continuousOn hL).congr fun θ _ => ?_⟩
  have he : normalizedExtension
      (fun v' => L (g.regularFactor A.φ A.t A.b A.U A.S (Z θ) v')) =ᶠ[𝓝 v] (L ∘ R θ) := by
    filter_upwards [hU.mem_nhds hv] with v' hv'
    simp only [R, Function.comp_apply, normalizedExtension_apply _ _ hv'.choose]
  exact congrArg (fun M => M w) ((he.iteratedFDeriv ℝ j).eq_of_nhds)

end

end SigmaModel.HistoryTrialRegular
