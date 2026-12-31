module

public import KPZ.Proofs.Foundations.LinearField.Tests
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
Measurability of continuous reconstruction and spatial norms.
The reconstruction uses the dense evaluation embedding.
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Topology

namespace KPZ.Foundations.LinearField

private noncomputable def reconstruct {E : Type} [TopologicalSpace E] [Zero E]
    (f : Plane → E) : C(Plane, E) :=
  open Classical in
  if h : ∃ g : C(Plane, E), ∀ n, g (denseSeq Plane n) = f (denseSeq Plane n)
  then h.choose else 0

private theorem reconstruct_continuous {E : Type} [TopologicalSpace E] [T2Space E] [Zero E]
    {f : Plane → E} (hf : Continuous f) : ⇑(reconstruct f) = f := by
  classical
  have h : ∃ g : C(Plane, E), ∀ n, g (denseSeq Plane n) = f (denseSeq Plane n) :=
    ⟨⟨f, hf⟩, fun _ => rfl⟩
  rw [reconstruct, dite_eq_left h]
  exact h.choose.continuous.ext_on (denseRange_denseSeq Plane) hf
    (by rintro _ ⟨n, rfl⟩; exact h.choose_spec n)

private theorem measurable_reconstruct {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace A] {f : A → Plane → E}
    (hf : ∀ x, Measurable[(inferInstance : MeasurableSpace A), borel E] (fun a => f a x)) :
    Measurable[(inferInstance : MeasurableSpace A), borel C(Plane, E)] (fun a => reconstruct (f a)) := by
  classical
  let : MeasurableSpace E := borel _
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace C(Plane, E) := borel _
  let : BorelSpace C(Plane, E) := ⟨rfl⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : PolishSpace C(Plane, E) :=
    { toSecondCountableTopology := inferInstance, toIsCompletelyMetrizableSpace := inferInstance }
  let ev (g : C(Plane, E)) (i : ℕ) := g (denseSeq Plane i)
  have he : MeasurableEmbedding ev :=
    (Measurable.of_eval fun i => ContinuousMap.measurable_eval (denseSeq Plane i)).measurableEmbedding
      (fun g h hEq => ContinuousMap.ext fun y => congrFun
        (g.continuous.ext_on (denseRange_denseSeq Plane) h.continuous
          (by rintro _ ⟨i, rfl⟩; exact congrFun hEq i)) y)
  let F (a : A) (i : ℕ) := f a (denseSeq Plane i)
  have hF : Measurable F := Measurable.of_eval fun i => hf _
  change Measurable (fun a => reconstruct (f a))
  apply he.measurable_comp_iff.mp
  have heq : ev ∘ (fun a => reconstruct (f a)) = (F ⁻¹' range ev).indicator F := by
    funext a
    by_cases ha : ∃ g : C(Plane, E), ∀ i, g (denseSeq Plane i) = f a (denseSeq Plane i)
    · rw [indicator_of_mem (show a ∈ F ⁻¹' range ev from ⟨ha.choose, funext ha.choose_spec⟩)]
      exact congrArg ev (dite_eq_left ha) |>.trans (funext ha.choose_spec)
    · rw [indicator_of_notMem (show a ∉ F ⁻¹' range ev from
        fun ⟨g, hg⟩ => ha ⟨g, congrFun hg⟩)]
      exact congrArg ev (dite_eq_right ha)
  rw [heq]
  exact hF.indicator (hF he.measurableSet_range)

private theorem measurable_noiseSpace_of_edist {A : Type} [MeasurableSpace A] {l : ℝ≥0∞}
    {f : A → NoiseSpace l} (hf : ∀ g, Measurable (fun a => edist (f a) g)) : Measurable f := by
  let : SigmaFinite (spaceTimeMeasure l) := by unfold spaceTimeMeasure; infer_instance
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (NoiseSpace l) := Lp.SecondCountableTopology
  let B := {s : Set (NoiseSpace l) | ∃ g r, s = Metric.eball g r}
  have hB : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨_, _, h⟩ => h ▸ Metric.isOpen_eball) ?_
    intro g s hg hs
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hg)
    exact ⟨Metric.ball g r, ⟨g, ENNReal.ofReal r, Metric.eball_ofReal.symm⟩,
      Metric.mem_ball_self hr, hsub⟩
  rw [BorelSpace.measurable_eq (α := NoiseSpace l), hB.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨g, r, rfl⟩
  exact measurableSet_lt (hf g) measurable_const

private theorem measurable_toNoiseSpace {A : Type} [MeasurableSpace A] {l : ℝ≥0∞}
    {f : A → (ℝ × Plane) → ℝ} (hf : Measurable (Function.uncurry f))
    (h : ∀ a, MemLp (f a) 2 (spaceTimeMeasure l)) :
    Measurable (fun a => (h a).toLp (f a)) := by
  let : SigmaFinite (spaceTimeMeasure l) := by unfold spaceTimeMeasure; infer_instance
  apply measurable_noiseSpace_of_edist
  intro g
  let H : A × (ℝ × Plane) → ℝ := fun p => f p.1 p.2 - g p.2
  have hH : Measurable H := hf.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have hI : Measurable (fun a => ∫⁻ p, ‖H (a, p)‖ₑ ^ (2 : ℝ) ∂spaceTimeMeasure l) :=
    (hH.enorm.pow_const _).lintegral_prod_right'
  have he (a : A) : edist ((h a).toLp (f a)) g =
      (∫⁻ p, ‖H (a, p)‖ₑ ^ (2 : ℝ) ∂spaceTimeMeasure l) ^ (1 / (2 : ℝ)) := by
    rw [Lp.edist_def,
      eLpNorm_congr_ae ((h a).coeFn_toLp.sub EventuallyEq.rfl),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    · simp only [ENNReal.toReal_ofNat, H, Pi.sub_apply]
    · exact (h a).aestronglyMeasurable.sub (Lp.aestronglyMeasurable g)
  simp_rw [he]
  exact hI.pow_const _

/-- Exact joint measurability of the defined height, using all dense evaluations. -/
public theorem measurable_stationaryHeatHeight {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d N : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l)
    (hlt : l < ⊤) (hN : 0 < N) : Measurable (Function.uncurry (stationaryHeatHeight η d N ξ)) := by
  classical
  let f (z : ℝ × Ω) (x : Plane) :=
    ξ ((profile_memLp η hd hd₁ hl hlt hN z.1 x).toLp _) z.2
  have hf (x : Plane) : Measurable (fun z => f z x) := by
    have ht := measurable_toNoiseSpace (measurable_profile η hd hd₁ hl hlt hN x)
      (fun t => profile_memLp η hd hd₁ hl hlt hN t x)
    exact hξ.measurable_uncurry.comp ((ht.comp measurable_fst).prodMk measurable_snd)
  have he : Function.uncurry (stationaryHeatHeight η d N ξ) = fun z => reconstruct (f z) := by
    funext z
    change stationaryHeatHeight η d N ξ z.1 z.2 = _
    rw [stationaryHeatHeight]
    simp_rw [dite_eq_left (profile_memLp η hd hd₁ hl hlt hN z.1 _)]
    rfl
  rw [he]
  exact measurable_reconstruct hf

private abbrev Jet (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => Plane) ℝ

private theorem finiteDimensional_jet (n : ℕ) : FiniteDimensional ℝ (Jet n) := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ Plane ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  | succ n ih =>
    let := ih
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Plane) ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

private theorem measurable_jet_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Ω → Height} (hL : Measurable L) (hs : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (L ω : Plane → ℝ))
    (n : ℕ) :
    ∃ G : Ω → C(Plane, Jet n),
      Measurable[(inferInstance : MeasurableSpace Ω), borel C(Plane, Jet n)] G ∧
        ∀ᵐ ω ∂P, ⇑(G ω) = iteratedFDeriv ℝ n (L ω) := by
  induction n with
  | zero =>
    let : FiniteDimensional ℝ (Jet 0) := finiteDimensional_jet 0
    let G (ω : Ω) := reconstruct (iteratedFDeriv ℝ 0 (L ω))
    refine ⟨G, measurable_reconstruct (fun x => ?_), ?_⟩
    · let : MeasurableSpace (Jet 0) := borel _
      let : BorelSpace (Jet 0) := ⟨rfl⟩
      simp only [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).symm.continuous.measurable.comp
        ((ContinuousMap.measurable_eval x).comp hL)
    · filter_upwards [hs] with ω hω
      exact reconstruct_continuous (hω.continuous_iteratedFDeriv (by simp))
  | succ n ih =>
    obtain ⟨F, hF, hFe⟩ := ih
    let : FiniteDimensional ℝ (Jet n) := finiteDimensional_jet n
    let : FiniteDimensional ℝ (Jet (n+1)) := finiteDimensional_jet (n+1)
    let : MeasurableSpace (Jet n) := borel _
    let : BorelSpace (Jet n) := ⟨rfl⟩
    let : MeasurableSpace (Plane →L[ℝ] Jet n) := borel _
    let : BorelSpace (Plane →L[ℝ] Jet n) := ⟨rfl⟩
    let : MeasurableSpace (Jet (n+1)) := borel _
    let : BorelSpace (Jet (n+1)) := ⟨rfl⟩
    let : MeasurableSpace C(Plane, Jet n) := borel _
    let : BorelSpace C(Plane, Jet n) := ⟨rfl⟩
    let : CompleteSpace (Jet n) := FiniteDimensional.complete ℝ _
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Plane) ℝ).symm
    let g (ω : Ω) (x : Plane) := e (fderiv ℝ (F ω) x)
    refine ⟨fun ω => reconstruct (g ω), measurable_reconstruct (fun x => ?_), ?_⟩
    · have hcont : Continuous (fun p : C(Plane, Jet n) × Plane => p.1 p.2) := by fun_prop
      have hm := measurable_fderiv_with_param (𝕜 := ℝ) (f := fun f : C(Plane, Jet n) => ⇑f)
        hcont
      exact e.continuous.measurable.comp (hm.comp (hF.prodMk measurable_const))
    · filter_upwards [hFe, hs] with ω hω hcont
      have he : g ω = iteratedFDeriv ℝ (n + 1) (L ω) := by
        funext x
        dsimp only [g, e]
        rw [hω, iteratedFDeriv_succ_eq_comp_left]
        rfl
      rw [he]
      exact reconstruct_continuous (hcont.continuous_iteratedFDeriv (by simp))

/-- The spatial supremum norm is measurable almost surely on smooth heights. -/
public theorem aemeasurable_spatialCnNorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Ω → Height} (hL : Measurable L)
    (hs : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (L ω : Plane → ℝ)) (j : ℕ) :
    AEMeasurable (fun ω => spatialCnNorm j (L ω)) P := by
  choose G hG hGe using measurable_jet_version hL hs
  have hm : Measurable (fun ω => ⨆ i : Fin (j+1), ⨆ n, ‖G (i : ℕ) ω (denseSeq Plane n)‖ₑ) := by
    refine Measurable.iSup fun i => Measurable.iSup fun n => ?_
    let : MeasurableSpace (Jet (i : ℕ)) := borel _
    let : BorelSpace (Jet (i : ℕ)) := ⟨rfl⟩
    let : MeasurableSpace C(Plane, Jet (i : ℕ)) := borel _
    let : BorelSpace C(Plane, Jet (i : ℕ)) := ⟨rfl⟩
    exact ((ContinuousMap.measurable_eval _).comp (hG i)).enorm
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_all_iff.2 hGe] with ω hω
  unfold spatialCnNorm
  congr 1
  funext i
  rw [← hω (i : ℕ)]
  apply le_antisymm
  · exact iSup_le fun n => le_iSup (fun x => ‖G (i : ℕ) ω x‖ₑ) _
  · apply iSup_le
    intro x
    have hc : IsClosed {y : Plane | ‖G (i : ℕ) ω y‖ₑ ≤
        ⨆ n, ‖G (i : ℕ) ω (denseSeq Plane n)‖ₑ} :=
      isClosed_le (continuous_enorm.comp (G (i : ℕ) ω).continuous) continuous_const
    exact (denseRange_denseSeq Plane).induction_on x hc
      (fun n => le_iSup (fun n => ‖G (i : ℕ) ω (denseSeq Plane n)‖ₑ) n)

end KPZ.Foundations.LinearField
