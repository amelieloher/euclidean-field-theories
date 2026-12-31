module

public import KPZ.Statements.Strong.BoxPlane
public import KPZ.Statements.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Sec10.Boxes.Confinement

/-!
# The `L¹` step of the proof of Corollary 7.3 of paper 2

Proof of `KPZ.Strong.TorusPlaneL1.Stmt`. With `E` the set of paths that stay in the disk of radius
`l/4` during `I ∩ [s,t]`, the restricted mass is the mass with the path factor `1_E`, whose mean
is `P^{x,y}_{s,t}[E]` (`pathMassMean`: each weight has mean one). The two masses have mean one
(`Foundations.MassMeanOne`), both lie above the common restricted mass, and so
`E|M^{(l)} - M| ≤ E[M^{(l)} - M_E] + E[M - M_E] = 2 P^{x,y}_{s,t}[Eᶜ]`. The exit probability tends
to zero as the radius grows, by continuity of the measure from above: a continuous path is bounded
on the compact `[s,t]`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Strong

/-- An active set is measurable and bounded. -/
public theorem measurableSet_and_isBounded_of_isActiveSet {I : Set ℝ} (hI : IsActiveSet I) :
    MeasurableSet I ∧ Bornology.IsBounded I := by
  obtain ⟨J, hJ, rfl⟩ := hI
  exact ⟨MeasurableSet.sUnion J.finite_toSet.countable (fun K hK => (hJ K hK).1.measurableSet),
    (Bornology.isBounded_sUnion J.finite_toSet).2 (fun K hK => (hJ K hK).2)⟩

/-- A closed interval is an active set. -/
public theorem isActiveSet_Icc (a b : ℝ) : IsActiveSet (Icc a b) := by
  classical
  refine ⟨{Icc a b}, ?_, by simp⟩
  intro K hK
  rw [Finset.mem_singleton.mp hK]
  exact ⟨ordConnected_Icc, isCompact_Icc.isBounded⟩

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]

/-- The restricted mass is the mass with the path factor `1_E`. -/
public theorem restrictedMass_eq_pathMass (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (B : Set Plane) :
    restrictedMass η d v ξ I s t ν B =
      pathMass η d v ξ I s t ν ({X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B}.indicator 1) := by
  classical
  funext ω
  unfold restrictedMass pathMass
  refine lintegral_congr fun z => lintegral_congr fun X => ?_
  rw [Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- The mean of the restricted mass of a Dirac law of ends is the bridge probability of staying. -/
public theorem lintegral_restrictedMass (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) {I : Set ℝ} (hI : IsActiveSet I)
    (x y : Plane) {B : Set Plane} (hB : IsClosed B) :
    Measurable (restrictedMass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) B) ∧
    ∫⁻ ω, restrictedMass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) B ω ∂P =
      bridge s t x y {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B} := by
  obtain ⟨hIm, hIb⟩ := measurableSet_and_isBounded_of_isActiveSet hI
  set E := {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B}
  have hE : MeasurableSet E := measurableSet_setOf_mem_tube _ _ (fun _ => hB)
  have hG : Measurable (E.indicator (1 : Path → ℝ≥0∞)) := measurable_one.indicator hE
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  rw [restrictedMass_eq_pathMass]
  refine ⟨Foundations.Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry hIm
    s t _ hG, ?_⟩
  rw [pathMassMean η d v l hd hv hdl Ω P ξ hξ s t hst I hIm hIb (Measure.dirac (x, y))
    inferInstance _ hG, lintegral_dirac, lintegral_indicator_one hE]

/-- `|a - b| ≤ (a - R) + (b - R)` for `R ≤ a, b < ∞`, in `ℝ≥0∞`. -/
public theorem ofReal_abs_toReal_sub_le {a b R : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hRa : R ≤ a)
    (hRb : R ≤ b) : ENNReal.ofReal |a.toReal - b.toReal| ≤ (a - R) + (b - R) := by
  have hR : R ≠ ⊤ := ne_top_of_le_ne_top ha hRa
  have h1 : (a - R).toReal = a.toReal - R.toReal := ENNReal.toReal_sub_of_le hRa ha
  have h2 : (b - R).toReal = b.toReal - R.toReal := ENNReal.toReal_sub_of_le hRb hb
  have hRa' : R.toReal ≤ a.toReal := ENNReal.toReal_mono ha hRa
  have hRb' : R.toReal ≤ b.toReal := ENNReal.toReal_mono hb hRb
  rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top ha), ← ENNReal.ofReal_toReal
    (ENNReal.sub_ne_top hb), ← ENNReal.ofReal_add (by rw [h1]; linarith) (by rw [h2]; linarith),
    h1, h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_le]
  constructor <;> linarith

/-- The first conjunct of `TorusPlaneL1.Stmt`: `E|M^{(l)} - M| ≤ 2 P^{x,y}_{s,t}[exit]`. -/
public theorem lintegral_abs_mass_sub_le (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξl : NoiseSpace l → Ω → ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξl : IsRegularWhiteNoise l ξl P)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s < t) {I : Set ℝ} (hI : IsActiveSet I)
    (x y : Plane) {B : Set Plane} (hB : IsClosed B)
    (hcouple : restrictedMass η d v ξl I s t (Kernel.const Ω (Measure.dirac (x, y))) B =ᵐ[P]
      restrictedMass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) B) :
    ∫⁻ ω, ENNReal.ofReal |(mass η d v ξl I s t (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal -
        (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal| ∂P ≤
      2 * bridge s t x y {X | ∃ r ∈ I ∩ Icc s t, X r ∉ B} := by
  obtain ⟨hIm, -⟩ := measurableSet_and_isBounded_of_isActiveSet hI
  set ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (x, y))
  set E := {X : Path | ∀ r ∈ I ∩ Icc s t, X r ∈ B}
  have hE : MeasurableSet E := measurableSet_setOf_mem_tube _ _ (fun _ => hB)
  have hEc : {X : Path | ∃ r ∈ I ∩ Icc s t, X r ∉ B} = Eᶜ := by
    ext X
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨r, hr, hXr⟩ h
      exact hXr (h r hr)
    · intro h
      by_contra h'
      exact h fun r hr => by
        by_contra hXr
        exact h' ⟨r, hr, hXr⟩
  obtain ⟨hma, -, hfa, hone_a⟩ := Rough.det_mass_facts (η := η) hd hv hdl hξl.toIsWhiteNoise
    hIm hst (x, y)
  obtain ⟨hmb, -, hfb, hone_b⟩ := Rough.det_mass_facts (η := η) hd hv le_top hξ.toIsWhiteNoise
    hIm hst (x, y)
  obtain ⟨hRam, hRa⟩ := lintegral_restrictedMass (η := η) hd hv hdl hξl hst hI x y hB
  obtain ⟨hRbm, hRb⟩ := lintegral_restrictedMass (η := η) hd hv le_top hξ hst hI x y hB
  have hfin : bridge s t x y E ≠ ⊤ := measure_ne_top _ _
  have hsub (M R : Ω → ℝ≥0∞) (hR : Measurable R) (hRle : ∀ ω, R ω ≤ M ω)
      (hM : ∫⁻ ω, M ω ∂P = 1) (hRi : ∫⁻ ω, R ω ∂P = bridge s t x y E) :
      ∫⁻ ω, M ω - R ω ∂P = bridge s t x y Eᶜ := by
    rw [lintegral_sub hR (by rw [hRi]; exact hfin) (Eventually.of_forall hRle), hM, hRi,
      prob_compl_eq_one_sub hE]
  have h1 := hsub _ _ hRam (fun ω => Boxes.restricted_le_mass ω) hone_a hRa
  have h2 := hsub _ _ hRbm (fun ω => Boxes.restricted_le_mass ω) hone_b hRb
  have h12 : bridge s t x y Eᶜ + bridge s t x y Eᶜ =
      ∫⁻ ω, mass η d v ξl I s t ν ω - restrictedMass η d v ξl I s t ν B ω ∂P +
        ∫⁻ ω, mass η d v ξ I s t ν ω - restrictedMass η d v ξ I s t ν B ω ∂P := by
    rw [h1, h2]
  rw [hEc, two_mul, h12]
  refine (lintegral_mono_ae ?_).trans
    (lintegral_add_left' (hma.sub hRam).aemeasurable _).le
  filter_upwards [hfa, hfb, hcouple] with ω ha hb hc
  have hRa' : restrictedMass η d v ξl I s t ν B ω ≤ mass η d v ξl I s t ν ω :=
    Boxes.restricted_le_mass ω
  have hRb' : restrictedMass η d v ξ I s t ν B ω ≤ mass η d v ξ I s t ν ω :=
    Boxes.restricted_le_mass ω
  have h := ofReal_abs_toReal_sub_le ha hb hRa' (hc ▸ hRb')
  refine h.trans_eq ?_
  rw [Pi.sub_apply, hc]

/-- The second conjunct of `TorusPlaneL1.Stmt`: the bridge leaves the disk of radius `R` during
`[s,t]` with a probability that tends to zero. -/
public theorem bridge_exit_small (s t : ℝ) (x y : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      bridge s t x y {X | ∃ r ∈ Icc s t, X r ∉ Metric.closedBall (0 : Plane) R} ≤
        ENNReal.ofReal ε := by
  let S : ℕ → Set Path := fun n => {X | ∃ r ∈ Icc s t, X r ∉ Metric.closedBall (0 : Plane) n}
  have hS : ∀ n, MeasurableSet (S n) := by
    intro n
    have h : S n = {X : Path | ∀ r ∈ Icc s t, X r ∈ Metric.closedBall (0 : Plane) n}ᶜ := by
      ext X
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop]
    rw [h]
    exact (measurableSet_setOf_mem_tube _ _ (fun _ => Metric.isClosed_closedBall)).compl
  have hanti : Antitone S := by
    intro n m hnm X hX
    obtain ⟨r, hr, hXr⟩ := hX
    refine ⟨r, hr, fun h => hXr (Metric.closedBall_subset_closedBall ?_ h)⟩
    exact_mod_cast hnm
  have hempty : (⋂ n, S n) = ∅ := by
    ext X
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (X.continuous.continuousOn : ContinuousOn X (Icc s t))
    obtain ⟨n, hn⟩ := exists_nat_ge M
    refine ⟨n, fun hX => ?_⟩
    obtain ⟨r, hr, hXr⟩ := hX
    exact hXr (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hM r hr).trans hn)
  have ht := tendsto_measure_iInter_atTop (μ := bridge s t x y)
    (fun n => (hS n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
  refine ⟨N, fun R hR => ?_⟩
  refine (measure_mono fun X hX => ?_).trans (hN N le_rfl).le
  obtain ⟨r, hr, hXr⟩ := hX
  exact ⟨r, hr, fun h => hXr (Metric.closedBall_subset_closedBall hR h)⟩

/-- **The `L¹` step of the proof of Corollary 7.3 of paper 2.** -/
public theorem torusPlaneL1 : TorusPlaneL1.Stmt := by
  refine ⟨?_, fun s t x y ε hε => bridge_exit_small s t x y hε⟩
  intro η d v l hd hv hdl _ Ω _ P _ ξl ξ hξl hξ s t hst I hI x y ν B hc
  exact lintegral_abs_mass_sub_le hd hv hdl hξl hξ hst hI x y Metric.isClosed_closedBall hc

end KPZ.Strong
