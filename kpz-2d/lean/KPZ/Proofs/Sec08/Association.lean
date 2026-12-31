module

public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Sec08.Association.Cells
import KPZ.Proofs.Sec08.Association.Projection
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Foundations.Probability.Freezing
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Association of increasing white-noise observables

Lemma 8.10. Condition on finite cell
coordinates, pass to the limit by martingale convergence, and use truncation
for the two integrability alternatives. The conditional versions freeze the
independent coordinates and use the square moments inside the frozen laws.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace BigOperators Topology

namespace KPZ

/-- The sub-σ-algebra of ambient measurable events with a version in `G`. -/
@[instance_reducible]
private def eventVersions {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[mΩ] A ∧ ∃ B, MeasurableSet[G] B ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨@MeasurableSet.empty Ω mΩ, ∅, @MeasurableSet.empty Ω G, EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro _ ⟨hA, B, hB, he⟩
    exact ⟨hA.compl, Bᶜ, hB.compl, he.compl⟩
  measurableSet_iUnion := by
    intro A hA
    choose B hB he using fun n => (hA n).2
    exact ⟨MeasurableSet.iUnion (fun n => (hA n).1), ⋃ n, B n,
      MeasurableSet.iUnion hB, EventuallyEqSet.countable_iUnion he⟩

private theorem le_eventVersions {Ω : Type} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (hG : G ≤ mΩ) : G ≤ eventVersions G P :=
  fun A hA => ⟨hG A hA, A, hA, EventuallyEq.rfl⟩

private theorem eventVersions_mono {Ω : Type} {G L : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (h : G ≤ eventVersions L P) :
    eventVersions G P ≤ eventVersions L P := by
  rintro A ⟨hA, B, hB, hAB⟩
  obtain ⟨_, C, hC, hBC⟩ := h B hB
  exact ⟨hA, C, hC, hAB.trans hBC⟩

private theorem measurable_eventVersions {Ω C : Type} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace C] {P : Measure Ω} {f g : Ω → C}
    (hf : Measurable f) (hg : Measurable[G] g) (he : f =ᵐ[P] g) :
    Measurable[eventVersions G P] f := fun B hB =>
  ⟨hf hB, g ⁻¹' B, hg hB, he.mono fun _ hw => congrArg (· ∈ B) hw⟩

private theorem condExp_eventVersions {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {F : Ω → ℝ} (hF : Integrable F P) :
    condExp G P F =ᵐ[P] condExp (eventVersions G P) P F := by
  have hL : eventVersions G P ≤ mΩ := fun _ h => h.1
  refine ae_eq_condExp_of_forall_setIntegral_eq hL hF
    (fun s _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono (le_eventVersions hG)).aestronglyMeasurable
  intro s hs _
  obtain ⟨_, t, ht, he⟩ := hs
  rw [Measure.restrict_congr_set he, setIntegral_condExp hG hF ht]

private theorem cell_sum_eval {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {n : ℕ} (e : Fin n → NoiseSpace l) (d : Fin n → ℝ) :
    ξ (∑ i, d i • e i) =ᵐ[P] fun ω => ∑ i, d i * ξ (e i) ω := by
  let L := Foundations.Noise.whiteNoiseToL2 hξ
  refine (Foundations.Noise.whiteNoiseToL2_ae_eval hξ _).symm.trans ?_
  change ⇑(L (∑ i, d i • e i)) =ᵐ[P] _
  rw [map_sum]
  simp only [map_smul]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hi (i : Fin n) : ⇑(d i • L (e i)) =ᵐ[P] fun ω => d i * ξ (e i) ω :=
    (Lp.coeFn_smul _ _).trans ((Foundations.Noise.whiteNoiseToL2_ae_eval hξ (e i)).mono
      fun ω hw => congrArg (d i * ·) hw)
  filter_upwards [ae_all_iff.2 hi] with ω hw
  exact Finset.sum_congr rfl fun i _ => hw i

private theorem noise_aeStronglyMeasurable_of_dense {l : ℝ≥0∞} {Ω : Type}
    {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (hL : L ≤ mΩ)
    {N : ℕ → ℕ} (e : ∀ n, Fin (N n) → NoiseSpace l)
    (he : Dense (Submodule.span ℝ (⋃ n, range (e n)) : Set (NoiseSpace l)))
    (hm : ∀ n i, Measurable[L] (ξ (e n i))) (h : NoiseSpace l) :
    AEStronglyMeasurable[L] (ξ h) P := by
  let T := Foundations.Noise.whiteNoiseToL2 hξ
  let W := (lpMeas ℝ ℝ L 2 P).comap T.toLinearMap
  have hclosed : IsClosed (W : Set (NoiseSpace l)) :=
    (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) hL).preimage T.continuous
  have hsub : Submodule.span ℝ (⋃ n, range (e n)) ≤ W := by
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨n, i, rfl⟩ := mem_iUnion.mp hf
    change T (e n i) ∈ lpMeas ℝ ℝ L 2 P
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr ((hm n i).stronglyMeasurable.aestronglyMeasurable.congr
      (Foundations.Noise.whiteNoiseToL2_ae_eval hξ (e n i)).symm)
  have hh : h ∈ W := closure_minimal hsub hclosed (he h)
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp (show T h ∈ lpMeas ℝ ℝ L 2 P from hh)).congr
    (Foundations.Noise.whiteNoiseToL2_ae_eval hξ h)

private theorem measurable_version_of_noise {l : ℝ≥0∞} {Ω : Type} {L : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    (hm : ∀ h, AEStronglyMeasurable[L] (ξ h) P)
    {F : Ω → ℝ} (hF : IsNondecreasingInNoise ξ P F) :
    AEStronglyMeasurable[L] F P := by
  obtain ⟨h, φ, hφ, hEq, _⟩ := hF
  let f (k : ℕ) := (hm (h k)).mk (ξ (h k))
  have hf : Measurable[L] (fun ω k => f k ω) := by
    let : MeasurableSpace Ω := L
    exact Measurable.of_eval fun k => (hm (h k)).stronglyMeasurable_mk.measurable
  refine ⟨fun ω => φ (fun k => f k ω), (hφ.comp hf).stronglyMeasurable, ?_⟩
  filter_upwards [hEq, ae_all_iff.2 fun k => (hm (h k)).ae_eq_mk] with ω hω hξ
  exact hω.trans (congrArg φ (funext hξ))

private theorem association_bounded {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {F G : Ω → ℝ} (hF : IsNondecreasingInNoise ξ P F)
    (hG : IsNondecreasingInNoise ξ P G) {K : ℝ}
    (hbF : ∀ᵐ ω ∂P, ‖F ω‖ ≤ K) (hbG : ∀ᵐ ω ∂P, ‖G ω‖ ≤ K) :
    (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P) ≤ ∫ ω, F ω * G ω ∂P := by
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  obtain ⟨N, e, he, hePos, hnested, hdense⟩ := exists_increasing_cell_coordinates (spaceTimeMeasure l)
  let Y (n : ℕ) (ω : Ω) (i : Fin (N n)) := ξ (e n i) ω
  let raw (n : ℕ) := MeasurableSpace.comap (Y n) inferInstance
  have hY (n : ℕ) : Measurable (Y n) :=
    Measurable.of_eval fun i => Foundations.Noise.measurable_eval hξ (e n i)
  have hraw (n : ℕ) : raw n ≤ mΩ := (hY n).comap_le
  have hcoord (n : ℕ) (i : Fin (N n)) : Measurable[raw n] (ξ (e n i)) := by
    have hm : Measurable[raw n] (Y n) := Measurable.of_comap_le
      (show MeasurableSpace.comap (Y n) inferInstance ≤ raw n from le_rfl)
    exact (measurable_pi_apply i).comp hm
  let ℱ : Filtration ℕ mΩ :=
    ⟨fun n => eventVersions (raw n) P, by
      intro m n hmn
      apply eventVersions_mono
      apply Measurable.comap_le
      let : MeasurableSpace Ω := eventVersions (raw n) P
      apply Measurable.of_eval
      intro i
      obtain ⟨d, hd⟩ := hnested m n hmn i
      have hsum : (fun ω => Y m ω i) =ᵐ[P] fun ω => ∑ j, d j * Y n ω j := by
        let : MeasurableSpace Ω := mΩ
        change ξ (e m i) =ᵐ[P] _
        rw [hd]
        exact cell_sum_eval hξ (e n) d
      have hsumMeas : Measurable[raw n] (fun ω => ∑ j, d j * Y n ω j) := by
        let : MeasurableSpace Ω := raw n
        exact Finset.measurable_sum _ fun j _ => measurable_const.mul (hcoord n j)
      exact measurable_eventVersions (mΩ := mΩ) ((measurable_pi_apply i).comp (hY m)) hsumMeas hsum,
      fun _ _ h => h.1⟩
  let L : MeasurableSpace Ω := ⨆ n, ℱ n
  let : MeasurableSpace Ω := mΩ
  have hL : L ≤ mΩ := iSup_le ℱ.le
  have evalMeas := noise_aeStronglyMeasurable_of_dense hξ hL e hdense
    (fun n i => (hcoord n i).mono ((le_eventVersions (hraw n)).trans (le_iSup ℱ n)) le_rfl)
  have fMeas := measurable_version_of_noise evalMeas hF
  have gMeas := measurable_version_of_noise evalMeas hG
  have IF : Integrable F P := .of_bound (fMeas.mono hL) K hbF
  have IG : Integrable G P := .of_bound (gMeas.mono hL) K hbG
  have conv {W : Ω → ℝ} (hW : AEStronglyMeasurable[L] W P) (iW : Integrable W P) :
      ∀ᵐ ω ∂P, Tendsto (fun n => condExp (ℱ n) P W ω) atTop (𝓝 (W ω)) := by
    have hlim := (iW.congr hW.ae_eq_mk).tendsto_ae_condExp (ℱ := ℱ) hW.stronglyMeasurable_mk
    filter_upwards [hlim, hW.ae_eq_mk,
      ae_all_iff.2 (fun n => condExp_congr_ae (m := ℱ n) hW.ae_eq_mk)] with ω hω eq heq
    simpa only [← eq, ← heq] using hω
  have hlim :
      Tendsto (fun n => ∫ ω, condExp (ℱ n) P F ω * condExp (ℱ n) P G ω ∂P) atTop
        (𝓝 (∫ ω, F ω * G ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K * K)
      (fun _ => integrable_condExp.aestronglyMeasurable.mul integrable_condExp.aestronglyMeasurable)
      (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ n) hbF,
        ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ n) hbG] with ω hωF hωG
      rw [norm_mul]
      exact mul_le_mul hωF hωG (norm_nonneg _) ((norm_nonneg _).trans hωF)
    · filter_upwards [conv fMeas IF, conv gMeas IG] with ω hωF hωG
      exact hωF.mul hωG
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n => ?_)
  have heq : (fun ω => condExp (raw n) P F ω * condExp (raw n) P G ω) =ᵐ[P]
      fun ω => condExp (ℱ n) P F ω * condExp (ℱ n) P G ω :=
    (condExp_eventVersions (hraw n) IF).mul (condExp_eventVersions (hraw n) IG)
  change (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P) ≤
    ∫ ω, condExp (ℱ n) P F ω * condExp (ℱ n) P G ω ∂P
  rw [← integral_congr_ae heq]
  exact association_finite_projection hξ (he n) (hePos n) hF hG hbF hbG

private def clip (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private theorem clip_bound (n : ℕ) (x : ℝ) :
    ‖clip n x‖ ≤ min (n : ℝ) ‖x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, le_min_iff]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hn).trans hn) (min_le_left _ _)⟩
  · rw [abs_le]
    exact ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hn)
      (neg_abs_le x)), max_le ((neg_nonpos.mpr hn).trans (abs_nonneg x))
      ((min_le_right _ _).trans (le_abs_self x))⟩

private theorem clip_tendsto (x : ℝ) : Tendsto (fun n => clip n x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨m, hm⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := hm.trans (Nat.cast_le.mpr hn)
  rw [clip, min_eq_right ((le_abs_self x).trans h), max_eq_right (abs_le.mp h).1]

private theorem clip_nondecreasing {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {F : Ω → ℝ}
    (hF : IsNondecreasingInNoise ξ P F) (n : ℕ) :
    IsNondecreasingInNoise ξ P (fun ω => clip n (F ω)) := by
  obtain ⟨h, φ, hm, he, hs⟩ := hF
  have hmeas : Measurable (clip n) := measurable_const.max (measurable_const.min measurable_id)
  have hmono : Monotone (clip n) := monotone_const.max (monotone_const.min monotone_id)
  exact ⟨h, clip n ∘ φ, hmeas.comp hm, he.fun_comp (clip n),
    fun d hd => (hs d hd).mono fun _ hz => hmono hz⟩

private theorem integrable_observables_and_mul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : Ω → ℝ} (hG : AEStronglyMeasurable G P)
    (h : (MemLp F 2 P ∧ MemLp G 2 P) ∨ (Integrable F P ∧ ∃ K : ℝ, ∀ᵐ ω ∂P, |G ω| ≤ K)) :
    Integrable F P ∧ Integrable G P ∧ Integrable (fun ω => F ω * G ω) P := by
  rcases h with ⟨hF, hG⟩ | ⟨hF, K, hb⟩
  · exact ⟨hF.integrable one_le_two, hG.integrable one_le_two,
      memLp_one_iff_integrable.mp (hF.mul (r := 1) hG)⟩
  · have hb' : ∀ᵐ ω ∂P, ‖G ω‖ ≤ K := by simpa only [Real.norm_eq_abs] using hb
    exact ⟨hF, .of_bound hG K hb', hF.mul_bdd hG hb'⟩

/-- Lemma 8.10 (i). -/
public theorem association_partI : Association.partI.Stmt := by
  intro l _ Ω mΩ P _ ξ hξ F G hF hG hcases
  have hGmeas : AEStronglyMeasurable G P := measurable_version_of_noise (L := mΩ)
    (fun h => (Foundations.Noise.measurable_eval hξ.toIsWhiteNoise h).aestronglyMeasurable) hG
  obtain ⟨iF, iG, iFG⟩ := integrable_observables_and_mul hGmeas hcases
  have hm (n : ℕ) : Measurable (clip n) := measurable_const.max (measurable_const.min measurable_id)
  have hlim {U : Ω → ℝ} (hi : Integrable U P) :
      Tendsto (fun n => ∫ ω, clip n (U ω) ∂P) atTop (𝓝 (∫ ω, U ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω => ‖U ω‖)
      (fun n => ((hm n).comp_aemeasurable hi.aemeasurable).aestronglyMeasurable)
      hi.norm
      (fun n => ae_of_all _ fun ω => (clip_bound n (U ω)).trans (min_le_right _ _))
      (ae_of_all _ fun ω => clip_tendsto (U ω))
  have hFG :
      Tendsto (fun n => ∫ ω, clip n (F ω) * clip n (G ω) ∂P) atTop
        (𝓝 (∫ ω, F ω * G ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖F ω * G ω‖) ?_ iFG.norm
      (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω =>
        (clip_tendsto (F ω)).mul (clip_tendsto (G ω)))
    · intro n
      exact ((hm n).comp_aemeasurable iF.aemeasurable).aestronglyMeasurable.mul
        ((hm n).comp_aemeasurable iG.aemeasurable).aestronglyMeasurable
    · simp only [norm_mul]
      exact mul_le_mul ((clip_bound n (F ω)).trans (min_le_right _ _))
        ((clip_bound n (G ω)).trans (min_le_right _ _)) (norm_nonneg _) (norm_nonneg _)
  refine le_of_tendsto_of_tendsto ((hlim iF).mul (hlim iG)) hFG (Eventually.of_forall fun n => ?_)
  exact association_bounded hξ.toIsWhiteNoise (clip_nondecreasing hF n) (clip_nondecreasing hG n)
    (ae_of_all _ fun ω => (clip_bound n (F ω)).trans (min_le_left _ _))
    (ae_of_all _ fun ω => (clip_bound n (G ω)).trans (min_le_left _ _))

private theorem ae_frozen_integrable {Ω C : Type} [mΩ : MeasurableSpace Ω] [mC : MeasurableSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] (H : {m : MeasurableSpace Ω // m ≤ mΩ})
    {Y : Ω → C} (hY : Measurable Y) (hind : Indep H.1 (mC.comap Y) P)
    {φ : Ω × C → ℝ} (hφ : Measurable[H.1.prod mC] φ)
    (hi : Integrable (fun ω => φ (ω, Y ω)) P) :
    ∀ᵐ ω ∂P, Integrable (fun ω' => φ (ω, Y ω')) P := by
  let ψ : Ω × C → ℝ≥0∞ := fun x => ‖φ x‖ₑ
  have hψ : Measurable[H.1.prod mC] ψ := by
    let : MeasurableSpace (Ω × C) := H.1.prod mC
    exact hφ.enorm
  have hfree := (Foundations.freezing Ω C P Y hY (P.map Y) rfl H.1 H.2 hind).1
    ψ hψ Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hfree
  have hmass : (∫⁻ ω, ∫⁻ c, ψ (ω, c) ∂(P.map Y) ∂P) < ∞ := by
    rw [← hfree]
    exact hi.2
  have hm : Measurable[mΩ] (fun ω => ∫⁻ c, ψ (ω, c) ∂(P.map Y)) :=
    (@Measurable.lintegral_prod_right' Ω C H.1 mC (P.map Y) _ ψ hψ).mono H.2 le_rfl
  filter_upwards [ae_lt_top hm hmass.ne] with ω hw
  have hs : Measurable (fun c => φ (ω, c)) := hφ.comp measurable_prodMk_left
  refine ⟨(hs.comp hY).aestronglyMeasurable, ?_⟩
  change (∫⁻ ω', ψ (ω, Y ω') ∂P) < ∞
  rw [← lintegral_map hs.enorm hY]
  exact hw

private theorem ae_frozen_bounded {Ω C : Type} [mΩ : MeasurableSpace Ω] [mC : MeasurableSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] (H : {m : MeasurableSpace Ω // m ≤ mΩ})
    {Y : Ω → C} (hY : Measurable Y) (hind : Indep H.1 (mC.comap Y) P)
    {φ : Ω × C → ℝ} (hφ : Measurable[H.1.prod mC] φ)
    {K : ℝ} (hb : ∀ᵐ ω ∂P, |φ (ω, Y ω)| ≤ K) :
    ∀ᵐ ω ∂P, ∀ᵐ ω' ∂P, |φ (ω, Y ω')| ≤ K := by
  let ψ : Ω × C → ℝ≥0∞ := fun x => ENNReal.ofReal (|φ x| - K)
  have hψ : Measurable[H.1.prod mC] ψ := by
    let : MeasurableSpace (Ω × C) := H.1.prod mC
    exact ((continuous_abs.measurable.comp hφ).sub measurable_const).ennreal_ofReal
  have hdiag : (∫⁻ ω, ψ (ω, Y ω) ∂P) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    exact hb.mono fun ω hw => ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hw)
  have hfree := (Foundations.freezing Ω C P Y hY (P.map Y) rfl H.1 H.2 hind).1
    ψ hψ Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hfree
  have hm : Measurable[mΩ] (fun ω => ∫⁻ c, ψ (ω, c) ∂(P.map Y)) :=
    (@Measurable.lintegral_prod_right' Ω C H.1 mC (P.map Y) _ ψ hψ).mono H.2 le_rfl
  filter_upwards [(lintegral_eq_zero_iff hm).mp (hfree.symm.trans hdiag)] with ω hw
  have hs : Measurable (fun c => ψ (ω, c)) := hψ.comp measurable_prodMk_left
  rw [lintegral_map hs hY] at hw
  exact ((lintegral_eq_zero_iff (hs.comp hY)).mp hw).mono fun ω' hz =>
    sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz)

/-- Lemma 8.10 (i) given the independent data. -/
public theorem association_partCond : Association.partCond.Stmt := by
  intro l hl Ω mΩ P _ ξ hξ S H hind F G hF hG hcases B hB
  obtain ⟨f, φ, hfS, hφ, hFeq, hf⟩ := hF
  obtain ⟨g, ψ, hgS, hψ, hGeq, hg⟩ := hG
  let C := (ℕ → ℝ) × (ℕ → ℝ)
  let Y : Ω → C := fun ω => (fun k => ξ (f k) ω, fun k => ξ (g k) ω)
  have hc (j : ℕ → NoiseSpace l) : Measurable (fun ω k => ξ (j k) ω) :=
    Measurable.of_eval fun k => Foundations.Noise.measurable_eval hξ.toIsWhiteNoise (j k)
  have hcS (j : ℕ → NoiseSpace l)
      (hj : ∀ k, ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → j k p = 0) :
      Measurable[noiseSigma ξ S] (fun ω k => ξ (j k) ω) := by
    let : MeasurableSpace Ω := noiseSigma ξ S
    refine Measurable.of_eval fun k => Measurable.of_comap_le ?_
    exact le_iSup_of_le (j k) (le_iSup_of_le (hj k) le_rfl)
  have hY : Measurable Y := (hc f).prodMk (hc g)
  have hindY : Indep H.1 (MeasurableSpace.comap Y inferInstance) P :=
    indep_of_indep_of_le_right hind ((hcS f hfS).prodMk (hcS g hgS)).comap_le
  let φ₀ : Ω × C → ℝ := fun x => φ (x.1, x.2.1)
  let ψ₀ : Ω × C → ℝ := fun x => ψ (x.1, x.2.2)
  have hφ₀ : Measurable[H.1.prod inferInstance] φ₀ :=
    hφ.comp (measurable_fst.prodMk measurable_snd.fst)
  have hψ₀ : Measurable[H.1.prod inferInstance] ψ₀ :=
    hψ.comp (measurable_fst.prodMk measurable_snd.snd)
  have hFdiag : F =ᵐ[P] fun ω => φ₀ (ω, Y ω) := hFeq
  have hGdiag : G =ᵐ[P] fun ω => ψ₀ (ω, Y ω) := hGeq
  have hGmeas : AEStronglyMeasurable G P :=
    (hψ₀.comp ((measurable_id'' H.2).prodMk hY)).aestronglyMeasurable.congr hGdiag.symm
  have hprodEq : (fun ω => F ω * G ω) =ᵐ[P] fun ω => φ₀ (ω, Y ω) * ψ₀ (ω, Y ω) :=
    hFdiag.mul hGdiag
  have ints : Integrable F P ∧ Integrable G P ∧
      Integrable (fun ω => F ω * G ω) P ∧
      Integrable (fun ω => condExp H.1 P F ω * condExp H.1 P G ω) P := by
    rcases hcases with ⟨iF, iG⟩ | ⟨iF, K, iG⟩
    · exact ⟨iF.integrable one_le_two, iG.integrable one_le_two,
        memLp_one_iff_integrable.mp (iF.mul (r := 1) iG),
        memLp_one_iff_integrable.mp ((iF.condExp (m := H.1) one_le_two).mul (r := 1) (iG.condExp one_le_two))⟩
    · have hGb : ∀ᵐ ω ∂P, ‖G ω‖ ≤ K := by simpa only [Real.norm_eq_abs] using iG
      exact ⟨iF, Integrable.of_bound hGmeas K hGb, iF.mul_bdd hGmeas hGb,
        integrable_condExp.mul_bdd integrable_condExp.aestronglyMeasurable
          (ae_bdd_norm_condExp_of_ae_bdd_norm hGb)⟩
  obtain ⟨iF, iG, iFG, iCE⟩ := ints
  have frozenCases : ∀ᵐ ω ∂P,
      (MemLp (fun ω' => φ₀ (ω, Y ω')) 2 P ∧ MemLp (fun ω' => ψ₀ (ω, Y ω')) 2 P) ∨
      (Integrable (fun ω' => φ₀ (ω, Y ω')) P ∧ ∃ K : ℝ, ∀ᵐ ω' ∂P, |ψ₀ (ω, Y ω')| ≤ K) := by
    rcases hcases with ⟨hF₂, hG₂⟩ | ⟨_, K, hb⟩
    · have hsqF := (memLp_two_iff_integrable_sq hF₂.aestronglyMeasurable).mp hF₂
      have hsqG := (memLp_two_iff_integrable_sq hG₂.aestronglyMeasurable).mp hG₂
      have hsF := ae_frozen_integrable H hY hindY (hφ₀.pow_const 2)
        (hsqF.congr (hFdiag.fun_comp (· ^ (2 : ℕ))))
      have hsG := ae_frozen_integrable H hY hindY (hψ₀.pow_const 2)
        (hsqG.congr (hGdiag.fun_comp (· ^ (2 : ℕ))))
      filter_upwards [hsF, hsG] with ω hωF hωG
      have hFmeas : Measurable (fun ω' => φ₀ (ω, Y ω')) :=
        hφ₀.comp (measurable_const.prodMk hY)
      have hGmeas' : Measurable (fun ω' => ψ₀ (ω, Y ω')) :=
        hψ₀.comp (measurable_const.prodMk hY)
      exact .inl ⟨(memLp_two_iff_integrable_sq hFmeas.aestronglyMeasurable).mpr hωF,
        (memLp_two_iff_integrable_sq hGmeas'.aestronglyMeasurable).mpr hωG⟩
    · have hi := ae_frozen_integrable H hY hindY hφ₀ (iF.congr hFdiag)
      have hs := ae_frozen_bounded H hY hindY hψ₀ (by
        filter_upwards [hb, hGdiag] with ω hω he
        rwa [← he])
      filter_upwards [hi, hs] with ω hωi hωs
      exact .inr ⟨hωi, K, hωs⟩
  let avg (u : Ω × C → ℝ) (ω : Ω) : ℝ := ∫ ω', u (ω, Y ω') ∂P
  have ce {U : Ω → ℝ} {u : Ω × C → ℝ} (hu : Measurable[H.1.prod inferInstance] u)
      (he : U =ᵐ[P] fun ω => u (ω, Y ω)) (hi : Integrable U P) :
      condExp H.1 P U =ᵐ[P] avg u := by
    refine (condExp_congr_ae he).trans
      (((Foundations.freezing Ω C P Y hY (P.map Y) rfl H.1 H.2 hindY).2
        u hu (hi.congr he)).trans ?_)
    exact ae_of_all _ fun ω => integral_map hY.aemeasurable
      (hu.comp measurable_prodMk_left).aestronglyMeasurable
  have hCov : ∀ᵐ ω ∂P, condExp H.1 P F ω * condExp H.1 P G ω ≤
      condExp H.1 P (fun ω' => F ω' * G ω') ω := by
    filter_upwards [hf, hg, frozenCases, ce hφ₀ hFdiag iF, ce hψ₀ hGdiag iG,
      ce (hφ₀.mul hψ₀) hprodEq iFG] with ω hωF hωG hcases' heF heG heFG
    rw [heF, heG, heFG]
    apply association_partI l hl Ω P ξ hξ _ _ _ _ hcases'
    · exact ⟨f, fun c => φ (ω, c), hφ.comp measurable_prodMk_left, ae_eq_refl _, hωF⟩
    · exact ⟨g, fun c => ψ (ω, c), hψ.comp measurable_prodMk_left, ae_eq_refl _, hωG⟩
  rw [← setIntegral_condExp H.2 iFG hB]
  exact integral_mono_ae iCE.integrableOn integrable_condExp.integrableOn (ae_restrict_of_ae hCov)

private theorem indicator_condExp_eq_of_restrict_map {Ω E : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    (H : {m : MeasurableSpace Ω // m ≤ mΩ})
    {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (hlaw : ∀ B, MeasurableSet[H.1] B → (P.restrict B).map X = (P.restrict B).map Y)
    {A : Set E} (hA : MeasurableSet A) :
    condExp H.1 P ((X ⁻¹' A).indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp H.1 P ((Y ⁻¹' A).indicator (1 : Ω → ℝ)) := by
  have iX : Integrable ((X ⁻¹' A).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator (hX hA)
  have iY : Integrable ((Y ⁻¹' A).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator (hY hA)
  refine ae_eq_condExp_of_forall_setIntegral_eq H.2 iY
    (fun s _ _ => integrable_condExp.integrableOn) (fun B hB _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp H.2 iX hB, integral_indicator_one (hX hA),
    integral_indicator_one (hY hA)]
  simp only [measureReal_def, ← Measure.map_apply hX hA, ← Measure.map_apply hY hA, hlaw B hB]

private theorem frozen_covariance_integral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F G : Ω → ℝ}
    (iF : MemLp F 2 P) (iG : MemLp G 2 P) :
    (∫ x, (F x.1 - F x.2) * (G x.1 - G x.2) ∂(P.prod P)) =
      2 * ((∫ ω, F ω * G ω ∂P) - (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P)) := by
  have intF := iF.integrable one_le_two
  have intG := iG.integrable one_le_two
  have intFG : Integrable (fun ω => F ω * G ω) P :=
    memLp_one_iff_integrable.mp (iF.mul (r := 1) iG)
  have i₁ : Integrable (fun x : Ω × Ω => F x.1 * G x.1) (P.prod P) := intFG.comp_fst P
  have i₂ : Integrable (fun x : Ω × Ω => F x.1 * G x.2) (P.prod P) :=
    intF.mul_prod intG
  have i₄ : Integrable (fun x : Ω × Ω => F x.2 * G x.2) (P.prod P) := intFG.comp_snd P
  have exp :
      (fun x : Ω × Ω => (F x.1 - F x.2) * (G x.1 - G x.2)) =
        fun x => F x.1 * G x.1 - F x.1 * G x.2 - G x.1 * F x.2 + F x.2 * G x.2 := by
    funext x
    ring
  have i₃' : Integrable (fun x : Ω × Ω => G x.1 * F x.2) (P.prod P) :=
    intG.mul_prod intF
  rw [exp]
  calc
    _ = _ := integral_add ((i₁.sub i₂).sub i₃') i₄
    _ = 2 * ((∫ ω, F ω * G ω ∂P) - (∫ ω, F ω ∂P) * (∫ ω, G ω ∂P)) := by
      rw [integral_sub' (i₁.sub i₂) i₃', integral_sub' i₁ i₂, integral_prod_mul,
        integral_prod_mul, integral_fun_fst (fun x => F x * G x),
        integral_fun_snd (fun x => F x * G x)]
      simp only [probReal_univ, one_smul]
      ring

private theorem copy_pair_law {Ω E C : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    (H : {m : MeasurableSpace Ω // m ≤ mΩ}) {Y : Ω → C} (hY : Measurable Y)
    (hind : Indep H.1 (‹MeasurableSpace C›.comap Y) P)
    {ψ : Ω × C → E} (hψ : Measurable[H.1.prod inferInstance] ψ)
    {U₁ U₂ : Ω → E} (h₁ : Measurable U₁) (h₂ : Measurable U₂)
    (heq : U₁ =ᵐ[P] fun ω => ψ (ω, Y ω))
    (hcopies : ∀ B, MeasurableSet[H.1] B → (P.restrict B).map U₁ = (P.restrict B).map U₂)
    (hprod : ∀ A B : Set E, MeasurableSet A → MeasurableSet B →
      condExp H.1 P ((U₁ ⁻¹' A ∩ U₂ ⁻¹' B).indicator (1 : Ω → ℝ)) =ᵐ[P]
        fun ω => condExp H.1 P ((U₁ ⁻¹' A).indicator (1 : Ω → ℝ)) ω *
          condExp H.1 P ((U₂ ⁻¹' B).indicator (1 : Ω → ℝ)) ω) :
    P.map (fun ω => (U₁ ω, U₂ ω)) =
      @Measure.map (Ω × Ω × Ω) (E × E) (H.1.prod (mΩ.prod mΩ)) inferInstance
        (fun x => (ψ (x.1, Y x.2.1), ψ (x.1, Y x.2.2)))
        (@Measure.prod Ω (Ω × Ω) H.1 (mΩ.prod mΩ) (P.trim H.2) (P.prod P)) := by
  let ψ₀ : Ω × Ω → E := fun x => ψ (x.1, Y x.2)
  have hψ₀ : Measurable[H.1.prod mΩ] ψ₀ :=
    hψ.comp (measurable_fst.prodMk (hY.comp measurable_snd))
  let J : Ω × Ω × Ω → E × E :=
    fun x => (ψ₀ (x.1, x.2.1), ψ₀ (x.1, x.2.2))
  have hJ : Measurable[H.1.prod (mΩ.prod mΩ)] J :=
    (hψ₀.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hψ₀.comp (measurable_fst.prodMk measurable_snd.snd))
  let sectionSet (A : Set E) (ω : Ω) : Set Ω := {ω' | ψ₀ (ω, ω') ∈ A}
  let chance (A : Set E) (ω : Ω) : ℝ := P.real (sectionSet A ω)
  have hs {A : Set E} (hA : MeasurableSet A) (ω : Ω) : MeasurableSet (sectionSet A ω) :=
    measurable_prodMk_left (hψ₀ hA)
  have hchance {A : Set E} (hA : MeasurableSet A) : Measurable[H.1] (chance A) :=
    (@measurable_measure_prodMk_left Ω Ω H.1 mΩ P _ _ (hψ₀ hA)).ennreal_toReal
  have hc {A : Set E} (hA : MeasurableSet A) :
      condExp H.1 P ((U₁ ⁻¹' A).indicator (1 : Ω → ℝ)) =ᵐ[P] chance A := by
    let φ : Ω × C → ℝ := (ψ ⁻¹' A).indicator 1
    have hφ : Measurable[H.1.prod inferInstance] φ := measurable_const.indicator (hψ hA)
    have hdiag : (U₁ ⁻¹' A).indicator (1 : Ω → ℝ) =ᵐ[P] fun ω => φ (ω, Y ω) := by
      classical
      filter_upwards [heq] with ω hw
      change (if U₁ ω ∈ A then 1 else (0 : ℝ)) = if ψ (ω, Y ω) ∈ A then 1 else 0
      rw [hw]
    have hi : Integrable (fun ω => φ (ω, Y ω)) P :=
      ((integrable_const 1).indicator (h₁ hA)).congr hdiag
    refine (condExp_congr_ae hdiag).trans
      (((Foundations.freezing Ω C P Y hY (P.map Y) rfl H.1 H.2 hind).2 φ hφ hi).trans ?_)
    exact ae_of_all _ fun ω => by
      have hφω : Measurable (fun c => φ (ω, c)) := hφ.comp measurable_prodMk_left
      change (∫ y, φ (ω, y) ∂(P.map Y)) = chance A ω
      rw [integral_map hY.aemeasurable hφω.aestronglyMeasurable]
      exact integral_indicator_one (hs hA ω)
  apply Measure.ext_prod
  intro A B hA hB
  have hU := h₁.prodMk h₂
  rw [Measure.map_apply hU (hA.prod hB), Measure.map_apply hJ (hA.prod hB)]
  have hevents : (fun ω => (U₁ ω, U₂ ω)) ⁻¹' (A ×ˢ B) = U₁ ⁻¹' A ∩ U₂ ⁻¹' B := rfl
  change P ((fun ω => (U₁ ω, U₂ ω)) ⁻¹' (A ×ˢ B)) =
    (@Measure.prod Ω (Ω × Ω) H.1 (mΩ.prod mΩ) (P.trim H.2) (P.prod P)) (J ⁻¹' (A ×ˢ B))
  have hL : P.real (U₁ ⁻¹' A ∩ U₂ ⁻¹' B) =
      ∫ ω, chance A ω * chance B ω ∂P := by
    rw [← integral_indicator_one ((h₁ hA).inter (h₂ hB)), ← integral_condExp H.2]
    apply integral_congr_ae
    have hTwo := (indicator_condExp_eq_of_restrict_map H h₁ h₂ hcopies hB).symm.trans (hc hB)
    filter_upwards [hprod A B hA hB, hc hA, hTwo] with ω hp ha hb
    exact hp.trans (congrArg₂ (· * ·) ha hb)
  have hR : (@Measure.prod Ω (Ω × Ω) H.1 (mΩ.prod mΩ) (P.trim H.2) (P.prod P)).real
      (J ⁻¹' (A ×ˢ B)) = ∫ ω, chance A ω * chance B ω ∂P := by
    rw [measureReal_def, @Measure.prod_apply Ω (Ω × Ω) H.1 (mΩ.prod mΩ) _ _ _ _ (hJ (hA.prod hB))]
    have hsect (ω : Ω) :
        Prod.mk ω ⁻¹' (J ⁻¹' (A ×ˢ B)) = sectionSet A ω ×ˢ sectionSet B ω := rfl
    simp only [hsect, Measure.prod_prod]
    have hMeas : Measurable[H.1] (fun ω => chance A ω * chance B ω) :=
      (hchance hA).mul (hchance hB)
    have hm : Measurable[H.1] (fun ω => P (sectionSet A ω) * P (sectionSet B ω)) :=
      (@measurable_measure_prodMk_left Ω Ω H.1 mΩ P _ _ (hψ₀ hA)).mul
        (@measurable_measure_prodMk_left Ω Ω H.1 mΩ P _ _ (hψ₀ hB))
    have hfin : ∀ᵐ ω ∂P.trim H.2, P (sectionSet A ω) * P (sectionSet B ω) < ∞ :=
      ae_of_all _ fun _ => ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
    calc
      _ = ∫ ω, (P (sectionSet A ω) * P (sectionSet B ω)).toReal ∂P.trim H.2 :=
        (integral_toReal hm.aemeasurable hfin).symm
      _ = _ := by
        simp only [ENNReal.toReal_mul, ← measureReal_def]
        exact (integral_trim H.2 hMeas.stronglyMeasurable).symm
  rw [hevents]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hL.trans hR.symm)

/-- Lemma 8.10 (ii) for the two coordinates of the two conditional copies. -/
public theorem association_partII : Association.partII.Stmt := by
  intro l hl Ω mΩ P _ ξ hξ H hind h ψ hψ hsec U₁ U₂ h₁ h₂ heq hprod hcopies hint
  let Y : Ω → (ℕ → ℝ) := fun ω k => ξ (h k) ω
  have hmY : Measurable Y :=
    Measurable.of_eval fun k => Foundations.Noise.measurable_eval hξ.toIsWhiteNoise (h k)
  have hindY : Indep H.1 (MeasurableSpace.comap Y inferInstance) P := by
    refine indep_of_indep_of_le_right hind ?_
    apply Measurable.comap_le
    let : MeasurableSpace Ω := noiseSigma ξ Set.univ
    refine Measurable.of_eval fun k => Measurable.of_comap_le ?_
    have hs : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ (Set.univ : Set (ℝ × Plane)) → h k p = 0 :=
      ae_of_all _ fun _ hp => (hp (Set.mem_univ _)).elim
    exact le_iSup_of_le (h k) (le_iSup_of_le hs le_rfl)
  let J : Ω × Ω × Ω → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun x => (ψ (x.1, Y x.2.1), ψ (x.1, Y x.2.2))
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun u => (u.1.1 - u.2.1) * (u.1.2 - u.2.2)
  have hD : Measurable D := by fun_prop
  have hJ : Measurable[H.1.prod (mΩ.prod mΩ)] J :=
    (hψ.comp (measurable_fst.prodMk (hmY.comp measurable_snd.fst))).prodMk
      (hψ.comp (measurable_fst.prodMk (hmY.comp measurable_snd.snd)))
  have hmap := copy_pair_law H hmY hindY hψ h₁ h₂ heq hcopies hprod
  have hJint : @Integrable ℝ _ _ (Ω × Ω × Ω) (H.1.prod (mΩ.prod mΩ)) (D ∘ J)
      (@Measure.prod Ω (Ω × Ω) H.1 (mΩ.prod mΩ) (P.trim H.2) (P.prod P)) := by
    apply (integrable_map_measure hD.aestronglyMeasurable hJ.aemeasurable).1
    rw [← hmap]
    exact (integrable_map_measure hD.aestronglyMeasurable
      (h₁.prodMk h₂).aemeasurable).2 hint
  have hinner : StronglyMeasurable[H.1] (fun ω => ∫ z, D (J (ω, z)) ∂(P.prod P)) :=
    @StronglyMeasurable.integral_prod_right' Ω (Ω × Ω) ℝ H.1 (mΩ.prod mΩ) (P.prod P)
      _ _ _ _ (hD.comp hJ).stronglyMeasurable
  have hFub := @integral_prod Ω (Ω × Ω) ℝ H.1 (mΩ.prod mΩ) (P.trim H.2) (P.prod P)
    _ _ _ _ (fun x => D (J x)) hJint
  change 0 ≤ ∫ ω, D (U₁ ω, U₂ ω) ∂P
  rw [← integral_map (h₁.prodMk h₂).aemeasurable hD.aestronglyMeasurable,
    hmap, integral_map hJ.aemeasurable hD.aestronglyMeasurable, hFub,
    ← integral_trim H.2 hinner]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hsec] with ω hω
  obtain ⟨hmF, hmG, iF, iG⟩ := hω
  let F : Ω → ℝ := fun ω' => (ψ (ω, Y ω')).1
  let G : Ω → ℝ := fun ω' => (ψ (ω, Y ω')).2
  change 0 ≤ ∫ x, (F x.1 - F x.2) * (G x.1 - G x.2) ∂(P.prod P)
  rw [frozen_covariance_integral P iF iG]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (association_partI l hl Ω P ξ hξ F G hmF hmG
    (.inl ⟨iF, iG⟩)))

end KPZ
