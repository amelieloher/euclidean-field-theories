module

public import KPZ.Statements.Strong.TheoremC
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Common.LimitMeasurability
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.StrongLimitAttractsMovingHeightsHolds
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
import KPZ.Proofs.Closed.StrongLimitHeightReconstructionHolds
import KPZ.Proofs.Closed.StrongLimitMaxCompositionAllTimesHolds
import KPZ.Proofs.Closed.StrongLimitRescaleAndMomentsHolds
import KPZ.Proofs.Closed.StrongLimitWindowBoundsHolds
import KPZ.Proofs.Sec11.MaxUpdate.Growth
import KPZ.Proofs.Sec11.MaxUpdate.Iteration
import KPZ.Proofs.Sec11.TheoremC.InvariantLaw

/-!
# Paper 2, Theorem C, in units of `R_*`

A copy of the deduction of Theorem C of the original paper (`strong_limit_uniqueness_holds_of`,
`Proofs/Sec11/TheoremC.lean`) with the window `Cw = max V 1` in place of the window of the exit
units: every Section-11 statement is stated for every strong limit `IsStrongLimit η Cw`, and a
strong limit in units of `R_*` is one (`isStrongLimit_of_star`). The private helpers
`attractsOn_mono`, `zero_slope`, `attraction_ae` of that file are copied here.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Strong

/-- A strong limit in units of `R_*` is a strong limit in the window `𝔉_±(max V 1)`. -/
public theorem isStrongLimit_of_star {η : Mollifier} {V : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (h : IsStarStrongLimit η V P Z) :
    IsStrongLimit η (max V 1) P Z :=
  ⟨h.choose, h.choose_spec.1⟩

private theorem measurable_strongLimit {η : Mollifier} {Cw : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (h : IsStrongLimit η Cw P Z) : Measurable Z :=
  h.choose_spec.2.1

private theorem attractsOn_mono {L : Landscape} {h : LimitHeight}
    {E F : Set (ℝ × Plane)} {T : ℝ} {f : Height} (hef : E ⊆ F)
    (hF : AttractsOn L h F T f) : AttractsOn L h E T f := by
  obtain ⟨hT, a, ha, hmax⟩ := hF
  exact ⟨hT, a, ha, fun z hz => hmax z (hef hz)⟩

private theorem zero_slope : linearHeight (0 : Plane) = 0 := by
  ext x
  simp [linearHeight]

private theorem attraction_ae {η : Mollifier} {Cw δ cStar G : ℝ}
    (hCw : 1 ≤ Cw) (hG : HasUniformGrowthBounds η Cw δ cStar G)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (hz : IsStrongLimit η Cw P Z) :
    ∀ᵐ ω ∂P, AttractsSublinearPerturbations (Z ω).1 (Z ω).2 0 := by
  have hbox (k : ℕ) : ∀ᵐ ω ∂P, 1 ≤ k → ∀ f : Height, IsSublinear f →
      ∀ᶠ T in atTop, AttractsOn (Z ω).1 (Z ω).2 (observationBox k) T f := by
    by_cases hk : 1 ≤ k
    · obtain ⟨C, c, _, hc, h⟩ :=
        strong_limit_attracts_moving_heights_holds η Cw δ cStar G hCw hG k hk
      obtain ⟨A, _, hA⟩ := h Ω P Z hz
      filter_upwards [KPZ.ae_exists_of_polynomial_compl P A hc (fun S => (hA S).2.1)]
        with ω hω
      obtain ⟨S, hS⟩ := hω
      exact fun _ f hf =>
        ((hA S).2.2 ω hS).2 (fun _ => f) (Foundations.heightGrowthConversions.1 f hf)
    · exact .of_forall fun _ h => (hk h).elim
  filter_upwards [ae_all_iff.2 hbox] with ω hω
  intro E hE f hf
  have hf' : IsSublinear f := by simpa [zero_slope] using hf
  obtain ⟨k, hk, hsub⟩ := KPZ.compact_subset_observationBox hE
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hω k hk f hf')
  exact ⟨max 1 T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun T hT => attractsOn_mono hsub (hT₀ T ((le_max_right _ _).trans hT))⟩

/-- **Theorem C of paper 2**, in units of `R_*`, for strong limits with `v ≤ V`. -/
public theorem TheoremC.proof : TheoremC.Stmt := by
  intro η V _
  have hCw : 1 ≤ max V 1 := le_max_right _ _
  obtain ⟨δ, cStar, G, hG⟩ :=
    KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η (max V 1) hCw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ Z hz
    exact attraction_ae hCw hG P Z (isStrongLimit_of_star hz)
  · intro E hE
    obtain ⟨k, hk, hsub⟩ := KPZ.compact_subset_observationBox hE
    obtain ⟨C, c, hC, hc, h⟩ :=
      strong_limit_attracts_moving_heights_holds η (max V 1) δ cStar G hCw hG k hk
    refine ⟨C, c, hC, hc, fun Ω _ P _ Z hz S hS => ?_⟩
    obtain ⟨A, _, ha⟩ := h Ω P Z (isStrongLimit_of_star hz)
    let s : Ioi (0 : ℝ) := ⟨S, zero_lt_one.trans_le hS⟩
    exact ⟨A s, (ha s).1, (ha s).2.1,
      fun ω hω T hT f hf => attractsOn_mono hsub (((ha s).2.2 ω hω).1 T hT f hf)⟩
  · intro Ω _ P _ Z hz
    have hZ := isStrongLimit_of_star hz
    refine ⟨TheoremC.invariantLaw_in_strong_limit
      strong_limit_exists_and_fixed_time_properties_holds
      strong_limit_rescale_and_moments_holds strong_limit_window_bounds_holds hCw hG P Z hZ, ?_⟩
    intro ν hν
    let _ : IsProbabilityMeasure ν := hν.1
    obtain ⟨_, _, _, hInd, _, hTrans, _⟩ :=
      (strong_limit_exists_and_fixed_time_properties_holds η (max V 1) hCw).2 Ω P Z hZ
    exact TheoremC.eq_law_of_integer_updates_from_past P Z (measurable_strongLimit hZ)
      (attraction_ae hCw hG P Z hZ) ν (hν.2.1.mono fun _ h => h.2)
      (Foundations.invariantMaxUpdateIteration Ω P Z (measurable_strongLimit hZ)
        ((strong_limit_max_composition_all_times_holds η (max V 1) hCw Ω P Z hZ).mono
          fun _ h => h.1) hInd hTrans _ ν hν)
  · intro Ω Ω' _ _ P P' _ _ Z Z' hz hz' hL
    obtain ⟨F, hF, hrec⟩ := strong_limit_height_reconstruction_holds
    have hz₀ := isStrongLimit_of_star hz
    have hz₀' := isStrongLimit_of_star hz'
    let graph := fun L => (L, F L)
    have hmgraph : Measurable graph := measurable_id.prodMk hF
    have heq (Q : Measure Ω) (W : Ω → Landscape × LimitHeight) (hm : Measurable W)
        (h : ∀ᵐ ω ∂Q, F (W ω).1 = (W ω).2) :
        (Q.map (fun ω => (W ω).1)).map graph = Q.map W := by
      rw [Measure.map_map hmgraph hm.fst]
      exact Measure.map_congr (h.mono fun ω hw => Prod.ext rfl hw)
    rw [← heq P Z (measurable_strongLimit hz₀) (hrec η (max V 1) hCw Ω P Z hz₀).1, hL,
      Measure.map_map hmgraph (measurable_strongLimit hz₀').fst]
    exact Measure.map_congr ((hrec η (max V 1) hCw Ω' P' Z' hz₀').1.mono
      fun ω hw => Prod.ext rfl hw)

end KPZ.Strong
