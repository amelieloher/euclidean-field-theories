module

import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Common.LimitMeasurability
public import KPZ.Statements.Sec11.Attraction
public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.TheoremC
public import KPZ.Statements.Sec11.Units
import KPZ.Proofs.AssemblyAii
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.Sec11.MaxUpdate.Growth
import KPZ.Proofs.Sec11.MaxUpdate.Iteration
import KPZ.Proofs.Sec11.TheoremC.InvariantLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Deduction of Theorem C from Section 11 -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ

private theorem strongLimit_of_exit {η : Mollifier} {uStar v₀ Cw : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (h : IsExitStrongLimit η uStar v₀ Cw P Z) :
    IsStrongLimit η Cw P Z :=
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
    (hFamilies : strong_limit_attracts_moving_heights.Stmt)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (hz : IsStrongLimit η Cw P Z) :
    ∀ᵐ ω ∂P, AttractsSublinearPerturbations (Z ω).1 (Z ω).2 0 := by
  have hbox (k : ℕ) : ∀ᵐ ω ∂P, 1 ≤ k → ∀ f : Height, IsSublinear f →
      ∀ᶠ T in atTop, AttractsOn (Z ω).1 (Z ω).2 (observationBox k) T f := by
    by_cases hk : 1 ≤ k
    · obtain ⟨C, c, _, hc, h⟩ := hFamilies η Cw δ cStar G hCw hG k hk
      obtain ⟨A, _, hA⟩ := h Ω P Z hz
      filter_upwards [KPZ.ae_exists_of_polynomial_compl P A hc (fun S => (hA S).2.1)]
        with ω hω
      obtain ⟨S, hS⟩ := hω
      exact fun _ f hf => ((hA S).2.2 ω hS).2 (fun _ => f) (Foundations.heightGrowthConversions.1 f hf)
    · exact .of_forall fun _ h => (hk h).elim
  filter_upwards [ae_all_iff.2 hbox] with ω hω
  intro E hE f hf
  have hf' : IsSublinear f := by simpa [zero_slope] using hf
  obtain ⟨k, hk, hsub⟩ := KPZ.compact_subset_observationBox hE
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hω k hk f hf')
  exact ⟨max 1 T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun T hT => attractsOn_mono hsub (hT₀ T ((le_max_right _ _).trans hT))⟩

/-- **Deduction of Theorem C** from the six Section 11 statements. -/
public theorem strong_limit_uniqueness_holds_of
    (h1 : strong_limit_exists_and_fixed_time_properties.Stmt)
    (h2 : strong_limit_max_composition_all_times.Stmt)
    (h3 : strong_limit_rescale_and_moments.Stmt)
    (h4 : strong_limit_window_bounds.Stmt)
    (h5 : strong_limit_attracts_moving_heights.Stmt)
    (h6 : strong_limit_height_reconstruction.Stmt) :
    strong_limit_uniqueness.Stmt := by
  intro η
  obtain ⟨v₁, Cd, hv₁, hCd, _, _, _, hbd, _⟩ := diskProblem η
  refine ⟨1, one_pos, fun uStar hu _ => ?_⟩
  obtain ⟨v₀, Cw, hv₀, hCw, hwin⟩ := exitCutoff_twoSidedWindow η v₁ Cd uStar hv₁ hCd hu hbd
  obtain ⟨δ, cStar, G, hG⟩ := KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw
    hCw
  refine ⟨v₀, Cw, hv₀, hCw, hwin, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ Z hz
    exact attraction_ae hCw hG h5 P Z (strongLimit_of_exit hz)
  · intro E hE
    obtain ⟨k, hk, hsub⟩ := KPZ.compact_subset_observationBox hE
    obtain ⟨C, c, hC, hc, h⟩ := h5 η Cw δ cStar G hCw hG k hk
    refine ⟨C, c, hC, hc, fun Ω _ P _ Z hz S hS => ?_⟩
    obtain ⟨A, _, ha⟩ := h Ω P Z (strongLimit_of_exit hz)
    let s : Ioi (0 : ℝ) := ⟨S, zero_lt_one.trans_le hS⟩
    exact ⟨A s, (ha s).1, (ha s).2.1,
      fun ω hω T hT f hf => attractsOn_mono hsub (((ha s).2.2 ω hω).1 T hT f hf)⟩
  · intro Ω _ P _ Z hz
    have hZ := strongLimit_of_exit hz
    refine ⟨TheoremC.invariantLaw_in_strong_limit h1 h3 h4 hCw hG P Z hZ, ?_⟩
    intro ν hν
    let _ : IsProbabilityMeasure ν := hν.1
    obtain ⟨_, _, _, hInd, _, hTrans, _⟩ := (h1 η Cw hCw).2 Ω P Z hZ
    exact TheoremC.eq_law_of_integer_updates_from_past P Z (measurable_strongLimit hZ)
      (attraction_ae hCw hG h5 P Z hZ) ν (hν.2.1.mono fun _ h => h.2)
      (Foundations.invariantMaxUpdateIteration Ω P Z (measurable_strongLimit hZ)
        ((h2 η Cw hCw Ω P Z hZ).mono fun _ h => h.1) hInd hTrans _ ν hν)
  · intro Ω Ω' _ _ P P' _ _ Z Z' hz hz' hL
    obtain ⟨F, hF, hrec⟩ := h6
    have hz₀ := strongLimit_of_exit hz
    have hz₀' := strongLimit_of_exit hz'
    let graph := fun L => (L, F L)
    have hmgraph : Measurable graph := measurable_id.prodMk hF
    have heq (Q : Measure Ω) (W : Ω → Landscape × LimitHeight) (hm : Measurable W)
        (h : ∀ᵐ ω ∂Q, F (W ω).1 = (W ω).2) :
        (Q.map (fun ω => (W ω).1)).map graph = Q.map W := by
      rw [Measure.map_map hmgraph hm.fst]
      exact Measure.map_congr (h.mono fun ω hw => Prod.ext rfl hw)
    rw [← heq P Z (measurable_strongLimit hz₀) (hrec η Cw hCw Ω P Z hz₀).1, hL,
      Measure.map_map hmgraph (measurable_strongLimit hz₀').fst]
    exact Measure.map_congr ((hrec η Cw hCw Ω' P' Z' hz₀').1.mono
      fun ω hw => Prod.ext rfl hw)

end KPZ
