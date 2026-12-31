module

public import KPZ.Statements.Strong.Clauses.Flat
import KPZ.Proofs.Strong.TheoremC
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Common.LimitMeasurability
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.StrongLimitAttractsMovingHeightsHolds
import KPZ.Proofs.Closed.StrongLimitHeightReconstructionHolds
import KPZ.Proofs.Sec11.MaxUpdate.Growth

/-! # Paper 2, Lemma 10.4 (the stationary height from a flat start), with eventual equality

The limit, the attainment and the map are Lemma 11.16 of the original paper
(`strong_limit_height_reconstruction_holds`). The eventual equality is the almost sure attraction
of Theorem C for the flat start `f = 0` (`:258`): on every compact set `E`, for all large `T`, both
maxima are attained and differ by `h`, so the difference of the suprema is `h`. The private lemmas
`attractsOn_mono`, `zero_slope` and `attraction_ae` are copied from `Proofs/Strong/TheoremC.lean`.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace KPZ.Strong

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

/-- An attained maximum is the supremum, in `EReal`. -/
private theorem iSup_coe_eq_of_isAttainedMax {g : Plane → ℝ} {a : ℝ} (h : IsAttainedMax g a) :
    (⨆ x, ((g x : ℝ) : EReal)) = (a : EReal) := by
  obtain ⟨hle, x, hx⟩ := h
  refine le_antisymm (iSup_le fun y => EReal.coe_le_coe_iff.2 (hle y)) ?_
  rw [← hx]
  exact le_iSup (fun y => ((g y : ℝ) : EReal)) x

/-- Attraction of the flat start on `E` at the time `-T` makes the flat-start expression equal to
`h` on `E`. -/
theorem flatHeight_eq_of_attractsOn {L : Landscape} {h : LimitHeight} {E : Set (ℝ × Plane)}
    {T : ℝ} (hA : AttractsOn L h E T 0) (z : ℝ × Plane) (hz : z ∈ E) :
    flatHeight L z.1 z.2 T = h z := by
  obtain ⟨hT, a, ha, hmax⟩ := hA
  obtain ⟨hzT, hzmax⟩ := hmax z hz
  unfold flatHeight
  rw [dite_eq_left ⟨hzT, hT⟩]
  unfold heightUpdateSup
  rw [iSup_coe_eq_of_isAttainedMax hzmax, iSup_coe_eq_of_isAttainedMax ha, EReal.toReal_coe,
    EReal.toReal_coe]
  ring

/-- The flat start `0` has slope zero. -/
private theorem isSublinear_flat : IsSublinear ((0 : Height) - linearHeight 0) := by
  rw [zero_slope, sub_zero]
  unfold IsSublinear
  simp

/-- The eventual equality on every compact set, from the almost sure attraction. -/
private theorem eventually_flatHeight_eq {L : Landscape} {h : LimitHeight}
    (hA : AttractsSublinearPerturbations L h 0) (E : Set (ℝ × Plane)) (hE : IsCompact E) :
    ∀ᶠ T in atTop, ∀ z ∈ E, flatHeight L z.1 z.2 T = h z := by
  obtain ⟨T₀, -, hT₀⟩ := hA E hE 0 isSublinear_flat
  filter_upwards [eventually_ge_atTop T₀] with T hT
  exact flatHeight_eq_of_attractsOn (hT₀ T hT)

/-- **Lemma 10.4 of paper 2**, for strong limits in a window `𝔉_±(Cw)`. -/
public theorem flatStartWindow : FlatStartWindow.Stmt := by
  obtain ⟨F, hF, hrec⟩ := strong_limit_height_reconstruction_holds
  refine ⟨F, hF, fun η Cw hCw Ω _ P _ Z hz => ?_⟩
  obtain ⟨δ, cStar, G, hG⟩ :=
    KPZ.uniformGrowthBounds_of_statements sizeGrows growthUpperBound η Cw hCw
  obtain ⟨hmap, hlim⟩ := hrec η Cw hCw Ω P Z hz
  refine ⟨hmap, ?_⟩
  filter_upwards [hlim, attraction_ae hCw hG P Z hz] with ω hω hA
  refine ⟨fun t x => ⟨(hω t x).1, (hω t x).2, ?_⟩, eventually_flatHeight_eq hA⟩
  filter_upwards [eventually_flatHeight_eq hA {(t, x)} isCompact_singleton] with T hT
  exact hT (t, x) rfl

/-- **Lemma 10.4 of paper 2**, in units of `R_*`. -/
public theorem flatStart : FlatStart.Stmt := by
  obtain ⟨F, hF, h⟩ := flatStartWindow
  exact ⟨F, hF, fun η V _ Ω _ P _ Z hz =>
    h η (max V 1) (le_max_right _ _) Ω P Z (isStrongLimit_of_star hz)⟩

end KPZ.Strong
