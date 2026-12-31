module

public import SigmaModel.Proofs.Del.ReverseDensity.Density
public import SigmaModel.Proofs.Hist.LocalAgreement.Coverage
import SigmaModel.Proofs.Del.PairedReverse.Tools
import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Concentration of the restricted draw, for u.del.reverseDensity (P2:L3783–3788)
Under the joint draw, a history meets the blocks `F`, or a residual spin over `F`
leaves the ball about its minimum, only with small probability.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.HistoryLocalAgreement
open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelReverseDensity

theorem card_nbhd_le {R : ℕ} [NeZero R] (A : Finset (Site R R)) (s : ℕ) :
    (Compact.neighbourhood A s).card ≤ A.card * (2 * s + 1)^2 := by
  have h : Compact.neighbourhood A s ⊆ A.biUnion (fun a => Compact.ball a s) := by
    intro x hx
    simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have h0 : ({y} : Finset (Site R R)) ⊆ Compact.ball y 0 := by
      intro z hz
      rw [Finset.mem_singleton] at hz
      rw [hz, DelPairedReverse.mem_ball_iff]
      exact ⟨⟨0, by simp, by simp⟩, 0, by simp, by simp⟩
    have h1 := DelPairedReverse.nbhd_ball (s := s) h0
    rw [zero_add] at h1
    refine Finset.mem_biUnion.2 ⟨y, hy, h1 ?_⟩
    simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, Finset.mem_singleton_self y, hxy⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun a _ => DelPairedReverse.card_ball a s).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul]

theorem card_fineSites_le {g : Grid} (hg : g.Legal) (P : Finset g.Y) :
    (Finset.univ.filter fun x => g.index x ∈ P).card ≤ P.card * (g.L + 1)^2 := by
  have h : (Finset.univ.filter fun x => g.index x ∈ P) = P.biUnion g.block := by
    ext x
    simp [Grid.block]
  rw [h]
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun Y _ => CompactMargins.block_card g hg Y).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul]

variable {g : Grid} [LinearOrder g.TestLabel]

/-- The bad event of the draw: a history meets `F`, or a spin over `F` is far from `S`. -/
@[expose] def badDraw (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y)
    (S : Config g.X 3) (u : ℝ) : Set (Config g.X 3 × p.Collection) :=
  {z | z.2 ∈ meeting p F} ∪ {z | ∃ x, g.index x ∈ F ∧ u < dist (z.1 x) (S x)}

omit [LinearOrder g.TestLabel] in
theorem measurableSet_badDraw (p : StepData g.X g.Y g.Y g.TestLabel 3) (F : Finset g.Y)
    (S : Config g.X 3) (u : ℝ) : MeasurableSet (badDraw p F S u) := by
  refine MeasurableSet.union (measurable_snd (measurableSet_meeting p F)) ?_
  have h : {z : Config g.X 3 × p.Collection | ∃ x, g.index x ∈ F ∧ u < dist (z.1 x) (S x)} =
      ⋃ x, ⋃ _ : g.index x ∈ F, {z | u < dist (z.1 x) (S x)} := by
    ext z; simp
  rw [h]
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    (((measurable_pi_apply x).comp measurable_fst).dist measurable_const)

theorem draw_bad_le (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (V : Config g.Y 3) (hfin : IsFiniteMeasure (p.weights ∅).reference)
    (hw : Measurable (Function.uncurry (p.weights ∅).weight))
    (hres : IsProbabilityMeasure (compactResidual D V))
    (hpi : ∀ᵐ q ∂compactResidual D V, IsProbabilityMeasure (p.π ∅ (q, V)))
    (F : Finset g.Y) (S : Config g.X 3) (u B e : ℝ) (he : 0 ≤ e) (hB : 0 ≤ B)
    (hmom : ∀ᵐ q ∂compactResidual D V, ∀ o, p.moment ∅ (q, V) o 1 ≤ B)
    (htail : ∀ x, compactResidual D V {q | u < dist (q x) (S x)} ≤ ENNReal.ofReal e) :
    (DelJointDraw D p V).real (badDraw p F S u) ≤
      F.card * B + (Finset.univ.filter fun x => g.index x ∈ F).card * e := by
  have hk := measurable_weightRatio p V hfin hw
  have hπ : ∀ q : Config g.X 3, p.π ∅ (q, V) = (p.weights ∅).reference.withDensity
      (fun γ => ENNReal.ofReal (p.weight ∅ (q, V) γ / p.Z ∅ (q, V))) := fun q => rfl
  have hmeas : Measurable (fun q : Config g.X 3 =>
      (p.π ∅ (q, V)).map (fun γ => (q, γ))) := by
    simp_rw [hπ]
    exact measurable_withDensity_map _ hk
  set Q : Set (Config g.X 3) :=
    ⋃ x ∈ Finset.univ.filter (fun x => g.index x ∈ F), {q | u < dist (q x) (S x)} with hQ
  have hQm : MeasurableSet Q := by
    refine Finset.measurableSet_biUnion _ fun x _ => ?_
    exact measurableSet_lt measurable_const ((measurable_pi_apply x).dist measurable_const)
  have hbad := measurableSet_badDraw p F S u
  have hmain : DelJointDraw D p V (badDraw p F S u) ≤
      ENNReal.ofReal (F.card * B) + compactResidual D V Q := by
    unfold DelJointDraw
    rw [Measure.bind_apply hbad hmeas.aemeasurable, ← lintegral_indicator_one hQm]
    have hbound : ∀ᵐ q ∂compactResidual D V,
        (p.π ∅ (q, V)).map (fun γ => (q, γ)) (badDraw p F S u) ≤
          ENNReal.ofReal (F.card * B) + Q.indicator 1 q := by
      filter_upwards [hpi, hmom] with q hq hm
      rw [Measure.map_apply measurable_prodMk_left hbad]
      by_cases hqQ : q ∈ Q
      · rw [Set.indicator_of_mem hqQ, Pi.one_apply]
        exact le_add_left prob_le_one
      rw [Set.indicator_of_notMem hqQ, add_zero]
      have hsub : Prod.mk q ⁻¹' badDraw p F S u ⊆ meeting p F := by
        rintro γ (h | ⟨x, hx, hd⟩)
        · exact h
        · exact absurd (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) hd) hqQ
      refine (measure_mono hsub).trans ?_
      have h1 := meeting_measure_le p ∅ (q, V) F
      have h2 : ∑ x ∈ F, p.moment ∅ (q, V) x 1 ≤ F.card * B := by
        refine (Finset.sum_le_sum fun x _ => hm x).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h1.trans h2)
    refine (lintegral_mono_ae hbound).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hQle : compactResidual D V Q ≤
      ENNReal.ofReal ((Finset.univ.filter fun x => g.index x ∈ F).card * e) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => htail x).trans_eq ?_
    rw [Finset.sum_const, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      nsmul_eq_mul]
  have h := hmain.trans (add_le_add le_rfl hQle)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- A cutoff which is one off a set of small probability has mass close to one. -/
theorem one_sub_le_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ψ : Ω → ℝ} (hψ : Measurable ψ) (h0 : ∀ z, 0 ≤ ψ z)
    (h1 : ∀ z, ψ z ≤ 1) {E : Set Ω} (hE : MeasurableSet E) (hone : ∀ z ∉ E, ψ z = 1) :
    1 - μ.real E ≤ ∫ z, ψ z ∂μ := by
  have hi : Integrable ψ μ := Integrable.of_bound hψ.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (h0 z)]; exact h1 z)
  have h : ∫ z, (1 - E.indicator (fun _ => (1 : ℝ)) z) ∂μ ≤ ∫ z, ψ z ∂μ := by
    refine integral_mono ((integrable_const _).sub ((integrable_const _).indicator hE)) hi
      fun z => ?_
    by_cases hz : z ∈ E
    · simp only [Set.indicator_of_mem hz, sub_self]; exact h0 z
    · simp only [Set.indicator_of_notMem hz, sub_zero, hone z hz, le_refl]
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hE),
    integral_const, integral_indicator_const _ hE] at h
  simpa using h

end SigmaModel.DelReverseDensity
