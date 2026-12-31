module

public import SigmaModel.Proofs.Point.DifferenceGraph.Rotation
public import SigmaModel.Proofs.Point.DifferenceGraph.Marginal
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Transfer of rotation quotients between a Gibbs law and its finite marginals
(L7400, L7429–L7431). -/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SigmaModel.DifferenceGraph

open Bg

noncomputable section

variable {n t w : ℕ}

theorem restrict_move (Q : Finset (Site t w)) (x : Q) (τ : RotPlane n) (θ : ℝ)
    (q : Config (Site t w) n) :
    Q.restrict (move x.val τ θ q) = move x τ θ (Q.restrict q) := by
  funext i
  apply Subtype.ext
  change (move x.val τ θ q i.val : Amb n) =
    (move x τ θ (Q.restrict q) i : Amb n)
  rw [move_val, move_val]
  by_cases hi : i = x
  · subst i
    simp
  · have hi' : i.val ≠ x.val := fun h => hi (Subtype.ext h)
    simp [hi, hi']

private theorem glue_move (Q : Finset (Site t w)) (x : Q) (τ : RotPlane n) (θ : ℝ)
    (q : Config Q n) (η : Config (Site t w) n) :
    move x.val τ θ (glue Q q η) = glue Q (move x τ θ q) η := by
  funext i
  by_cases hi : i ∈ Q
  · rw [glue_of_mem _ _ hi]
    have he := congrFun (restrict_move Q x τ θ (glue Q q η)) ⟨i, hi⟩
    have hq : Q.restrict (glue Q q η) = q := by
      funext j
      exact glue_of_mem q η j.property
    rw [hq] at he
    exact he
  · apply Subtype.ext
    rw [move_val, glue_of_notMem _ _ hi, glue_of_notMem _ _ hi]
    have he : i ≠ x.val := fun h => hi (h.symm ▸ x.property)
    simp [he]

/-- One-site rotations preserve the null sets of every Gibbs law, including on the plane. -/
theorem move_quasi (hn : 0 < n) (β : ℝ) (μ : Measure (Config (Site t w) n))
    [IsProbabilityMeasure μ] (hμ : IsGibbsLaw β μ) (Q : Finset (Site t w))
    (x : Q) (τ : RotPlane n) (θ : ℝ) :
    Measure.QuasiMeasurePreserving (move x.val τ θ) μ μ := by
  have hm := move_measurable x.val τ θ
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  rw [Measure.map_apply hm hs]
  obtain ⟨κ, hκ, hκe⟩ := CondUpdateKernel.proof n t w hn β Q
  have hbind : μ.bind (κ : Config (Site t w) n → Measure (Config (Site t w) n)) = μ := by
    have he : (κ : Config (Site t w) n → Measure (Config (Site t w) n)) =
        condUpdate β Q := funext hκe
    rw [he]
    exact hμ.2 Q
  have heval (s : Set (Config (Site t w) n)) (hs : MeasurableSet s) :
      μ s = ∫⁻ η, κ η s ∂μ := by
    rw [← Measure.bind_apply hs κ.aemeasurable, hbind]
  have hzero : ∀ᵐ η ∂μ, κ η s = 0 :=
    (lintegral_eq_zero_iff (κ.measurable_coe hs)).mp ((heval s hs).symm.trans hs0)
  obtain ⟨c, _, hc⟩ := conditional_domination hn β Q
  rw [heval _ (hm hs)]
  apply (lintegral_eq_zero_iff (κ.measurable_coe (hm hs))).mpr
  filter_upwards [hzero] with η hη
  rw [hκe, condUpdate, Measure.map_apply (continuous_glue Q η).measurable (hm hs)]
  rw [hκe, condUpdate, Measure.map_apply (continuous_glue Q η).measurable hs] at hη
  let A := (fun q => glue Q q η) ⁻¹' s
  have hA : MeasurableSet A := (continuous_glue Q η).measurable hs
  have h0 : productUnif Q n A = 0 := by
    have h := (hc η).2 A
    rw [Measure.smul_apply, smul_eq_mul, show condLaw β Q η A = 0 from hη,
      mul_zero] at h
    exact le_antisymm h bot_le
  have hm0 : productUnif Q n (move x τ θ ⁻¹' A) = 0 := by
    rw [← Measure.map_apply (move_preserving x τ θ).measurable hA,
      (move_preserving x τ θ).map_eq, h0]
  have hpre : (fun q => glue Q q η) ⁻¹' (move x.val τ θ ⁻¹' s) = move x τ θ ⁻¹' A := by
    ext q
    simp only [Set.mem_preimage, A, glue_move]
  rw [hpre]
  have h := (hc η).1 (move x τ θ ⁻¹' A)
  rw [Measure.smul_apply, smul_eq_mul, hm0, mul_zero] at h
  exact le_antisymm h bot_le

end

end SigmaModel.DifferenceGraph
