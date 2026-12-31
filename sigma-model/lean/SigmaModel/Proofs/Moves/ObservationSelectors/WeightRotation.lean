module

public import SigmaModel.Proofs.Moves.ObservationSelectors.WeightValidity
public import SigmaModel.Proofs.Compact.LocalCentres.Rotation

/-!
# Spin-rotation invariance of the observation-stage weights
P2:L1736–1738, L1769.

The local increment and all chord tests are rotation invariant, as is the
zonal average with a simultaneously rotated direction.
-/

public section

open Set MeasureTheory SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors.WeightData

noncomputable section

variable {R n : ℕ} [NeZero R] {P : WeightData R n} {hn : 3 ≤ n}
variable {C agr : ℝ} {s l : ℕ} {U : Config (Site R R) n → ℝ}
variable {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}

open SigmaModel.CompactLocalCentres (chord_rotate)

private theorem increment_rot (hΔ : LocalIncrement P.tests.τ C agr s l P.margin U Δ)
    (hA : P.supportSites ⊆ ball P.centre l) (hinc : P.increment = Δ P.supportSites)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) {q q' : Config (Site R R) n}
    (hf : ∀ x ∉ P.supportSites, q x = q' x) :
    computedSpinIncrement P.tests P.supportSites P.margin P.increment
      (rotConfig a q) (rotConfig a q') =
        computedSpinIncrement P.tests P.supportSites P.margin P.increment q q' := by
  classical
  have hp : (rotConfig a q, rotConfig a q') ∈
      IncrementPairs P.tests.τ P.supportSites P.margin ↔
      (q, q') ∈ IncrementPairs P.tests.τ P.supportSites P.margin := by
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr
    · exact ⟨fun _ => hf, fun _ x hx => by simp only [rotConfig, hf x hx]⟩
    · exact forall_congr' fun e => by simp only [chord_rotate]
  unfold computedSpinIncrement penaltyIncrement guardedIncrement
  simp only [chord_rotate, hinc]
  by_cases hq : (q, q') ∈ IncrementPairs P.tests.τ P.supportSites P.margin
  · rw [ite_eq_left hq, ite_eq_left (hp.mpr hq), (hΔ _ _ hA).2.1 _ hq a]
  · rw [ite_eq_right hq, ite_eq_right (fun h => hq (hp.mp h))]

theorem accept_rot (hΔ : LocalIncrement P.tests.τ C agr s l P.margin U Δ)
    (hA : P.supportSites ⊆ ball P.centre l) (hinc : P.increment = Δ P.supportSites)
    (hcut : ∀ x ∉ P.supportSites, P.cutoff x = 0)
    (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) (z : Sph n) :
    P.Accept hn (rotConfig a q) (rotSpin a z) ↔ P.Accept hn q z := by
  have hF (t : ℝ) : fineFlow hn P.cutoff (rotSpin a z) t (rotConfig a q) =
      rotConfig a (fineFlow hn P.cutoff z t q) := by
    funext x
    simp only [fineFlow_apply, rotConfig, MovesInitialSelectors.flowSphere_rot]
  have he : P.energy hn (rotConfig a q) (rotSpin a z) = P.energy hn q z := by
    funext t
    unfold energy
    rw [hF, increment_rot hΔ hA hinc a (fun x hx => (fineFlow_fixed hn z t q (hcut x hx)).symm)]
  have hP (r : ℕ) : squarePower (rotConfig a q) P.centre r = squarePower q P.centre r := by
    unfold squarePower
    simp only [chord_rotate]
  have hE (x : Site R R) : P.tests.Ezero (rotConfig a q) x = P.tests.Ezero q x := by
    unfold Tests.Ezero
    simp only [chord_rotate]
  unfold Accept BufferGuard curvature
  simp only [he, hF, chord_rotate, hE, hP]

theorem weight_rot (hR : 3 ≤ R) (hr : 1 ≤ P.margin)
    (hΔ : LocalIncrement P.tests.τ C agr s l P.margin U Δ)
    (hA : P.supportSites ⊆ ball P.centre l) (hinc : P.increment = Δ P.supportSites)
    (hcut : ∀ x ∉ P.supportSites, P.cutoff x = 0)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (o : Sph n)
    (hC : IsClosed (P.rawSet hn o)) (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n)
    (z : Sph n) : P.weight hn ε o (rotConfig a q) (rotSpin a z) = P.weight hn ε o q z := by
  let G (z : Sph n) (v : Config P.readSet n) :=
    (P.rawSet hn o).indicator (fun _ => (1 : ℝ)) (v, z)
  have hG (m : Sph n) : Measurable (G m) :=
    (measurable_const.indicator hC.measurableSet).comp (measurable_id.prodMk measurable_const)
  change Bg.zonalAverage ε (G (rotSpin a z)) (rotConfig a (q ∘ Subtype.val)) =
    Bg.zonalAverage ε (G z) (q ∘ Subtype.val)
  refine zonalAverage_rot (by omega : 0 < n) hε hε' a (hG _).stronglyMeasurable ?_ _
  intro v
  have hr' : ∀ x ∈ P.readSet,
      P.extendRead o (rotConfig a v) x = rotConfig a (P.extendRead o v) x := by
    intro x hx
    rw [P.extendRead_inside o (rotConfig a v) ⟨x, hx⟩]
    change rotSpin a (v ⟨x, hx⟩) = rotSpin a (P.extendRead o v x)
    rw [P.extendRead_inside o v ⟨x, hx⟩]
  have h : (rotConfig a v, rotSpin a z) ∈ P.rawSet hn o ↔ (v, z) ∈ P.rawSet hn o := by
    change P.Accept hn (P.extendRead o (rotConfig a v)) (rotSpin a z) ↔
      P.Accept hn (P.extendRead o v) z
    rw [P.accept_congr hn hR hr hΔ hA hinc hcut hr', accept_rot hΔ hA hinc hcut]
  by_cases hv : (v, z) ∈ P.rawSet hn o
  · simp only [G, indicator_of_mem hv, indicator_of_mem (h.mpr hv)]
  · simp only [G, indicator_of_notMem hv, indicator_of_notMem (h.not.mpr hv)]

end
end SigmaModel.CompactObservationSelectors.WeightData
