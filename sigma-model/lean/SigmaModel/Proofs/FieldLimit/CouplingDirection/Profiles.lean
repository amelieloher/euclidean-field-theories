module

public import SigmaModel.Proofs.FieldLimit.Weights.Weights
public import SigmaModel.Proofs.Field.Anchor.Uniform

/-! Smoothness and localization of the fixed anchor for L8181–L8185. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingDirection

theorem anchor_jet_finite {h : E2 → ℝ} (hh : IsAnchorWeight h) :
    fieldJet 1 h < ⊤ := by
  have hs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx => by
      rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun hgt => hx (hh.support x hgt)
  have hb (k : Fin 2) : ∃ B : ℝ, ∀ x : E2,
      (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ (k : ℕ) h x‖ ≤ B := by
    have hc := (hh.smooth.continuous_iteratedFDeriv (m := (k : ℕ)) (by simp)).norm
    have hcont : Continuous (fun x : E2 => (1 + ‖x‖) ^ 8 *
        ‖iteratedFDeriv ℝ (k : ℕ) h x‖) := (by fun_prop : Continuous _).mul hc
    obtain ⟨B, hB⟩ := hcont.bddAbove_range_of_hasCompactSupport
      ((hs.iteratedFDeriv k).norm.mul_left)
    exact ⟨B, fun x => hB ⟨x, rfl⟩⟩
  choose B hB using hb
  have hD : 0 ≤ max 0 (B 0) + max 0 (B 1) := by positivity
  apply (fieldJet_le_of_pointwise hD (j := 1) ?_).trans_lt ENNReal.ofReal_lt_top
  intro k hk x
  interval_cases k
  · exact (hB 0 x).trans (by linarith [le_max_right 0 (B 0), le_max_left 0 (B 1)])
  · exact (hB 1 x).trans (by linarith [le_max_right 0 (B 1), le_max_left 0 (B 0)])

variable {R n L : ℕ} [NeZero L]

theorem localized_anchor {ζ h : E2 → ℝ} (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    {m : ℝ} (hm : 1 ≤ m) : fieldLocalize ζ h m h = h := by
  obtain ⟨C, hC, H⟩ := FieldLocalization.proof ζ h hζ hh 1
  exact (H m hm h (hh.smooth.of_le (by simp)) (anchor_jet_finite hh)).2.2.2.2.2.2.2
    (fun x hx => hh.support x (lt_of_le_of_lt hm hx))

/-- The ambient smooth average of the anchor is smooth, since the weights
are supported on finitely many cells. -/
theorem smooth_anchor_ambient [NeZero R] {ζ h : E2 → ℝ}
    (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    {m : ℝ} (hm : 1 ≤ m) (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k)) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h h) := by
  obtain ⟨C, hC, H⟩ := FieldWeights.proof ζ h hζ hh
  have hs := (H m hm h (hh.smooth.of_le (by simp)) (anchor_jet_finite hh)).1
  classical
  unfold fieldSmoothAmbient
  have he (q : Site R R → Amb n) :
      (∑' z : Lattice, fieldWeight m⁻¹ (fieldLocalize ζ h m h) z •
        mobDirection (L := L) ρ c S k
          (fun x => q (mobSite (fieldCorner R R (L ^ k) z) x))) =
      ∑ z ∈ hs.toFinset, fieldWeight m⁻¹ (fieldLocalize ζ h m h) z •
        mobDirection (L := L) ρ c S k
          (fun x => q (mobSite (fieldCorner R R (L ^ k) z) x)) := by
    apply tsum_eq_sum
    intro z hz
    have hz' : fieldWeight m⁻¹ (fieldLocalize ζ h m h) z = 0 := by
      simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hz
    rw [hz', zero_smul]
  simp_rw [he]
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro z _
  apply ContDiff.const_smul
  exact hy.comp (contDiff_pi.mpr fun x =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb n)
      (mobSite (fieldCorner R R (L ^ k) z) x)).contDiff)

theorem smooth_anchor_eq (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ) (m : ℝ)
    (ζ h : E2 → ℝ) (q : Config (Site R R) n) :
    fieldSmooth (L := L) ρ c S k m ζ h h q =
      Real.sqrt (S k) • fieldMeanAnchor (L := L) ρ c S k m ζ h q := rfl

end SigmaModel.FieldCouplingDirection
