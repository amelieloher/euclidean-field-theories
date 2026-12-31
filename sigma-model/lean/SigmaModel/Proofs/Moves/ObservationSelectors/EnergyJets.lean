module

public import SigmaModel.Proofs.Moves.PenaltyJets.Regularity
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Chart regularity of the spin energy for CompactObservationSelectors
P2:L1592–1598, L1632–1640, L1732–1734.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

private theorem normalizedExtension_scale_add {X : Type*} {n : ℕ}
    (F G : Config X n → ℝ) (a : ℝ) :
    normalizedExtension (fun q => a * (F q + G q)) =
      fun v => a * (normalizedExtension F v + normalizedExtension G v) := by
  funext v
  unfold normalizedExtension
  split_ifs <;> simp

/-- The regular-energy bounds and the penalty bounds give uniform first to third site jets
of the scaled spin energy on the fine chart. -/
theorem spinEnergy_chart_jets {n : ℕ} (hn : 3 ≤ n) (d : Tests) (hd : d.Valid)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (a : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      ∀ (U : Config (Site R R) n → ℝ), IsRegularEnergy d.τ C c U →
      let F := fun q => a * spinEnergy d U q
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart d.τ)) ∧
        ∀ q ∈ chart d.τ, ∀ j, 1 ≤ j → j ≤ 3 →
          ∀ (I : Fin j → Site R R) (v : Fin j → Amb n), (∀ i, ‖v i‖ ≤ 1) →
            |jet F q I v| ≤ J := by
  obtain ⟨D, hD, hP⟩ := CompactPenaltyRegularity.proof n hn d hd c hc
  refine ⟨1 + |a| * (C + D), by positivity, fun R _ hR U hU => ?_⟩
  intro F
  obtain ⟨hV, -⟩ := hP R hR
  have he : normalizedExtension F = a •
      (normalizedExtension U + normalizedExtension (d.V : Config (Site R R) n → ℝ)) :=
    normalizedExtension_scale_add U d.V a
  refine ⟨?_, fun q hq j hj hj' I v hv => ?_⟩
  · rw [he]
    exact (hU.1.add hV.1).const_smul a
  have ho := CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart (R := R) (n := n) d.τ)
  have hmem := CompactLocalCentres.ambientChart_coe _ q hq
  have hU' := (hU.1.contDiffAt (ho.mem_nhds hmem)).of_le
    (show (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  have hV' := (hV.1.contDiffAt (ho.mem_nhds hmem)).of_le
    (show (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  have hjet : jet F q I v = a * (jet U q I v + jet d.V q I v) := by
    unfold jet
    have hsum : ContDiffAt ℝ (j : ℕ)
        (normalizedExtension U + normalizedExtension (d.V : Config (Site R R) n → ℝ))
        (fun x => (q x : Amb n)) := hU'.add hV'
    rw [he, iteratedFDeriv_const_smul_apply hsum, iteratedFDeriv_add_apply hU' hV']
    simp [mul_add]
  have hexp : Real.exp (-c * diameter I) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ (diameter I : ℝ) := by positivity
    nlinarith)
  have h₁ := (hU.2.2.1 q hq j hj (hj'.trans (by decide)) I v hv).trans
    (mul_le_of_le_one_right hC.le hexp)
  have h₂ := (hV.2.2.1 q hq j hj (hj'.trans (by decide)) I v hv).trans
    (mul_le_of_le_one_right hD.le hexp)
  rw [hjet, abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (abs_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

end SigmaModel.CompactObservationSelectors
