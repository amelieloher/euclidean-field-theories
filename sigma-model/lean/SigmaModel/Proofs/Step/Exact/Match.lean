module

public import SigmaModel.Statements.Step.Formal
import SigmaModel.Proofs.Step.Exact.EnergyAffine
import SigmaModel.Proofs.Step.Exact.Matching
import SigmaModel.Proofs.Step.Symmetry.Symmetry
import SigmaModel.Proofs.Step.Orders.Proof
import SigmaModel.Proofs.Step.FormalBounds.Parts
import SigmaModel.Proofs.Step.FormalBounds.Assembly
import SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-! FormalMatch, the five polynomial families and their affine compensation (L1964–L1968). -/

public section

namespace SigmaModel

open FormalContraction ExactMatch

private theorem match_of_bounds (hBounds : FormalBounds.Stmt) :
    FormalMatch.Stmt := by
  intro 𝒞 g O sym κ C ε ε' h n a σ N hσ hbox
  let I := formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane
  have hs : sym.Nonempty := by
    rcases h.symm with hs | ⟨hs, _⟩
    · rw [hs]
      exact ⟨(false,false,false), by simp [turnCodes]⟩
    · rw [hs]
      exact Finset.univ_nonempty
  obtain ⟨hAff, hE₂, hE₄, hodd⟩ := plane_energy_facts h n a
  have horder := FormalOrders.proof 𝒞 g O sym κ C ε ε' h n a σ N hσ hbox
    Lattice Lattice Periods.plane Periods.plane (plane_coarse g) 0
  obtain ⟨_, _, _, _, _, _, _, hOuter₂, hOuter₄⟩ := horder
  have hSym := (FormalSymmetry.proof 𝒞 g O sym κ C ε ε' h n a σ N hσ hbox).2
  obtain ⟨c, b, hc, hb⟩ := StepSymmetry.regular_small h
  let B := max N b
  have hb' : O.SmallOn g Periods.plane Periods.plane c B := by
    cases hb
    constructor <;> exact ObsEnergy.kernel_mono (by assumption)
      (le_max_right _ _) (le_max_right _ _)
  have hbox' : InBox σ (fun _ => B) a :=
    fun p hp S => (hbox p hp S).trans (le_max_left _ _)
  obtain ⟨ρ, K, hρ, _, hbound⟩ := hBounds n g.side 𝒞.c₀ c B σ hc hσ
  have hB := hbound g sym h.regular.grid.lawful rfl hs Lattice Lattice
    Periods.plane Periods.plane (plane_coarse g) O a hb' hbox'
  have h₂ : (I.second 0).NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) K := by
    simpa only [I, formalInput, StepOps.fold_plane] using (hB.2.1 0).2.2.1
  have h₄ : (I.fourth 0).NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) K := by
    simpa only [I, formalInput, StepOps.fold_plane] using (hB.2.1 0).2.2.2.1
  have hE : (I.energyCoef 2).NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) K := by
    simpa only [I, FormalInput.energyCoef, formalInput, StepOps.fold_plane] using
      (hB.2.1 0).2.2.2.2.1 2 (by decide)
  have ha₂ := degree_affine (I.second 0) (I.energyCoef 2) ρ hρ h₂ hE hAff
  have ha₄ := degree_affine (I.fourth 0) (I.energyCoef 2) ρ hρ h₄ hE hAff
  have hd : MatchData I := ⟨hs, hOuter₂, hOuter₄, hE₂, hE₄,
    fun γ hg => (hSym γ hg).1, fun γ hg => (hSym γ hg).2.1,
    fun γ hg => (hSym γ hg).2.2, ha₂, ha₄⟩
  refine ⟨match_second hd, match_fourth hd, hAff, ?_, hodd, ?_⟩
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ha₂
    · exact ha₄
  · intro F hF
    have norm : F.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) K := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
      rcases hF with rfl | rfl | rfl <;> assumption
    exact affine_abs_summable (by norm_num : 0 ≤ (0 : ℝ))
      (family_of_anchor_norm hρ (by norm_num : 0 ≤ (0 : ℝ)) (by linarith) norm)

theorem FormalMatch.proof : FormalMatch.Stmt :=
  match_of_bounds (FormalBounds.proof_of FormalBoundsParts.proof)

end SigmaModel
