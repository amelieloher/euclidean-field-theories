module

public import SigmaModel.Proofs.Obs.Jets.JetCalculus

/-! Bounds on derivatives of sections of jointly smooth maps (P2:L3978, P2:L4131). -/

public section

namespace SigmaModel.ProfileAux

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_section_jet_le {f : P × E → F} {p : P} {x : E} {k : ℕ}
    (hf : ContDiffAt ℝ k f (p, x)) :
    ‖iteratedFDeriv ℝ k (fun y => f (p, y)) x‖ ≤ ‖iteratedFDeriv ℝ k f (p, x)‖ := by
  let L := ContinuousLinearMap.inr ℝ P E
  let g := fun z : P × E => f ((p, 0) + z)
  have hg : ContDiffAt ℝ k g (L x) := by
    have he : (p, 0) + L x = (p, x) := by simp [L]
    have hf' : ContDiffAt ℝ k f ((p, 0) + L x) := by rw [he]; exact hf
    exact hf'.comp (L x) (contDiffAt_const.add contDiffAt_id)
  have eq : (fun y => f (p, y)) = g ∘ L := by
    funext y
    simp [g, L]
  rw [eq, ObsJets.iterated_linear_precomp L hg, show L x = (0, x) by rfl]
  rw [show iteratedFDeriv ℝ k g (0, x) = iteratedFDeriv ℝ k f (p, x) by
    simp [g, iteratedFDeriv_comp_add_left]]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k f (p, x)‖ * ∏ _ : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k f (p, x)‖ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ P E))

end SigmaModel.ProfileAux
