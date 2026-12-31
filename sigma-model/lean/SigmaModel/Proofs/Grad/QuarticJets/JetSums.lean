module

public import SigmaModel.Proofs.Stiff.Taylor.JetOrder

/-!
# Bounds for finite linear combinations of labelled jets, P2:L2529–2536

These use the same labelled jets as the Stiff Taylor proof. The only
smoothness needed is at the point of differentiation.
-/

public section

namespace SigmaModel.GradQuarticJets

open ConditionalTaylor (JetData)

section

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : JetData E X} {m : ℕ}
  {J : Fin m → Fin Q.m} {f g : E → F} {C D : ℝ}

theorem norm_jet_add_le (hf : ContDiffAt ℝ m f Q.p) (hg : ContDiffAt ℝ m g Q.p)
    (h₁ : ‖Q.jet f J‖ ≤ C) (h₂ : ‖Q.jet g J‖ ≤ D) :
    ‖Q.jet (fun p => f p + g p) J‖ ≤ C + D := by
  unfold JetData.jet at *
  change ‖iteratedFDeriv ℝ m (f + g) Q.p _‖ ≤ _
  rw [iteratedFDeriv_add_apply hf hg]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem norm_jet_sum_le {ι : Type*} {s : Finset ι} {u : ι → E → F} {A : ι → ℝ}
    (hs : ∀ i ∈ s, ContDiffAt ℝ m (u i) Q.p)
    (h : ∀ i ∈ s, ‖Q.jet (u i) J‖ ≤ A i) :
    ‖Q.jet (fun p => ∑ i ∈ s, u i p) J‖ ≤ ∑ i ∈ s, A i := by
  unfold JetData.jet at *
  rw [iteratedFDeriv_fun_sum_apply hs]
  simp only [sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

theorem norm_jet_smul_le (hf : ContDiffAt ℝ m f Q.p) (h : ‖Q.jet f J‖ ≤ C) (c : ℝ) :
    ‖Q.jet (fun p => c • f p) J‖ ≤ |c| * C := by
  unfold JetData.jet at *
  rw [iteratedFDeriv_const_smul_apply' hf, smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end

end SigmaModel.GradQuarticJets
