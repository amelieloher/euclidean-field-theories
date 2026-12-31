module

public import SigmaModel.Proofs.Step.Orbit.Perturbation
public import Mathlib.Analysis.Calculus.MeanValue

/-! The differentiated composition difference on the segment between two relative fields
(L1842–L1857). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Set

theorem segment_comp_difference {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ} {p q : D → E} {f : E → F} {x : D} {A B δ : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hp : ContDiffAt ℝ r p x) (hq : ContDiffAt ℝ r q x)
    (hposp : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j p x‖ ≤ A)
    (hposq : ∀ j ≤ r, 0 < j → ‖iteratedFDeriv ℝ j q x‖ ≤ A)
    (hd : LiftFlatScore.JetAt r (fun z => p z - q z) x δ)
    (hf : ∀ y ∈ segment ℝ (q x) (p x), LiftFlatScore.JetAt (r + 1) f y B) :
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j ((f ∘ p) - (f ∘ q)) x‖ ≤
      (Fintype.card (OrderedFinpartition j) : ℝ) * (j + 1 : ℕ) * B * δ * A ^ j := by
  have hf' (y : E) (hy : y ∈ segment ℝ (q x) (p x)) :
      LiftFlatScore.JetAt r f y B :=
    ⟨(hf y hy).smooth.of_le (by exact_mod_cast Nat.le_succ r),
      fun j hj => (hf y hy).norm_le j (hj.trans (Nat.le_succ _))⟩
  have hdiff (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j f (p x) - iteratedFDeriv ℝ j f (q x)‖ ≤ B * δ := by
    have hs (y : E) (hy : y ∈ segment ℝ (q x) (p x)) :
        DifferentiableAt ℝ (iteratedFDeriv ℝ j f) y :=
      (hf y hy).smooth.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (Nat.lt_succ_of_le hj))
    have hb (y : E) (hy : y ∈ segment ℝ (q x) (p x)) :
        ‖fderiv ℝ (iteratedFDeriv ℝ j f) y‖ ≤ B := by
      rw [norm_fderiv_iteratedFDeriv]
      exact (hf y hy).norm_le (j + 1) (by omega)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hs hb
      (convex_segment (𝕜 := ℝ) (q x) (p x)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    exact hmv.trans (mul_le_mul_of_nonneg_left
      (by simpa only [norm_iteratedFDeriv_zero] using hd.norm_le 0 (Nat.zero_le _)) hB)
  intro j hj
  refine LiftFlatScore.JetAt.comp_difference hA hB hδ hp hq
    (hf' _ (right_mem_segment ℝ _ _)) (hf' _ (left_mem_segment ℝ _ _)).smooth
    hposp hposq ?_ hdiff j hj
  intro k hk _
  have h := hd.norm_le k hk
  change ‖iteratedFDeriv ℝ k (p - q) x‖ ≤ δ at h
  rw [iteratedFDeriv_sub_apply (hp.of_le (by exact_mod_cast hk))
    (hq.of_le (by exact_mod_cast hk))] at h
  exact h

end SigmaModel.Orbit
