module

public import SigmaModel.Statements.Lift.Chart
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# From a five-jet action estimate to the flat score

This is the differentiation step of `LiftFlatScore` (L3883–L3888 and L3896–L3900).
-/

public section

namespace SigmaModel.LiftFlatScore

variable {Y I : Type*} [Fintype Y] [Fintype I] [DecidableEq I]

/-- Removing an output-only term preserves the input score and all its joint derivatives. -/
theorem coordDeriv_of_subtract_output
    {W : ((Y → ℝ) × (I → ℝ)) → ℝ} (c : (Y → ℝ) → ℝ)
    {S : Set ((Y → ℝ) × (I → ℝ))} {B : ℝ}
    (hW : ∀ p ∈ S, ContDiffAt ℝ 5 (fun q => W q - c q.1) p)
    (hB : ∀ j ≤ 5, ∀ p ∈ S, ‖iteratedFDeriv ℝ j (fun q => W q - c q.1) p‖ ≤ B)
    (i : I) :
    LiftJetLe 4 S B (fun p => Bg.coordDeriv i (fun z => W (p.1, z)) p.2) := by
  let F := fun q : (Y → ℝ) × (I → ℝ) => W q - c q.1
  let u : I → ℝ := Pi.single i 1
  let v : (Y → ℝ) × (I → ℝ) := (0, u)
  have hv : ‖v‖ ≤ 1 := by
    change max ‖(0 : Y → ℝ)‖ ‖u‖ ≤ 1
    simp only [norm_zero, max_le_iff, zero_le_one, true_and]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    by_cases hj : j = i
    · subst j
      simp [u]
    · simp [u, Pi.single_eq_of_ne hj]
  have he (p) (hp : ContDiffAt ℝ 5 F p) :
      Bg.coordDeriv i (fun z => W (p.1, z)) p.2 = fderiv ℝ F p v := by
    let L := ContinuousLinearMap.inr ℝ (Y → ℝ) (I → ℝ)
    have hL : HasFDerivAt (fun z : I → ℝ => (p.1, z)) L p.2 := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) (c := p.1) (x := p.2)).prodMk
        (hasFDerivAt_id p.2)
      have hL' : (0 : (I → ℝ) →L[ℝ] (Y → ℝ)).prod
          (ContinuousLinearMap.id ℝ (I → ℝ)) = L := by
        ext z <;> simp [L]
      rwa [hL'] at h
    have hf : HasFDerivAt F (fderiv ℝ F p) ((fun z : I → ℝ => (p.1, z)) p.2) :=
      (hp.differentiableAt (by norm_num)).hasFDerivAt
    have h : HasFDerivAt (fun z => F (p.1, z) + c p.1) (fderiv ℝ F p ∘SL L) p.2 := by
      simpa only [Function.comp_apply] using (hf.comp p.2 hL).add_const (c p.1)
    have heq : (fun z => F (p.1, z) + c p.1) = (fun z => W (p.1, z)) := by
      ext z
      simp [F]
    rw [← heq, Bg.coordDeriv, h.fderiv]
    rfl
  have hlocal (p) (hp : p ∈ S) :
      (fun q => Bg.coordDeriv i (fun z => W (q.1, z)) q.2) =ᶠ[nhds p]
        (fun q => fderiv ℝ F q v) :=
    ((hW p hp).eventually (by norm_num)).mono fun q hq => he q hq
  have hd (p) (hp : p ∈ S) : ContDiffAt ℝ 4 (fderiv ℝ F) p :=
    ContDiffAt.fderiv_right_succ (hW p hp)
  constructor
  · intro p hp
    exact ((hd p hp).clm_apply contDiffAt_const |>.congr_of_eventuallyEq
      (hlocal p hp)).contDiffWithinAt
  · intro j hj p hp
    rw [((hlocal p hp).iteratedFDeriv ℝ j).eq_of_nhds]
    have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    refine (norm_iteratedFDeriv_clm_apply_const (hd p hp) hj').trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
      (by simpa only [one_mul] using hB (j + 1) (by omega) p hp)

end SigmaModel.LiftFlatScore
