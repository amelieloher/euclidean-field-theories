module

public import SigmaModel.Proofs.Lift.FlatKinetic.Jets

/-!
# Pointwise jet bounds for `LiftFlatKinetic`

Bounds through order five at one point, used on the closed chart box in L3892–L3894.
-/

public section

open ContinuousLinearMap

namespace SigmaModel.LiftFlatProof

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure PointJets (r : ℕ) (x : E) (C : ℝ) (f : E → F) : Prop where
  smooth : ContDiffAt ℝ r f x
  bound : ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ C

namespace PointJets

variable {r : ℕ} {x : E} {A C : ℝ} {f : E → F}

theorem nonneg (hf : PointJets r x A f) : 0 ≤ A := (norm_nonneg _).trans (hf.bound 0 (by omega))

theorem weaken (hf : PointJets r x A f) (h : A ≤ C) : PointJets r x C f :=
  ⟨hf.smooth, fun j hj => (hf.bound j hj).trans h⟩

theorem add (hf : PointJets r x A f) {g : E → F} (hg : PointJets r x C g) :
    PointJets r x (A + C) (fun y => f y + g y) := by
  refine ⟨hf.smooth.add hg.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ENat) ≤ r := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.smooth.of_le hj') (hg.smooth.of_le hj')]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound j hj) (hg.bound j hj))

theorem sub (hf : PointJets r x A f) {g : E → F} (hg : PointJets r x C g) :
    PointJets r x (A + C) (fun y => f y - g y) := by
  refine ⟨hf.smooth.sub hg.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ENat) ≤ r := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hf.smooth.of_le hj') (hg.smooth.of_le hj')]
  exact (norm_sub_le _ _).trans (add_le_add (hf.bound j hj) (hg.bound j hj))

theorem smul (hf : PointJets r x A f) (c : ℝ) :
    PointJets r x (|c| * A) (fun y => c • f y) := by
  refine ⟨contDiffAt_const.smul hf.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ENat) ≤ r := by exact_mod_cast hj
  rw [iteratedFDeriv_const_smul_apply' (hf.smooth.of_le hj'), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.bound j hj) (abs_nonneg _)

theorem linear (hf : PointJets r x A f) (M : F →L[ℝ] G) :
    PointJets r x (‖M‖ * A) (fun y => M (f y)) := by
  refine ⟨M.contDiff.contDiffAt.comp x hf.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ENat) ≤ r := by exact_mod_cast hj
  exact (M.norm_iteratedFDeriv_comp_left hf.smooth hj').trans
    (mul_le_mul_of_nonneg_left (hf.bound j hj) (norm_nonneg _))

theorem bilinear (hf : PointJets r x A f) {g : E → G} (hg : PointJets r x C g)
    (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1) :
    PointJets r x ((2 : ℝ) ^ r * A * C) (fun y => B (f y) (g y)) := by
  refine ⟨(B.contDiff.contDiffAt.comp x hf.smooth).clm_apply hg.smooth, fun j hj => ?_⟩
  have hj' : (j : WithTop ENat) ≤ r := by exact_mod_cast hj
  have h := norm_jet_bilinear B (hf.smooth.of_le hj') (hg.smooth.of_le hj')
    (A := A) (C := C) (a := 1) (c := 1) hf.nonneg hg.nonneg zero_le_one zero_le_one
      (fun i hi => by simpa only [one_pow, mul_one] using hf.bound i (hi.trans hj))
      (fun i hi => by simpa only [one_pow, mul_one] using hg.bound i (hi.trans hj))
  simp only [max_self, one_pow, mul_one] at h
  exact h.trans ((mul_le_of_le_one_left (by have := hf.nonneg; have := hg.nonneg; positivity)
    hB).trans (by
      have := hf.nonneg
      have := hg.nonneg
      gcongr
      norm_num))

theorem finiteSum {ι : Type*} (S : Finset ι) {f : ι → E → F} {A : ι → ℝ}
    (h : ∀ i ∈ S, PointJets r x (A i) (f i)) :
    PointJets r x (∑ i ∈ S, A i) (fun y => ∑ i ∈ S, f i y) := by
  refine ⟨cd_sum S (fun i hi => (h i hi).smooth), fun j hj => ?_⟩
  have hj' : (j : WithTop ENat) ≤ r := by exact_mod_cast hj
  exact norm_jet_sum S (fun i hi => (h i hi).smooth.of_le hj') fun i hi => (h i hi).bound j hj

theorem precomp (M : E →L[ℝ] E) (hM : ‖M‖ ≤ 1) (hf : PointJets r (M x) A f) :
    PointJets r x A (fun y => f (M y)) := by
  refine ⟨hf.smooth.comp x M.contDiff.contDiffAt, fun j hj => ?_⟩
  have hj' : (j : WithTop ENat) ≤ r := by exact_mod_cast hj
  have h := norm_jet_affine M 0 x j (by simpa only [zero_add] using hf.smooth.of_le hj')
  simp only [zero_add] at h
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hM)).trans
    (hf.bound j hj))

end PointJets
end SigmaModel.LiftFlatProof
