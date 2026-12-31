module

public import SigmaModel.Proofs.Stiff.GluedCovariance.Reindex
public import SigmaModel.Proofs.Stiff.DiskExtension.Potential

/-!
# Site coordinates of the matched disk (P2:L2834–2855)
The affine insertion at one site and its action on the site gradient.
-/

public section

namespace SigmaModel.MatchedChangeGrid

open GluedCovariance CentreDiskExtension Stiff
open Finset

variable {ι κ : Type} [DecidableEq ι] [Fintype κ] {d : ℕ}

/-- Inserting a vector at its site adds it to that site vector. -/
theorem site_add_siteIns (z : EuclidCoords ι d) (x y : ι) (v : Amb d) :
    euclidSite (siteIns x v + z) y = (if y = x then v else 0) + euclidSite z y := by
  ext a
  change siteIns x v (y, a) + z (y, a) = ((if y = x then v else 0) : Amb d) a + z (y, a)
  rw [siteIns_apply]
  split_ifs <;> rfl

/-- A linear restriction reads the inserted vector exactly at preimages of its site. -/
theorem pull_siteIns_apply (i : κ → ι) (x : ι) (v : Amb d) (y : κ) :
    siteL κ d (pullL i (siteIns x v)) y = if i y = x then v else 0 := by
  rw [siteL_apply]
  ext a
  change siteIns x v (i y, a) = ((if i y = x then v else 0) : Amb d) a
  rw [siteIns_apply]
  split_ifs <;> rfl

variable [Fintype ι]

/-- Bounding all unit site directions bounds the Hilbert norm of the site gradient. -/
theorem norm_siteGrad_le {f : EuclidCoords ι d → ℝ} {z : EuclidCoords ι d} {x : ι} {K : ℝ}
    (h : ∀ v : Amb d, ‖v‖ ≤ 1 → |fderiv ℝ f z (siteIns x v)| ≤ K) :
    ‖euclidSite (euclidGrad f z) x‖ ≤ K := by
  let v := euclidSite (euclidGrad f z) x
  have hv : siteIns x v = ∑ a : Fin d, v a • (Pi.single (x,a) 1 : EuclidCoords ι d) := by
    funext c
    rcases c with ⟨y, b⟩
    rw [siteIns_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    by_cases hy : y = x
    · simp [hy]
    · simp [hy]
  have hsq : fderiv ℝ f z (siteIns x v) = ‖v‖ ^ 2 := by
    rw [hv, map_sum, EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, pow_two]
    rfl
  by_cases hzero : ‖v‖ = 0
  · change ‖v‖ ≤ K
    rw [hzero]
    exact (abs_nonneg _).trans (h 0 (by simp))
  · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hzero]
    have he := h (‖v‖⁻¹ • v) hunit
    rw [map_smul, map_smul, smul_eq_mul, hsq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hzero, one_mul, abs_of_nonneg hp.le] at he
    exact he

end SigmaModel.MatchedChangeGrid
