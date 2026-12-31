module

public import SigmaModel.Statements.Geom.ShortRotation
public import SigmaModel.Defs.Compact.Tests
import SigmaModel.Proofs.Geom.ShortRotation.Projection
import SigmaModel.Proofs.Tools.SphereBasics.Geometry
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
# The pointwise bound of one step of the error expansion

Support for `TiltProjectedCoupling` (P2:L5636–5647): the block mean is close to the parent
spin to second order, and the projection of the one step error `e_l - Q e_{l+1}` gains the
product of small chords.
-/

public section

open SigmaModel.Compact
open scoped InnerProductSpace

namespace SigmaModel.TiltProjectedCoupling

variable {n : ℕ}

/-- The tangential projection as a linear map. -/
@[expose] noncomputable def projCLM (v : Amb n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ v).smulRight v

theorem projCLM_apply (v z : Amb n) : projCLM v z = Bg.spinProj v z := by
  simp [projCLM, Bg.spinProj]

private theorem proj_self (v : Sph n) : Bg.spinProj (v : Amb n) (v : Amb n) = 0 := by
  have h : inner ℝ (v : Amb n) v = (1 : ℝ) := by simp
  rw [Bg.spinProj, h, one_smul, sub_self]

private theorem norm_hat {m : Amb n} (hm : m ≠ 0) : ‖hat m‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]

private theorem norm_smul_hat {m : Amb n} (hm : m ≠ 0) : ‖m‖ • hat m = m := by
  rw [hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm), one_smul]

section block

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (X : ι → Sph n) (α : Sph n)

private theorem mean_sub (h1 : ∑ i, w i = 1) :
    (∑ i, w i • (X i : Amb n)) - α = ∑ i, w i • ((X i : Amb n) - α) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]

theorem norm_mean_le_one (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    ‖∑ i, w i • (X i : Amb n)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ((Finset.sum_congr rfl fun i _ => ?_).trans h1))
  rw [norm_smul, Real.norm_of_nonneg (h0 i), Tools.spin_norm, mul_one]

theorem norm_mean_sub_le (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    ‖(∑ i, w i • (X i : Amb n)) - α‖ ≤ ∑ i, w i * dist (X i) α := by
  rw [mean_sub w X α h1]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [norm_smul, Real.norm_of_nonneg (h0 i), Subtype.dist_eq, dist_eq_norm]

/-- The second order bound for the length of a block mean, P2:L5636–5638. -/
theorem one_sub_norm_mean_le (h1 : ∑ i, w i = 1) :
    1 - ‖∑ i, w i • (X i : Amb n)‖ ≤ (1 / 2) * ∑ i, w i * dist (X i) α ^ 2 := by
  have hsq : ∀ i, dist (X i) α ^ 2 = 2 - 2 * inner ℝ (X i : Amb n) (α : Amb n) := by
    intro i
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, Tools.spin_norm, Tools.spin_norm]
    ring
  have hsum : (∑ i, w i * dist (X i) α ^ 2) =
      2 - 2 * inner ℝ (∑ i, w i • (X i : Amb n)) (α : Amb n) := by
    have e : ∀ i, w i * dist (X i) α ^ 2 =
        w i * 2 - 2 * (w i * inner ℝ (X i : Amb n) (α : Amb n)) := fun i => by
      rw [hsq]
      ring
    simp only [e, sum_inner, real_inner_smul_left, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, h1, one_mul]
  have hin : inner ℝ (∑ i, w i • (X i : Amb n)) (α : Amb n) ≤ ‖∑ i, w i • (X i : Amb n)‖ := by
    refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [Tools.spin_norm, mul_one]
  rw [hsum]
  linarith

/-- The direction of the block mean is within twice the mean chord of any unit vector. -/
theorem dist_hat_mean_le (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hm : (∑ i, w i • (X i : Amb n)) ≠ 0) :
    ‖hat (∑ i, w i • (X i : Amb n)) - α‖ ≤ 2 * ∑ i, w i * dist (X i) α := by
  have h2 := norm_mean_sub_le w X α h0 h1
  have h3 := norm_mean_le_one w X h0 h1
  generalize (∑ i, w i • (X i : Amb n)) = m at hm h2 h3 ⊢
  have h4 : ‖hat m - m‖ = 1 - ‖m‖ := by
    have e : hat m - m = (1 - ‖m‖) • hat m := by
      rw [sub_smul, one_smul, norm_smul_hat hm]
    rw [e, norm_smul, norm_hat hm, mul_one, Real.norm_of_nonneg (by linarith)]
  have h5 : 1 - ‖m‖ ≤ ‖m - α‖ := by
    have h := norm_sub_norm_le (α : Amb n) m
    rw [Tools.spin_norm, norm_sub_rev] at h
    exact h
  calc ‖hat m - α‖ ≤ ‖hat m - m‖ + ‖m - α‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [h4]; linarith

end block

/-- The projected one step error off the failure patches, P2:L5644–5647. -/
theorem proj_error_le (v : Sph n) (m m' w w' : Amb n) (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hm1 : ‖m‖ ≤ 1) (hm1' : ‖m'‖ ≤ 1) {h h' Cr : ℝ} (hh : 1 - ‖m‖ ≤ h) (hh' : 1 - ‖m'‖ ≤ h')
    (hCr : 0 ≤ Cr)
    (hrot : ‖Bg.spinProj (hat m) ((w' - hat m') - (w - hat m))‖ ≤
      Cr * ‖hat m - hat m'‖ * ‖w - hat m‖ * (‖w - hat m‖ + ‖hat m - hat m'‖))
    (hz : ‖(w' - hat m') - (w - hat m)‖ ≤ ‖hat m - hat m'‖ * ‖w - hat m‖) :
    ‖Bg.spinProj (v : Amb n) ((w' - w) - (m' - m))‖ ≤
      h * ‖hat m - v‖ + h' * ‖hat m' - v‖ +
        (Cr + 2) * (‖hat m - hat m'‖ * ‖w - hat m‖ *
          (‖w - hat m‖ + ‖hat m - hat m'‖ + ‖hat m - v‖)) := by
  obtain ⟨z, hzdef⟩ : ∃ z, z = (w' - hat m') - (w - hat m) := ⟨_, rfl⟩
  rw [← hzdef] at hrot hz
  have he : (w' - w) - (m' - m) = (hat m' - m') - (hat m - m) + z := by
    rw [hzdef]
    abel
  have hterm : ∀ b : Amb n, b ≠ 0 → ‖b‖ ≤ 1 → ∀ k, 1 - ‖b‖ ≤ k →
      ‖projCLM (v : Amb n) (hat b - b)‖ ≤ k * ‖hat b - v‖ := by
    intro b hb hb1 k hk
    have e : hat b - b = (1 - ‖b‖) • hat b := by
      rw [sub_smul, one_smul, norm_smul_hat hb]
    have hp : projCLM (v : Amb n) (hat b) = Bg.spinProj (v : Amb n) (hat b - v) := by
      rw [← projCLM_apply, map_sub, projCLM_apply _ (v : Amb n), proj_self, sub_zero]
    rw [e, map_smul, norm_smul, Real.norm_of_nonneg (by linarith), hp]
    refine mul_le_mul hk ?_ (norm_nonneg _) (le_trans (by linarith) hk)
    exact Tools.spinProj_norm_le v _
  have hzv : ‖projCLM (v : Amb n) z‖ ≤
      Cr * ‖hat m - hat m'‖ * ‖w - hat m‖ * (‖w - hat m‖ + ‖hat m - hat m'‖) +
        2 * ‖hat m - v‖ * (‖hat m - hat m'‖ * ‖w - hat m‖) := by
    rw [projCLM_apply]
    have hd := ShortRotation.projection_difference (hat m) (v : Amb n) z
      (norm_hat hm).le (Tools.spin_norm v).le
    have ht := norm_le_norm_add_norm_sub' (Bg.spinProj (v : Amb n) z) (Bg.spinProj (hat m) z)
    refine ht.trans (add_le_add hrot (hd.trans ?_))
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  rw [← projCLM_apply, he, map_add, map_sub]
  refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_)
  refine (add_le_add (add_le_add (hterm m' hm' hm1' h' hh') (hterm m hm hm1 h hh)) hzv).trans ?_
  have ha := norm_nonneg (hat m - hat m')
  have hη := norm_nonneg (w - hat m)
  have hd := norm_nonneg (hat m - (v : Amb n))
  nlinarith [mul_nonneg (mul_nonneg ha hη) hd, mul_nonneg hCr (mul_nonneg (mul_nonneg ha hη) hd),
    mul_nonneg (mul_nonneg ha hη) hη, mul_nonneg (mul_nonneg ha hη) ha]

end SigmaModel.TiltProjectedCoupling
