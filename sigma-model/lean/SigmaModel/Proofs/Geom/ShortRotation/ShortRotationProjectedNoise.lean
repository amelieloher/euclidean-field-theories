module

public import SigmaModel.Proofs.Geom.ShortRotation.Projection
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry

/-! ShortRotationProjectedNoise, P2:L5644–5647.
The small-chord estimate follows from the plane rotation formula. -/

public section

namespace SigmaModel

open Bg Tools
open scoped RealInnerProductSpace

namespace ShortRotation

private theorem projected_rotation_small {n : ℕ} (u u' : Sph n) (z : Amb n)
    (ha : dist u u' ≤ 1) :
    ‖spinProj u (shortestRotation u u' z - z)‖ ≤
      dist u u' * (4 * |inner ℝ (u : Amb n) z| + dist u u' * ‖z‖) := by
  let a := dist u u'
  let c := inner ℝ (u : Amb n) (u' : Amb n)
  let x := inner ℝ (u : Amb n) z
  let y := inner ℝ ((u' : Amb n) - u) z
  let k := (1 + c)⁻¹ * (2 * x + y)
  have hd : ‖(u' : Amb n) - u‖ = a := by
    rw [show a = dist u u' from rfl, dist_comm, Subtype.dist_eq, dist_eq_norm]
  have hc : 1 / 2 ≤ c := inner_ge_half_of_chord u u' (by rwa [hd])
  have hi : 0 ≤ (1 + c)⁻¹ := by positivity
  have hi' : (1 + c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hy : |y| ≤ a * ‖z‖ := by
    dsimp only [y]
    rw [← hd]
    exact abs_real_inner_le_norm _ _
  have hk : |k| ≤ 2 * |x| + a * ‖z‖ := by
    rw [show k = (1 + c)⁻¹ * (2 * x + y) from rfl, abs_mul, abs_of_nonneg hi]
    calc
      _ ≤ 1 * |2 * x + y| := mul_le_mul_of_nonneg_right hi' (abs_nonneg _)
      _ ≤ 2 * |x| + a * ‖z‖ := by
        rw [one_mul]
        have h := abs_add_le (2 * x) y
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
        linarith only [h, hy]
  have hp : ‖spinProj u (u' : Amb n)‖ ≤ a := by
    have h := spinProj_sub_norm_le_chord u u' u
    rw [LocChordWindow.proj_self, sub_zero, hd] at h
    exact h
  have he : shortestRotation u u' z - z =
      -(k • ((u : Amb n) + u')) + (2 * x) • (u' : Amb n) := by
    rw [Shortest.rotation_apply]
    have hinner : inner ℝ ((u : Amb n) + u') z = 2 * x + y := by
      simp only [x, y, inner_add_left, inner_sub_left]
      ring
    rw [hinner]
    change z - k • ((u : Amb n) + u') + (2 * x) • (u' : Amb n) - z = _
    abel
  have hproj : spinProj u (shortestRotation u u' z - z) =
      (2 * x - k) • spinProj u (u' : Amb n) := by
    rw [he]
    have hself : inner ℝ (u : Amb n) u = 1 := by simp
    simp only [spinProj, inner_add_right, inner_neg_right, real_inner_smul_right,
      hself, smul_add, smul_sub, smul_smul]
    module
  rw [hproj, norm_smul, Real.norm_eq_abs]
  have hcoef : |2 * x - k| ≤ 4 * |x| + a * ‖z‖ := by
    have ht := abs_add_le (2 * x) (-k)
    rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
    linarith only [ht, hk]
  calc
    _ ≤ (4 * |x| + a * ‖z‖) * a := mul_le_mul hcoef hp (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ShortRotation

theorem ShortRotationProjectedNoise.proof : ShortRotationProjectedNoise.Stmt := by
  intro n
  refine ⟨2, by norm_num, ?_⟩
  intro u u' v w O _ _ hO hrot η a
  let z := (O - ContinuousLinearMap.id ℝ (Amb n)) η
  have ha : 0 ≤ a := dist_nonneg
  have hz : ‖z‖ ≤ a * ‖η‖ := by
    dsimp only [z]
    rw [← show ‖O - ContinuousLinearMap.id ℝ (Amb n)‖ = a from hO]
    exact ContinuousLinearMap.le_opNorm _ _
  change ‖spinProj v z‖ ≤ 2 * a * ‖η‖ * (‖η‖ + a + dist u v)
  by_cases hlarge : 1 ≤ a
  · calc
      _ ≤ ‖z‖ := spinProj_norm_le v z
      _ ≤ a * ‖η‖ := hz
      _ ≤ 2 * a * ‖η‖ * (‖η‖ + a + dist u v) := by
        have h : 1 ≤ 2 * (‖η‖ + a + dist u v) := by
          linarith [norm_nonneg η, dist_nonneg (x := u) (y := v)]
        calc
          _ ≤ (a * ‖η‖) * (2 * (‖η‖ + a + dist u v)) := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left h (mul_nonneg ha (norm_nonneg η))
          _ = _ := by ring
  · have hsmall : a ≤ 1 := le_of_lt (lt_of_not_ge hlarge)
    have hchord : ‖(u' : Amb n) - u‖ = a := by
      rw [show a = dist u u' from rfl, dist_comm, Subtype.dist_eq, dist_eq_norm]
    have hinner := inner_ge_half_of_chord u u' (by rwa [hchord])
    have hrot' := hrot (by linarith)
    have hze : z = shortestRotation u u' η - η := by
      dsimp only [z]
      rw [hrot', sub_apply, ContinuousLinearMap.id_apply]
    have hrad : inner ℝ (u : Amb n) η = -‖η‖ ^ 2 / 2 := by
      have hsq : ‖η‖ ^ 2 = 2 - 2 * inner ℝ (u : Amb n) (w : Amb n) := by
        dsimp only [η]
        rw [norm_sub_sq_real, spin_norm, spin_norm, real_inner_comm (w : Amb n)]
        ring
      rw [show η = (w : Amb n) - u from rfl, inner_sub_right]
      have hu : inner ℝ (u : Amb n) u = 1 := by simp
      rw [hu, ← show η = (w : Amb n) - u from rfl]
      linarith only [hsq]
    have hp := ShortRotation.projected_rotation_small u u' η hsmall
    rw [← hze, hrad, abs_of_nonpos (by linarith [sq_nonneg ‖η‖] : -‖η‖ ^ 2 / 2 ≤ 0)] at hp
    have hp' : ‖spinProj u z‖ ≤ a * ‖η‖ * (2 * ‖η‖ + a) := by
      calc
        _ ≤ _ := hp
        _ = _ := by ring
    have hdiff := ShortRotation.projection_difference (u : Amb n) (v : Amb n) z
      (by simp) (by simp)
    rw [← dist_eq_norm (u : Amb n) (v : Amb n), ← Subtype.dist_eq] at hdiff
    have hd : ‖spinProj v z - spinProj u z‖ ≤ 2 * dist u v * (a * ‖η‖) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hz (by positivity))
    calc
      ‖spinProj v z‖ ≤ ‖spinProj v z - spinProj u z‖ + ‖spinProj u z‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (spinProj v z - spinProj u z) (spinProj u z)
      _ ≤ 2 * dist u v * (a * ‖η‖) + a * ‖η‖ * (2 * ‖η‖ + a) := add_le_add hd hp'
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg ha ha) (norm_nonneg η)]

end SigmaModel
