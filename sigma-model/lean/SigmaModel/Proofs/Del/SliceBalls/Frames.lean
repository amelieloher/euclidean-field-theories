module

public import SigmaModel.Defs.Del.Insertion
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Tangent-circle coordinates for the insertion averages of `DelSliceBalls`, P2:L3939. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open Compact Del Set Metric

noncomputable section

/-- The cross product in the Euclidean norm. -/
def cross (a b : Amb 3) : Amb 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

theorem continuous_cross : Continuous (fun p : Amb 3 × Amb 3 => cross p.1 p.2) := by
  simp only [cross, cross_apply]
  fun_prop

private theorem inner_eq_dot (a b : Amb 3) :
    inner ℝ a b = WithLp.ofLp a ⬝ᵥ WithLp.ofLp b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem inner_cross_left (a b : Amb 3) : inner ℝ a (cross a b) = 0 := by
  rw [inner_eq_dot]; exact dot_self_cross _ _

theorem inner_cross_right (a b : Amb 3) : inner ℝ b (cross a b) = 0 := by
  rw [inner_eq_dot]; exact dot_cross_self _ _

theorem cross_unit (a b : Sph 3) (h : inner ℝ (a : Amb 3) (b : Amb 3) = 0) :
    ‖cross a b‖ = 1 := by
  have ha : inner ℝ (a : Amb 3) (a : Amb 3) = 1 := by simp
  have hb : inner ℝ (b : Amb 3) (b : Amb 3) = 1 := by simp
  have hba : inner ℝ (b : Amb 3) (a : Amb 3) = 0 := by rwa [real_inner_comm]
  have he : inner ℝ (cross a b) (cross a b) = 1 := by
    simp only [inner_eq_dot] at ha hb h hba ⊢
    change crossProduct _ _ ⬝ᵥ crossProduct _ _ = 1
    rw [cross_dot_cross, ha, hb, h, hba]
    norm_num
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (cross a b)]

/-- The third vector of the orthonormal frame is the base spin. -/
def frameBasis (b a : Sph 3) (h : inner ℝ (a : Amb 3) (b : Amb 3) = 0) :
    OrthonormalBasis (Fin 3) ℝ (Amb 3) := by
  let v : Fin 3 → Amb 3 := ![(a : Amb 3), cross b a, (b : Amb 3)]
  have hb : inner ℝ (b : Amb 3) (a : Amb 3) = 0 := by rwa [real_inner_comm]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hca : inner ℝ (cross b a) (a : Amb 3) = 0 := by rw [real_inner_comm, inner_cross_right]
    have hcb : inner ℝ (cross b a) (b : Amb 3) = 0 := by rw [real_inner_comm, inner_cross_left]
    fin_cases i <;> fin_cases j <;>
      simp [v, h, hb, hca, hcb, inner_cross_left, inner_cross_right,
        cross_unit b a hb]
  let B := basisOfOrthonormalOfCardEqFinrank hv (by simp)
  exact B.toOrthonormalBasis (by simpa [B, coe_basisOfOrthonormalOfCardEqFinrank] using hv)

theorem frameBasis_eq (b a : Sph 3) (h : inner ℝ (a : Amb 3) (b : Amb 3) = 0) :
    (frameBasis b a h : Fin 3 → Amb 3) = ![(a : Amb 3), cross b a, (b : Amb 3)] := by
  unfold frameBasis
  simp only [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

private theorem frameVector_sum (frame : Sph 3 → Sph 3) (b : Sph 3)
    (v : Sph 2) :
    frameVector frame b v = (v.val 0) • (frame b : Amb 3) + (v.val 1) • cross b (frame b) :=
  rfl

theorem frameVector_distance {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (b : Sph 3) (u v : Sph 2) : ‖frameVector frame b u - frameVector frame b v‖ = dist u v := by
  let B := frameBasis b (frame b) (hf.2 b)
  let w : Amb 3 := WithLp.toLp 2
    ![u.val 0 - v.val 0, u.val 1 - v.val 1, 0]
  have hw : B.repr.symm w = frameVector frame b u - frameVector frame b v := by
    rw [← B.sum_repr_symm, Fin.sum_univ_three, frameVector_sum, frameVector_sum]
    change w 0 • B 0 + w 1 • B 1 + w 2 • B 2 = _
    have he : (B : Fin 3 → Amb 3) = ![(frame b : Amb 3), cross b (frame b), (b : Amb 3)] :=
      frameBasis_eq _ _ _
    simp [he, w]
    module
  rw [← hw, LinearIsometryEquiv.norm_map]
  have hsq : ‖w‖ ^ 2 = dist u v ^ 2 := by
    change ‖w‖ ^ 2 = ‖(u : Amb 2) - v‖ ^ 2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp [w, PiLp.sub_apply]
  exact (pow_left_inj₀ (norm_nonneg _) dist_nonneg two_ne_zero).mp hsq

theorem frameVector_mem {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (b : Sph 3) (u : Sph 2) : ‖frameVector frame b u‖ = 1 ∧
      inner ℝ (frameVector frame b u) (b : Amb 3) = 0 := by
  have h := (EuclideanSpace.real_norm_sq_eq (u : Amb 2))
  rw [norm_eq_of_mem_sphere, one_pow, Fin.sum_univ_two] at h
  rw [frameVector_sum]
  have ha := (hf.2 b)
  have hab : inner ℝ (b : Amb 3) (frame b : Amb 3) = 0 := by rwa [real_inner_comm]
  have hcross := cross_unit b (frame b) hab
  constructor
  · have hn : ‖u.val 0 • (frame b : Amb 3) + u.val 1 • cross b (frame b)‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hcross, norm_eq_of_mem_sphere,
        mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
        inner_cross_right,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg (u.val 0 • (frame b : Amb 3) + u.val 1 • cross b (frame b))]
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ha,
      real_inner_comm (b : Amb 3) (cross b (frame b)), inner_cross_left]
    ring

/-- Every unit tangent vector is obtained from a circle coordinate. -/
theorem frameVector_surjective {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (b a : Sph 3) (h : inner ℝ (a : Amb 3) (b : Amb 3) = 0) :
    ∃ v : Sph 2, frameVector frame b v = (a : Amb 3) := by
  let B := frameBasis b (frame b) (hf.2 b)
  let w := B.repr (a : Amb 3)
  have he : (B : Fin 3 → Amb 3) = ![(frame b : Amb 3), cross b (frame b), (b : Amb 3)] :=
    frameBasis_eq _ _ _
  have hw₂ : w 2 = 0 := by
    have hb : inner ℝ (b : Amb 3) (a : Amb 3) = 0 := by rwa [real_inner_comm]
    simp [w, B, OrthonormalBasis.repr_apply_apply, frameBasis_eq, hb]
  have hn : ‖w‖ = 1 := by simp [w]
  let v : Amb 2 := WithLp.toLp 2 ![w 0, w 1]
  have hv : ‖v‖ = 1 := by
    have hs : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_three]
      simp [v, hw₂]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hs |>.trans hn
  refine ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv⟩, ?_⟩
  have hsum := B.sum_repr (a : Amb 3)
  rw [Fin.sum_univ_three] at hsum
  change w 0 • B 0 + w 1 • B 1 + w 2 • B 2 = _ at hsum
  simpa [he, frameVector_sum, v, hw₂] using hsum

end

end SigmaModel.DelSliceBalls

