module

public import SigmaModel.Defs.Join.Variation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sphere algebra for `JoinContVariation` (A5, P2:L4162–4171 replaced)

The variation and drift fields in ambient coordinates, their derivatives along a tangent
direction, and the sums over the three coordinate directions.
-/

public section

namespace SigmaModel.JoinContVariationSphere

/-- `joinVector` for an ambient spin. -/
noncomputable def vec (c : Sph 3) (w : Amb 3) (a : Fin 3) : Amb 3 :=
  joinDefect c w • EuclideanSpace.single a (1 : ℝ) - w a • (w - (c : Amb 3))

/-- The derivative of `vec` in the direction `u`. -/
noncomputable def vecD (c : Sph 3) (w u : Amb 3) (a : Fin 3) : Amb 3 :=
  (-inner ℝ (c : Amb 3) u) • EuclideanSpace.single a (1 : ℝ) -
    (w a • u + u a • (w - (c : Amb 3)))

/-- `joinDrift` for an ambient spin. -/
noncomputable def drift (c : Sph 3) (w : Amb 3) : Amb 3 :=
  ((1 + joinDefect c w) / 3) • ((c : Amb 3) - inner ℝ (c : Amb 3) w • w)

/-- The derivative of `drift` in the direction `u`. -/
noncomputable def driftD (c : Sph 3) (w u : Amb 3) : Amb 3 :=
  ((1 + joinDefect c w) / 3) •
      (-(inner ℝ (c : Amb 3) w • u + inner ℝ (c : Amb 3) u • w)) +
    (-inner ℝ (c : Amb 3) u / 3) • ((c : Amb 3) - inner ℝ (c : Amb 3) w • w)

/-- The normalized curve in terms of `vec` and `drift`. -/
theorem joinCurve_eq (c w : Sph 3) (a : Fin 3) (k τ : ℝ) :
    joinCurve c w a k τ =
      ‖(w : Amb 3) + (τ * k) • vec c w a + (τ ^ 2 * k ^ 2 / 2) • drift c w‖⁻¹ •
        ((w : Amb 3) + (τ * k) • vec c w a + (τ ^ 2 * k ^ 2 / 2) • drift c w) :=
  (rfl)

section Deriv

variable {c : Sph 3} {g : ℝ → Amb 3} {u : Amb 3} {t : ℝ}

private theorem hasDerivAt_inner_target (hg : HasDerivAt g u t) :
    HasDerivAt (fun x => inner ℝ (c : Amb 3) (g x)) (inner ℝ (c : Amb 3) u) t := by
  simpa only [inner_zero_left, add_zero] using
    (hasDerivAt_const t (c : Amb 3)).inner ℝ hg

private theorem hasDerivAt_defect (hg : HasDerivAt g u t) :
    HasDerivAt (fun x => joinDefect c (g x)) (-inner ℝ (c : Amb 3) u) t :=
  (hasDerivAt_inner_target hg).const_sub 1

theorem hasDerivAt_vec (hg : HasDerivAt g u t) (a : Fin 3) :
    HasDerivAt (fun x => vec c (g x) a) (vecD c (g t) u a) t := by
  have ha : HasDerivAt (fun x => g x a) (u a) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt t hg
  exact ((hasDerivAt_defect hg).smul_const _).sub (ha.smul (hg.sub_const _))

theorem hasDerivAt_drift (hg : HasDerivAt g u t) :
    HasDerivAt (fun x => drift c (g x)) (driftD c (g t) u) t :=
  (((hasDerivAt_defect hg).const_add 1).div_const 3).smul
    (((hasDerivAt_inner_target hg).smul hg).const_sub (c : Amb 3))

end Deriv

theorem differentiableAt_vec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Sph 3) (a : Fin 3) {w : X → Amb 3} {x : X} (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y => vec c (w y) a) x := by
  have ha : DifferentiableAt ℝ (fun y => w y a) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt.comp x hw
  have hd : DifferentiableAt ℝ (fun y => joinDefect c (w y)) x :=
    (differentiableAt_const _).sub ((differentiableAt_const _).inner ℝ hw)
  exact (hd.smul_const _).sub (ha.smul (hw.sub_const _))

theorem differentiableAt_drift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Sph 3) {w : X → Amb 3} {x : X} (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y => drift c (w y)) x := by
  have hi : DifferentiableAt ℝ (fun y => inner ℝ (c : Amb 3) (w y)) x :=
    (differentiableAt_const _).inner ℝ hw
  have hd : DifferentiableAt ℝ (fun y => joinDefect c (w y)) x :=
    (differentiableAt_const _).sub hi
  exact (((differentiableAt_const _).add hd).mul_const _).smul
    ((differentiableAt_const _).sub (hi.smul hw))

private theorem sum_mul_eq_inner (x y : Amb 3) : ∑ a : Fin 3, x a * y a = inner ℝ x y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem inner_single (x : Amb 3) (a : Fin 3) :
    inner ℝ x (EuclideanSpace.single a (1 : ℝ)) = x a ∧
      inner ℝ (EuclideanSpace.single a (1 : ℝ)) x = x a := by
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]

private theorem single_coord (a : Fin 3) : (EuclideanSpace.single a (1 : ℝ)) a = 1 := by simp

private theorem target_self (c : Sph 3) : inner ℝ (c : Amb 3) (c : Amb 3) = 1 := by
  rw [real_inner_self_eq_norm_sq]
  simp

section Unit

variable (c : Sph 3) {w u : Amb 3}

theorem inner_vec (hw : ‖w‖ = 1) (a : Fin 3) : inner ℝ w (vec c w a) = 0 := by
  simp only [vec, inner_sub_right, real_inner_smul_right, (inner_single _ _).1,
    real_inner_self_eq_norm_sq, hw, joinDefect, joinBond]
  rw [real_inner_comm (c : Amb 3) w]
  ring

theorem inner_drift (hw : ‖w‖ = 1) : inner ℝ w (drift c w) = 0 := by
  simp only [drift, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hw]
  rw [real_inner_comm (c : Amb 3) w]
  ring

/-- The derivative of the tangency relation of `vec`. -/
theorem inner_vecD_add (hw : ‖w‖ = 1) (hu : inner ℝ w u = 0) (a : Fin 3) :
    inner ℝ w (vecD c w u a) + inner ℝ (vec c w a) u = 0 := by
  simp only [vec, vecD, inner_sub_right, inner_add_right, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left, (inner_single _ _).1, (inner_single _ _).2,
    real_inner_self_eq_norm_sq, hw, hu, joinDefect, joinBond]
  rw [real_inner_comm (c : Amb 3) w]
  ring

theorem inner_vecD (hu : inner ℝ w u = 0) (a : Fin 3) :
    inner ℝ u (vecD c w u a) = -(w a * ‖u‖ ^ 2) := by
  simp only [vecD, inner_sub_right, inner_add_right, real_inner_smul_right,
    (inner_single _ _).1, real_inner_self_eq_norm_sq]
  rw [real_inner_comm w u, hu, real_inner_comm (c : Amb 3) u]
  ring

private theorem inner_drift_velocity (hu : inner ℝ w u = 0) :
    inner ℝ u (drift c w) = (1 + joinDefect c w) / 3 * inner ℝ (c : Amb 3) u := by
  simp only [drift, real_inner_smul_right, inner_sub_right]
  rw [real_inner_comm w u, hu, real_inner_comm (c : Amb 3) u]
  ring

private theorem inner_driftD_velocity (hu : inner ℝ w u = 0) :
    inner ℝ u (driftD c w u) =
      -((1 - joinDefect c w) * (1 + joinDefect c w) * ‖u‖ ^ 2 +
        inner ℝ (c : Amb 3) u ^ 2) / 3 := by
  have h1 : inner ℝ (c : Amb 3) w = 1 - joinDefect c w := by simp [joinDefect, joinBond]
  simp only [driftD, inner_add_right, inner_neg_right, real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, h1]
  rw [real_inner_comm w u, hu, real_inner_comm (c : Amb 3) u]
  ring

private theorem norm_vec_sq (hw : ‖w‖ = 1) (a : Fin 3) :
    ‖vec c w a‖ ^ 2 = joinDefect c w ^ 2 +
      2 * joinDefect c w * ((c : Amb 3) a * w a) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [vec, inner_sub_right, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left, (inner_single _ _).1, (inner_single _ _).2, single_coord,
    real_inner_self_eq_norm_sq w, hw, target_self, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, joinDefect, joinBond]
  rw [real_inner_comm (c : Amb 3) w]
  ring

private theorem inner_vec_vecD (hw : ‖w‖ = 1) (hu : inner ℝ w u = 0) (a : Fin 3) :
    inner ℝ (vec c w a) (vecD c w u a) =
      -(joinDefect c w * inner ℝ (c : Amb 3) u) +
      joinDefect c w * ((c : Amb 3) a * u a) -
      inner ℝ (c : Amb 3) u * ((c : Amb 3) a * w a) := by
  have hu' : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hu
  simp only [vec, vecD, inner_sub_right, inner_add_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, (inner_single _ _).1, (inner_single _ _).2,
    single_coord, real_inner_self_eq_norm_sq w, hw, hu, target_self,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, joinDefect, joinBond]
  rw [real_inner_comm (c : Amb 3) w]
  ring

private theorem norm_vecD_sq (hw : ‖w‖ = 1) (hu : inner ℝ w u = 0) (a : Fin 3) :
    ‖vecD c w u a‖ ^ 2 = inner ℝ (c : Amb 3) u ^ 2 +
      2 * joinDefect c w * (u a * u a) + ‖u‖ ^ 2 * (w a * w a) +
      2 * inner ℝ (c : Amb 3) u * (w a * u a) -
      2 * inner ℝ (c : Amb 3) u * ((c : Amb 3) a * u a) := by
  have hu' : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hu
  rw [← real_inner_self_eq_norm_sq]
  simp only [vecD, inner_sub_right, inner_add_right, inner_sub_left, inner_add_left,
    real_inner_smul_right, real_inner_smul_left, (inner_single _ _).1, (inner_single _ _).2,
    single_coord, real_inner_self_eq_norm_sq w, real_inner_self_eq_norm_sq u, hw, hu, hu',
    target_self, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, joinDefect, joinBond]
  rw [real_inner_comm (c : Amb 3) w, real_inner_comm (c : Amb 3) u]
  ring

/-- The `κ²`, `κχ` and `χ²` parts of the generator: only the first survives. -/
theorem generator_sum (hw : ‖w‖ = 1) (hu : inner ℝ w u = 0) (k κ : ℝ) :
    ∑ a : Fin 3, (‖κ • vec c w a + k • vecD c w u a‖ ^ 2 +
        2 * inner ℝ u ((k * κ) • drift c w + (k ^ 2 / 2) • driftD c w u) -
        ‖u‖ ^ 2 * ‖k • vec c w a‖ ^ 2) =
      κ ^ 2 * (2 * joinDefect c w + joinDefect c w ^ 2) := by
  have h (a : Fin 3) : ‖κ • vec c w a + k • vecD c w u a‖ ^ 2 +
        2 * inner ℝ u ((k * κ) • drift c w + (k ^ 2 / 2) • driftD c w u) -
        ‖u‖ ^ 2 * ‖k • vec c w a‖ ^ 2 =
      (κ ^ 2 - ‖u‖ ^ 2 * k ^ 2) * ‖vec c w a‖ ^ 2 +
        2 * κ * k * inner ℝ (vec c w a) (vecD c w u a) + k ^ 2 * ‖vecD c w u a‖ ^ 2 +
        (2 * k * κ * inner ℝ u (drift c w) + k ^ 2 * inner ℝ u (driftD c w u)) := by
    rw [norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, inner_add_right]
    ring
  simp only [h, norm_vec_sq c hw, inner_vec_vecD c hw hu, norm_vecD_sq c hw hu,
    inner_drift_velocity c hu, inner_driftD_velocity c hu]
  have s1 : ∑ a : Fin 3, w a * w a = 1 := by
    rw [sum_mul_eq_inner, real_inner_self_eq_norm_sq, hw, one_pow]
  have s2 : ∑ a : Fin 3, w a * u a = 0 := by rw [sum_mul_eq_inner, hu]
  have s3 : ∑ a : Fin 3, u a * u a = ‖u‖ ^ 2 := by
    rw [sum_mul_eq_inner, real_inner_self_eq_norm_sq]
  have s4 : ∑ a : Fin 3, (c : Amb 3) a * u a = inner ℝ (c : Amb 3) u := sum_mul_eq_inner _ _
  have s5 : ∑ a : Fin 3, (c : Amb 3) a * w a = 1 - joinDefect c w := by
    rw [sum_mul_eq_inner]
    simp [joinDefect, joinBond]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, s3, s4,
    s5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The squared first derivatives on the plateau. -/
theorem square_sum (hw : ‖w‖ = 1) (hu : inner ℝ w u = 0) :
    ∑ a : Fin 3, (2 * inner ℝ u (vecD c w u a)) ^ 2 = 4 * (‖u‖ ^ 2) ^ 2 := by
  have s1 : ∑ a : Fin 3, w a * w a = 1 := by
    rw [sum_mul_eq_inner, real_inner_self_eq_norm_sq, hw, one_pow]
  have h (a : Fin 3) : (2 * -(w a * ‖u‖ ^ 2)) ^ 2 = 4 * (‖u‖ ^ 2) ^ 2 * (w a * w a) := by ring
  simp only [inner_vecD c hu, h, ← Finset.mul_sum, s1, mul_one]

end Unit

end SigmaModel.JoinContVariationSphere
