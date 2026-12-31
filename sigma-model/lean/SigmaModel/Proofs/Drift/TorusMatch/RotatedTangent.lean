module

public import SigmaModel.Proofs.Drift.TorusMatch.AnchorFrame
import all SigmaModel.Proofs.Drift.TorusMatch.AnchorFrame

/-!
# Reading the moving tangent Gram in the original tangent coordinates,
L2231–L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter
open scoped Topology

variable {n : ℕ}

/-- The moving tangent readout expressed back in the original tangent
space. The formula extends through a zero anchor displacement. -/
noncomputable def rotatedTangent (v w : Amb n) (g : ℝ) : Amb n :=
  w - (chartScalar w g + g^2*inner ℝ v w/(1+chartScalar v g)) • v

private theorem frame_scalar (a b c N u k g p : ℝ)
    (ha : a^2 = 1-g^2*N) (hne : 1+a ≠ 0) :
    g*(N*b-a*u)*(g*(N*c-a*k)) +
      (p - (a*c+g^2*k)*u - (a*b+g^2*u)*k +
        (a*b+g^2*u)*(a*c+g^2*k)*N) =
      p - (c+g^2*k/(1+a))*u - (b+g^2*u/(1+a))*k +
        (b+g^2*u/(1+a))*(c+g^2*k/(1+a))*N := by
  let d := g^2/(1+a)
  have hd : N*d = 1-a := by
    dsimp [d]
    field_simp
    nlinarith only [ha]
  have hd' : N*d^2-2*d = -g^2 := by
    calc
      _ = (N*d-2)*d := by ring
      _ = (-1-a)*d := by rw [hd]; ring
      _ = _ := by dsimp [d]; field_simp; ring
  have hl : g*(N*b-a*u)*(g*(N*c-a*k)) +
      (p-(a*c+g^2*k)*u-(a*b+g^2*u)*k+(a*b+g^2*u)*(a*c+g^2*k)*N) =
      p-a*(c*u+b*k)-g^2*u*k+N*b*c := by
    linear_combination (N*b*c+g^2*u*k)*ha
  rw [hl]
  calc
    _ = p+(N*d-1)*(c*u+b*k)+(N*d^2-2*d)*u*k+N*b*c := by rw [hd,hd']; ring
    _ = _ := by dsimp [d]; ring

/-- Equality of the Gram products of the moving and original tangent
readouts. -/
theorem rotatedTangent_gram {e v w z : Amb n} {g : ℝ}
    (he : inner ℝ e e = 1) (hv : inner ℝ e v = 0)
    (hw : inner ℝ e w = 0) (hz : inner ℝ e z = 0)
    (h : g^2*‖v‖^2 ≤ 1) :
    inner ℝ (anchorField e v w g) (anchorField e v z g) =
      inner ℝ (rotatedTangent v w g) (rotatedTangent v z g) := by
  let a := chartScalar v g
  let b := chartScalar w g
  let c := chartScalar z g
  let N := ‖v‖^2
  let u := inner ℝ v w
  let k := inner ℝ v z
  have ha : a^2 = 1-g^2*N := chartScalar_sq v g h
  have hapos : 0 ≤ a := Real.sqrt_nonneg _
  have hne : 1+a ≠ 0 := by linarith
  have hv' : inner ℝ v e = 0 := (real_inner_comm _ _).trans hv
  have hw' : inner ℝ w e = 0 := (real_inner_comm _ _).trans hw
  have huw : inner ℝ w v = inner ℝ v w := real_inner_comm _ _
  unfold anchorField anchorCos rotatedTangent
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,he,hv,hz,hv',hw',mul_zero,
    zero_add,add_zero,sub_zero,mul_one,huw,real_inner_self_eq_norm_sq]
  calc
    _ = g*(N*b-a*u)*(g*(N*c-a*k)) +
      (inner ℝ w z - (a*c+g^2*k)*u - (a*b+g^2*u)*k +
        (a*b+g^2*u)*(a*c+g^2*k)*N) := by dsimp [a,b,c,N,u,k]; ring
    _ = inner ℝ w z - (c+g^2*k/(1+a))*u - (b+g^2*u/(1+a))*k +
        (b+g^2*u/(1+a))*(c+g^2*k/(1+a))*N := frame_scalar a b c N u k g _ ha hne
    _ = _ := by dsimp [a,b,c,N,u,k]; ring

/-- The rotated tangent field is smooth in the squared scale itself. -/
noncomputable def rotatedTangentSq (v w : Amb n) (t : ℝ) : Amb n :=
  w - (Real.sqrt (1-t*‖w‖^2) +
    t*inner ℝ v w/(1+Real.sqrt (1-t*‖v‖^2))) • v

theorem rotatedTangent_sq (v w : Amb n) (g : ℝ) :
    rotatedTangent v w g = rotatedTangentSq v w (g^2) := by
  unfold rotatedTangent rotatedTangentSq chartScalar
  rfl

theorem rotatedTangentSq_smooth (v w : Amb n) (r : ℕ) :
    ContDiffAt ℝ r (rotatedTangentSq v w) 0 := by
  have hv : ContDiffAt ℝ r (fun t : ℝ => 1-t*‖v‖^2) 0 := by fun_prop
  have hw : ContDiffAt ℝ r (fun t : ℝ => 1-t*‖w‖^2) 0 := by fun_prop
  have hv' := hv.sqrt (by norm_num)
  have hw' := hw.sqrt (by norm_num)
  unfold rotatedTangentSq
  fun_prop (disch := norm_num)

theorem rotatedTangentSq_zero (v w : Amb n) : rotatedTangentSq v w 0 = w-v := by
  simp [rotatedTangentSq]

theorem rotatedTangentSq_derivative (v w : Amb n) :
    HasDerivAt (rotatedTangentSq v w) (((‖w‖^2-inner ℝ v w)/2) • v) 0 := by
  have hv : HasDerivAt (fun t : ℝ => 1-t*‖v‖^2) (-‖v‖^2) 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      ((hasDerivAt_id (0:ℝ)).mul_const (‖v‖^2)) using 1
    · rfl
    · ring
  have hw : HasDerivAt (fun t : ℝ => 1-t*‖w‖^2) (-‖w‖^2) 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub
      ((hasDerivAt_id (0:ℝ)).mul_const (‖w‖^2)) using 1
    · rfl
    · ring
  have hv' := hv.sqrt (by norm_num)
  have hw' := hw.sqrt (by norm_num)
  have hS := (hasDerivAt_const (0:ℝ) (1:ℝ)).add hv'
  have hQ := ((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ v w)).div hS (by norm_num)
  have h := (hasDerivAt_const (0:ℝ) w).sub ((hw'.add hQ).smul_const v)
  unfold rotatedTangentSq
  convert h using 1
  · rfl
  · norm_num [Pi.add_apply, Pi.div_apply, id_eq, ← neg_smul]
    congr 1
    ring

end SigmaModel.DriftTorusMatch
