module

public import SigmaModel.Proofs.Drift.FoldedJets.MatrixReadout
public import SigmaModel.Proofs.Drift.FoldedJets.DeterminantOrder
public import SigmaModel.Proofs.Drift.FoldedJets.ExactInput
import all SigmaModel.Proofs.Drift.FoldedJets.ParentPhase

/-!
# Remainder orders for the parent-chart determinant and precision,
L1911, L1919–1920, L2225–2228.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open Filter Asymptotics
open scoped Matrix Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

def radialScaled (g : ℝ) : Matrix X X ℝ :=
  fun x y => -I.prec x y / 2 * ‖outBase (v (I.parent x)) g -
    outBase (v (I.parent y)) g‖^2

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem radial_scale (g : ℝ) : radialMatrix I v g = g^2 • radialScaled I v g := by
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold radialMatrix radialScaled scaledRef
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem radial_scaled_smooth (x y : X) {r : ℕ∞} :
    ContDiff ℝ r (fun g => radialScaled I v g x y) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).comp
    ((out_base_smooth _).sub (out_base_smooth _)))

omit [Fintype Y] in
theorem parent_logdet_order :
    let A (g : ℝ) := Matrix.of I.ops.cov * radialMatrix I v g
    (fun g => Real.log (1+A g).det - ((A g).trace - ((A g)^2).trace/2)) =O[𝓝 0]
      (fun g => g^6) := by
  intro A
  apply logdet_remainder_order A (fun g => Matrix.of I.ops.cov * radialScaled I v g)
  · intro x y
    rw [show (fun g => (Matrix.of I.ops.cov * radialScaled I v g) x y) =
        fun g => ∑ z, I.ops.cov x z * radialScaled I v g z y by
      funext g; rw [Matrix.mul_apply]; rfl]
    exact (ContDiff.sum fun z _ => contDiff_const.mul
      (radial_scaled_smooth I v z y (r := 0))).continuous.continuousAt
  · intro g
    unfold A
    rw [radial_scale, Matrix.mul_smul]

omit [Fintype Y] in
theorem normal_det_near (hC : (Matrix.of I.ops.cov).PosDef)
    (hprec : Matrix.of I.prec = (Matrix.of I.ops.cov)⁻¹) :
    ∀ᶠ g in 𝓝 0, (normalMatrix I v g).det ≠ 0 := by
  have h : Continuous (fun g => (normalMatrix I v g).det) :=
    (matrix_det_smooth (normalMatrix I v) (normal_matrix_smooth I v (r := 0))).continuous
  apply h.continuousAt.eventually_ne
  rw [normalMatrix, radial_scale, zero_pow (by decide : 2 ≠ 0), zero_smul,
    add_zero,hprec]
  exact hC.inv.det_pos.ne'

def mixedScaled (g : ℝ) (w : X → Amb (d+1)) (y : X) : ℝ :=
  ∑ x, I.prec x y * inner ℝ
    (outBase (v (I.parent y)) g - outBase (v (I.parent x)) g) (w x)

omit [Fintype Y] [DecidableEq X] in
theorem mixed_scaled_eq (g : ℝ) (w : X → Amb (d+1))
    (hw : ∀ x, inner ℝ (scaledRef I v g x) (w x) = 0) (y : X) :
    mixedScalar I v g w y = g * mixedScaled I v g w y := by
  unfold mixedScalar mixedScaled
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : scaledRef I v g y - scaledRef I v g x =
      g • (outBase (v (I.parent y)) g - outBase (v (I.parent x)) g) := by
    unfold scaledRef
    module
  have h := congrArg (fun a => inner ℝ a (w x)) he
  rw [inner_sub_left, hw x, sub_zero, real_inner_smul_left] at h
  rw [h]
  ring

omit [Fintype Y] in
theorem normal_remainder_order (hC : (Matrix.of I.ops.cov).PosDef)
    (hprec : Matrix.of I.prec = (Matrix.of I.ops.cov)⁻¹)
    (w : ℝ → X → Amb (d+1)) (hw : ∀ x, ContinuousAt (fun g => w g x) 0)
    (htan : ∀ᶠ g in 𝓝 0, ∀ x, inner ℝ (scaledRef I v g x) (w g x) = 0) :
    (fun g => normalForm I v g (w g) - normalApprox I v g (w g)) =O[𝓝 0]
      (fun g => g^6) := by
  let C := Matrix.of I.ops.cov
  let N := normalMatrix I v
  let B := radialScaled I v
  let m (g : ℝ) := mixedScaled I v g (w g)
  let A (g : ℝ) := C * B g * C * B g * (N g)⁻¹
  let R (g : ℝ) := ∑ i, ∑ j, A g i j * m g i * m g j
  have hR : ContinuousAt R 0 := by
    have hN (i j : X) : ContinuousAt (fun g => (N g)⁻¹ i j) 0 :=
      (normal_inv_smooth I v 0 ((normal_det_near I v hC hprec).self_of_nhds)
        i j (r := 0)).continuousAt
    have hm (i : X) : ContinuousAt (fun g => m g i) 0 := by
      unfold m mixedScaled
      exact tendsto_finsetSum _ (fun x _ => continuousAt_const.mul
        (((out_base_smooth (v (I.parent i)) (r := 0)).continuous.continuousAt.sub
          (out_base_smooth (v (I.parent x)) (r := 0)).continuous.continuousAt).inner (hw x)))
    have hA (i j : X) : ContinuousAt (fun g => A g i j) 0 := by
      unfold A
      simp only [Matrix.mul_apply]
      apply tendsto_finsetSum
      intro a _
      apply ContinuousAt.mul _ (hN a j)
      apply tendsto_finsetSum
      intro b _
      apply ContinuousAt.mul _ (radial_scaled_smooth I v b a (r := 0)).continuous.continuousAt
      apply tendsto_finsetSum
      intro c _
      apply ContinuousAt.mul _ continuousAt_const
      apply tendsto_finsetSum
      intro e _
      exact continuousAt_const.mul (radial_scaled_smooth I v e c (r := 0)).continuous.continuousAt
    unfold R
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hA i j).mul (hm i)).mul (hm j)
  have he : (fun g => normalForm I v g (w g) - normalApprox I v g (w g)) =ᶠ[𝓝 0]
      fun g => g^6 * R g := by
    filter_upwards [htan, normal_det_near I v hC hprec] with g htan' hN
    have hi : (N g)⁻¹ - (C - C * radialMatrix I v g * C) = g^4 • A g := by
      have h := inverse_two_terms C⁻¹ (radialMatrix I v g)
        (isUnit_iff_ne_zero.mpr hC.inv.det_pos.ne')
        (isUnit_iff_ne_zero.mpr (by simpa [N,normalMatrix,hprec] using hN))
      rw [Matrix.nonsing_inv_nonsing_inv C (isUnit_iff_ne_zero.mpr hC.det_pos.ne')] at h
      have he : C⁻¹ + radialMatrix I v g = N g := by unfold C N normalMatrix; rw [hprec]
      rw [he] at h
      rw [h, radial_scale I v g]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, A, B]
      congr 1
      ring
    change (N g)⁻¹ - (C - C * radialMatrix I v g * C) = _ at hi
    unfold N C at hi
    unfold normalForm normalApprox R
    simp only [← Finset.sum_sub_distrib, ← sub_mul, ← Matrix.sub_apply, hi,
      Matrix.smul_apply, smul_eq_mul, mixed_scaled_eq I v g (w g) htan', m]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact ((isBigO_refl (fun g : ℝ => g^6) (𝓝 0)).mul
    (hR.isBigO_one ℝ)).congr' he.symm (by simp)

end

end SigmaModel.DriftFoldedJets
