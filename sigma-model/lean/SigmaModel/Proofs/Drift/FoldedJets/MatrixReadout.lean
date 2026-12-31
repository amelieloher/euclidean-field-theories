module

public import SigmaModel.Proofs.Drift.FoldedJets.ParentPhase
public import SigmaModel.Proofs.Drift.FoldedJets.SampleLinear
public import SigmaModel.Proofs.Drift.FoldedJets.PrecisionRemainder

/-!
# The finite trace and mixed precision polynomials in the Step numerator,
L1911, L1919–1920 and L2225–2228.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput
open scoped Matrix

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)
    (Z : X → Amb (d+1)) (g : ℝ)
    (hg : ∀ y, g^2*‖v y‖^2 ≤ 1/4)

local notation "φ" => legValue (pole d) (fun y => liftTail (v y)) Z

omit [Fintype X] [Fintype Y] [DecidableEq X] in
include hg in
theorem path_ref_read (x : X) : pathRef I φ x g = scaledRef I v g x :=
  (path_out_chart v Z g (I.parent x)).trans (out_base_chart _ g (hg _)).symm

omit [Fintype X] [Fintype Y] [DecidableEq X] in
include hg in
theorem path_radial_read (x y : X) : pathRadial I φ x y g = radialMatrix I v g x y := by
  unfold pathRadial radialMatrix
  rw [path_ref_read I v Z g hg, path_ref_read I v Z g hg, real_inner_self_eq_norm_sq]
  rfl

omit [Fintype Y] [DecidableEq X] in
include hg in
theorem path_cov_radial_read (x y : X) :
    pathCovRadial I φ x y g = (Matrix.of I.ops.cov * radialMatrix I v g) x y := by
  unfold pathCovRadial
  rw [Matrix.mul_apply, tsum_fintype]
  simp only [path_radial_read I v Z g hg, Matrix.of_apply, smul_eq_mul]

omit [Fintype Y] in
include hg in
theorem path_trace_read :
    (∑ x, pathTrace I φ x g) =
      let A := Matrix.of I.ops.cov * radialMatrix I v g
      A.trace - (A^2).trace / 2 := by
  dsimp only
  unfold pathTrace
  simp only [path_cov_radial_read I v Z g hg, tsum_fintype, Finset.sum_sub_distrib,
    smul_eq_mul, ← Finset.mul_sum, Matrix.trace, pow_two, Matrix.diag_apply, Matrix.mul_apply]
  ring

def normalApprox (g : ℝ) (w : X → Amb (d+1)) : ℝ :=
  let C : Matrix X X ℝ := Matrix.of I.ops.cov
  ∑ i, ∑ j, (C - C * radialMatrix I v g * C) i j *
    mixedScalar I v g w i * mixedScalar I v g w j

omit [Fintype Y] [DecidableEq X] in
include hg in
theorem path_mixed_read (U : X → ℝ → Amb (d+1)) (w : X → Amb (d+1))
    (hU : ∀ x, U x g = g • w x) (y : X) :
    pathMixed I φ U y g = g * mixedScalar I v g w y := by
  unfold pathMixed mixedScalar
  simp only [tsum_fintype, path_ref_read I v Z g hg, hU, real_inner_smul_right,
    smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype Y] [DecidableEq X] in
include hg in
theorem path_tangent_read (U : X → ℝ → Amb (d+1)) (w : X → Amb (d+1))
    (hU : ∀ x, U x g = g • w x) :
    (∑ x, pathTangent I φ U x g) = g^2 * normalApprox I v g w := by
  let A : Matrix X X ℝ := Matrix.of I.ops.cov * radialMatrix I v g
  let C : Matrix X X ℝ := Matrix.of I.ops.cov
  have hsum (i : X) : (∑ j, (I.ops.cov i j * pathMixed I φ U j g -
      ∑ k, A i k * (I.ops.cov k j * pathMixed I φ U j g))) =
        g * ∑ j, (C-A*C) i j * mixedScalar I v g w j := by
    simp only [path_mixed_read I v Z g hg U w hU, Matrix.sub_apply, Matrix.mul_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change C i j * (g * mixedScalar I v g w j) -
      (∑ k, A i k * (C k j * (g * mixedScalar I v g w j))) = _
    rw [show (∑ k, A i k * (C k j * (g * mixedScalar I v g w j))) =
        (∑ k, A i k * C k j) * (g * mixedScalar I v g w j) by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring]
    ring
  unfold pathTangent normalApprox
  simp only [tsum_fintype, path_cov_radial_read I v Z g hg, path_ref_read I v Z g hg,
    hU, real_inner_smul_right, smul_eq_mul]
  change (∑ x, ∑ i, I.prec x i * (g * inner ℝ (scaledRef I v g i) (w x)) *
      (∑ j, (I.ops.cov i j * pathMixed I φ U j g -
        ∑ k, A i k * (I.ops.cov k j * pathMixed I φ U j g)))) = _
  simp_rw [hsum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  have hf : (∑ x, I.prec x i * (g * inner ℝ (scaledRef I v g i) (w x))) =
      g * mixedScalar I v g w i := by
    unfold mixedScalar
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hf]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end

end SigmaModel.DriftFoldedJets
