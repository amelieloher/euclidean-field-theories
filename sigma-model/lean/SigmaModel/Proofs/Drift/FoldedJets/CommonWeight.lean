module

public import SigmaModel.Proofs.Drift.FoldedJets.ParentWeight

/-!
# The same exact Gaussian weight in the common pole chart,
L2250–2263.
-/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ} (I : SigmaModel.FormalInput X Y)
    (v : Y → Amb d) (g : ℝ) (hg : 0 < g)

omit [Fintype X] [AddCommGroup X] [DecidableEq X] in
theorem common_graph_base (w : X → Amb (d+1))
    (htan : ∀ x, inner ℝ (pole d) (w x) = 0)
    (hw : ∀ x, g^2*‖readTail (w x)‖^2 ≤ 1/4) (x : X) :
    graphAmbient (commonRef (X := X) (d := d)) (g • w) x =
      pole d + g • outBase (readTail (w x)) g := by
  unfold graphAmbient commonRef
  change Real.sqrt (1-‖g • w x‖^2) • pole d + g • w x = _
  rw [graph_pole_eq _ (by rw [real_inner_smul_right,htan x,mul_zero]), tail_scale,
    out_base_chart _ g (hw x)]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
include hg in
theorem common_ambient_read (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (w : X → Amb (d+1)) (htan : ∀ x, inner ℝ (pole d) (w x) = 0)
    (hw : ∀ x, g^2*‖readTail (w x)‖^2 ≤ 1/4) :
    ambientRead I v g (graphAmbient (commonRef (X := X) (d := d)) (g • w)) =
      (w,parentProjection I v g w) := by
  apply Prod.ext
  · funext x
    let T : X → Sph (d+1) := commonRef
    let z : Bg.SpinTangent (T x) := ⟨g • w x, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change inner ℝ (pole d) (g • w x) = 0
      rw [real_inner_smul_right,htan x,mul_zero]⟩
    have hp := tangent_graph_projection (T x) z
    change tang (pole d) (graphAmbient T (g • w) x) = g • w x at hp
    change g⁻¹ • tang (pole d) (graphAmbient T (g • w) x) = w x
    rw [hp,smul_smul,inv_mul_cancel₀ hg.ne',one_smul]
  · funext x
    let q := graphAmbient (commonRef (X := X) (d := d)) (g • w) x
    let T := parentSpin I v g x
    have hT : (T : Amb (d+1)) = scaledRef I v g x := parent_spin_val I v g hv x
    have hdiff : q - (T : Amb (d+1)) =
        g • (outBase (readTail (w x)) g - outBase (v (I.parent x)) g) := by
      rw [hT, scaledRef, show q = _ from common_graph_base g w htan hw x]
      module
    have ht : tang (T : Amb (d+1)) q =
        g • tang (T : Amb (d+1))
          (outBase (readTail (w x)) g - outBase (v (I.parent x)) g) := by
      have h := congrArg (tangL (T : Amb (d+1))) hdiff
      rw [map_sub, GaussianCoordinates.tang_apply, GaussianCoordinates.tang_apply,
        tang_self_zero, sub_zero, map_smul, GaussianCoordinates.tang_apply] at h
      exact h
    change g⁻¹ • tang (scaledRef I v g x) q =
      tang (scaledRef I v g x) _
    rw [← hT, ht, smul_smul, inv_mul_cancel₀ hg.ne',one_smul]

include hg in
theorem common_weight_eq {κ : Lattice → ℝ} (D : ExactInputData I κ) (k : ℕ)
    (hv : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (w : X → Amb (d+1)) (hw : ∀ x, g^2*‖w x‖^2 ≤ 1/4)
    (hread : ∀ x, g^2*‖readTail (w x)‖^2 ≤ 1/4)
    (htan : ∀ x, inner ℝ (pole d) (w x) = 0)
    (hcap : ambientCap I v g (graphAmbient (commonRef (X := X) (d := d)) (g • w))) :
    scaledGaussianWeight (commonRef (X := X) (d := d))
      (Matrix.of I.full) (Matrix.of I.ops.cov) (commonOffset (X := X) v)
      g (commonTest I v κ g k) w =
      cutoff k (w,parentProjection I v g w) * Real.exp (commonPhase I v κ g w) := by
  let T : X → Sph (d+1) := commonRef
  let C := Matrix.of I.ops.cov
  let A := Matrix.of I.full
  let F := commonOffset (X := X) v
  let q := graphAmbient T (g • w)
  have hA : Aᵀ*A = C⁻¹ := (full_gram I).trans D.precision
  have hr : radialError C T = 0 := common_ref_radial I
  have hdet : 0 < (1+C*radialError C T).det := by rw [hr,mul_zero,add_zero,Matrix.det_one]; norm_num
  have herror : ∀ x y, tangentError A C T x y = 0 := by
    intro x y
    unfold tangentError mixedError
    simp only [hA, sub_self, Matrix.zero_apply]
    have ht (x y : X) : tang (T x : Amb (d+1)) (T y) = 0 :=
      tang_self_zero (T x)
    simp [ht]
    exact zero_smul ℝ ((tangL (T x : Amb (d+1))).comp (tangL (T y : Amb (d+1))))
  have hform (w : X → Amb (d+1)) : fieldForm (tangentError A C T) w = 0 := by
    simp [fieldForm,herror]
  have hqread : (fun x => g⁻¹ • readTail (q x)) = fun x => readTail (w x) := by
    funext x
    rw [show q x = _ from common_graph_base g w htan hread x,tail_shift,
      show readTail (outBase (readTail (w x)) g) = readTail (w x) by
        ext i
        simp [outBase,pole,liftTail,readTail],smul_smul,inv_mul_cancel₀ hg.ne',one_smul]
  rw [graph_weight_read I v κ g k T A C F w q rfl hcap hw hdet]
  dsimp only [q,T]
  rw [common_ambient_read I v g hg hv w htan hread, hqread, hform, hform, hr,
    mul_zero,add_zero,Matrix.det_one,Real.log_one]
  unfold commonPhase commonMean
  congr 2
  ring

end

end SigmaModel.DriftFoldedJets
