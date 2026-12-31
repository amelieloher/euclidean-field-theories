module

public import SigmaModel.Proofs.Drift.TorusMatch.RotatedJets
import all SigmaModel.Proofs.Drift.TorusMatch.RotatedJets
public import SigmaModel.Proofs.Drift.TorusMatch.TowerSpatial
public import SigmaModel.Proofs.Drift.TorusMatch.ExactFrame
import all SigmaModel.Proofs.Drift.TorusMatch.TowerSpatial
import all SigmaModel.Proofs.Drift.TorusMatch.SampleCongr
import all SigmaModel.Proofs.Drift.TorusMatch.RotatedTangent

/-!
# Outer cumulant jets in common tangent coordinates, L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter LowExpansionAux
open scoped Topology

variable {X Y : Type} {d k : ℕ}

noncomputable def pad (v : Amb d) : Amb (d+1) :=
  WithLp.toLp 2 (Fin.cons 0 (fun i => v i))

noncomputable def commonPole (d : ℕ) : Amb (d+1) := EuclideanSpace.single 0 1

theorem pad_inner (v w : Amb d) : inner ℝ (pad v) (pad w) = inner ℝ v w := by
  simp [pad,PiLp.inner_apply,Fin.sum_univ_succ]

theorem pad_norm_eq (v : Amb d) : ‖pad v‖ = ‖v‖ := pad_norm v

theorem pad_tangent_eq (v : Amb d) : inner ℝ (commonPole d) (pad v) = 0 := pad_tangent v

theorem commonPole_norm (d : ℕ) : ‖commonPole d‖ = 1 := by simp [commonPole]

private theorem pad_rotated (v w : Amb d) (g : ℝ) :
    rotatedTangent (pad v) (pad w) g = pad (rotatedTangent v w g) := by
  unfold rotatedTangent chartScalar
  rw [pad_norm_eq,pad_norm_eq,pad_inner]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [pad]
  · simp [pad]

/-- The moving-anchor evaluation agrees in a neighbourhood of zero with
the same outer polynomial in the rotated tangent coordinates. -/
theorem outer_frame_germ [Fintype Y] {F : Gram X Y} (hF : F.IsOuterLe k)
    (v : Y → Amb d) (o : Y) :
    (fun g => F.eval (movingLegs (commonPole d) (pad ∘ v) 0 o g)) =ᶠ[𝓝 0]
      fun g => driftEvalFormalOuter F (relativePath v o (g^2)) := by
  have he : inner ℝ (commonPole d) (commonPole d) = 1 := by
    rw [real_inner_self_eq_norm_sq,commonPole_norm]; norm_num
  have hsmall : ∀ᶠ g : ℝ in 𝓝 0, g^2*‖pad (v o)‖^2 ≤ 1 :=
    ((show ContinuousAt (fun g : ℝ => g^2*‖pad (v o)‖^2) 0 by fun_prop
      ).eventually_lt_const (by norm_num)).mono fun _ h => h.le
  filter_upwards [hsmall] with g hg
  unfold movingLegs driftEvalFormalOuter
  apply outer_eval_congr hF
  intro x y
  change inner ℝ (anchorField (commonPole d) (pad (v o)) (pad (v x)) g)
      (anchorField (commonPole d) (pad (v o)) (pad (v y)) g) =
    inner ℝ (pad (relativePath v o (g^2) x)) (pad (relativePath v o (g^2) y))
  rw [rotatedTangent_gram he (pad_tangent_eq _) (pad_tangent_eq _) (pad_tangent_eq _) hg,
    pad_rotated,pad_rotated,rotatedTangent_sq,rotatedTangent_sq]
  rfl

/-- Moving the origin at order four adds the derivative of the order-two
outer polynomial in the relative tangent velocity. -/
theorem exact_outer_frame [AddCommGroup X] [AddCommGroup Y] [Fintype Y]
    (I : FormalInput X Y) (y o : Y) (v : Y → Amb d)
    (h₂ : (I.second y).IsOuterLe 2) (h₄ : (I.fourth y).IsOuterLe 3)
    (hf : (I.second y).eval (legValue (commonPole d) (pad ∘ v) 0) =
        (I.second y).eval (movingLegs (commonPole d) (pad ∘ v) 0 o 0) ∧
      2*(I.fourth y).eval (legValue (commonPole d) (pad ∘ v) 0) =
        iteratedDeriv 2 (fun g => (I.second y).eval
          (movingLegs (commonPole d) (pad ∘ v) 0 o g)) 0 +
        2*(I.fourth y).eval (movingLegs (commonPole d) (pad ∘ v) 0 o 0)) :
    driftEvalFormalOuter (I.second y) v =
      driftEvalFormalOuter (I.second y) (relativeField v o) ∧
    driftEvalFormalOuter (I.fourth y) v =
      fderiv ℝ (driftEvalFormalOuter (I.second y)) (relativeField v o)
        (relativeVelocity v o) +
      driftEvalFormalOuter (I.fourth y) (relativeField v o) := by
  have h₁ := outer_frame_germ (X := X) h₂ v o
  have h₃ := outer_frame_germ (X := X) h₄ v o
  have hz₂ := h₁.eq_of_nhds
  have hz₄ := h₃.eq_of_nhds
  have hder := (h₁.iteratedDeriv 2).eq_of_nhds
  rw [relativePath_derivative _ v o
    ((outer_eval_smooth h₂).contDiffAt.of_le (by norm_num))] at hder
  change driftEvalFormalOuter (I.second y) v = _ ∧
    2*driftEvalFormalOuter (I.fourth y) v = _ at hf
  rw [hz₂] at hf
  rw [hder,hz₄] at hf
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),relativePath_zero] at hf
  exact ⟨hf.1,by linarith only [hf.2]⟩

end SigmaModel.DriftTorusMatch
