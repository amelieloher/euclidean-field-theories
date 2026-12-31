module

public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The rotations in the Hessian test for `DriftFiniteSide`

L2304 and L2664 use independent tilts of spins and invariance under a common rotation.
The angle parametrisation realizes both kinds of changes using one skew generator.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Bg NormedSpace ContinuousLinearMap

variable {n : ℕ} {e v : Amb n} (h : IsFrame e v)

theorem frame_generator (h : IsFrame e v) :
    SpinSkew (spinGenerator e v) ∧ spinGenerator e v e = v ∧
      spinGenerator e v v = -e ∧ ‖spinGenerator e v‖ = 1 := by
  have he : (tilt h 0 : Amb n) = e := by simp [tilt]
  have hv : inner ℝ (tilt h 0 : Amb n) v = 0 := by rw [he, h.orth]
  have hd := HorizontalGenerator.proof n (tilt h 0) v hv
  rw [he] at hd
  refine ⟨hd.1, hd.2.1, ?_, hd.2.2.1.trans h.norm_v⟩
  simp [spinGenerator, h.orth, h.norm_v]

theorem exp_frame (t : ℝ) :
    exp (t • spinGenerator e v) e = (tilt h t : Amb n) := by
  let A := spinGenerator e v
  let p (s : ℝ) : Amb n := Real.cos s • e + Real.sin s • v
  have hA : A e = v ∧ A v = -e := ⟨(frame_generator h).2.1, (frame_generator h).2.2.1⟩
  have hp (s : ℝ) : HasDerivAt p (A (p s)) s := by
    refine (((Real.hasDerivAt_cos s).smul_const e).add
      ((Real.hasDerivAt_sin s).smul_const v)).congr_deriv ?_
    simp only [p, map_add, map_smul, hA.1, hA.2, smul_neg, neg_smul]
    exact add_comm _ _
  let g (s : ℝ) := exp (s • (-A)) (p s)
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have he := (hasDerivAt_exp_smul_const (-A) s).clm_apply (hp s)
    refine he.congr_deriv ?_
    change exp (s • (-A)) (-(A (p s))) + exp (s • (-A)) (A (p s)) = 0
    rw [← map_add, neg_add_cancel, map_zero]
  have he := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  have ht : exp ((-t) • A) (p t) = e := by
    change exp (t • (-A)) (p t) = exp ((0 : ℝ) • (-A)) (p 0) at he
    rw [rotationExp_zero] at he
    have hneg : t • (-A) = (-t) • A := (smul_neg t A).trans (neg_smul t A).symm
    rw [hneg] at he
    simpa [p] using he
  change exp (t • A) e = p t
  rw [← ht]
  change (exp (t • A) * exp ((-t) • A)) (p t) = p t
  rw [← rotationExp_add, add_neg_cancel, rotationExp_zero]
  rfl

theorem tilt_add_rotate (s t : ℝ) :
    (Bg.rotationExpIso (spinGenerator e v) (frame_generator h).1 t) (tilt h s : Amb n) =
      (tilt h (s + t) : Amb n) := by
  rw [Bg.rotationExpIso_apply, ← exp_frame h s, ← exp_frame h (s + t),
    add_comm s t, Bg.rotationExp_add]
  rfl

/-- Simultaneous scalar angle directions are implemented by the rotation coordinates. -/
theorem rotateSpins_angles {ι : Type*} {m : ℕ} (a : Fin m → ι → ℝ) (z : Fin m → ℝ) :
    rotateSpins (fun i x => a i x • ObsJets.matrixOfSkew
      (spinGenerator e v) (frame_generator h).1) z (fun _ => tilt h 0) =
      fun x => tilt h (∑ i, z i * a i x) := by
  funext x
  apply Subtype.ext
  rw [ObsJets.rotateSpins_ambient]
  have he : (tilt h 0 : Amb n) = e := by simp [tilt]
  rw [he, ← exp_frame h (∑ i, z i * a i x)]
  congr 2
  simp only [Submodule.coe_smul_of_tower, map_smul, ObsJets.matrixEnd_matrixOfSkew,
    smul_smul]
  exact (Finset.sum_smul (s := Finset.univ) (f := fun i : Fin m => z i * a i x)
    (x := spinGenerator e v)).symm

end SigmaModel.DriftFiniteSide
