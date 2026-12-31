module

public import SigmaModel.Proofs.Tools.AngleGrowth.Iteration
public import SigmaModel.Defs.Lift.Gaussian

/-! PinPatchTensor, L4411 and L4526: joint smoothness of the finite vector inverse
from polynomially bounded parameter jets. -/

public section

namespace SigmaModel.PinPatch

open Bg LiftFlatScore Tools MeasureTheory ProbabilityTheory

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem coordDeriv_joint_jet {r : ℕ} (i : I) (f : E × (I → ℝ) → ℝ)
    (p : E × (I → ℝ)) {B : ℝ} (hf : LiftFlatScore.JetAt (r+1) f p B) :
    LiftFlatScore.JetAt r (fun u => coordDeriv i (fun z => f (u.1,z)) u.2) p B := by
  let v : E × (I → ℝ) := (0, Pi.single i 1)
  let I' := ContinuousLinearMap.inr ℝ E (I → ℝ)
  have hv : ‖v‖ ≤ 1 := by
    change max ‖(0 : E)‖ ‖(Pi.single i 1 : I → ℝ)‖ ≤ 1
    simp [Pi.norm_single]
  have hd : LiftFlatScore.JetAt r (fderiv ℝ f) p B :=
    ⟨ContDiffAt.fderiv_right_succ (by exact_mod_cast hf.smooth), fun j hj => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hf.norm_le (j+1) (by omega)⟩
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    exact (L.le_opNorm v).trans (by
      simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_left hv (norm_nonneg L))
  refine ((hd.map A).mono (mul_le_of_le_one_left hf.nonneg hA)).congr ?_
  filter_upwards [hf.smooth.eventually (by simp)]
    with u hu
  have hI : HasFDerivAt (fun z : I → ℝ => (u.1,z)) I' u.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h := (hu.differentiableAt (by simp)).hasFDerivAt.comp u.2 hI
  have h' : HasFDerivAt (fun z => f (u.1,z)) (fderiv ℝ f u ∘SL I') u.2 := h
  rw [coordDeriv, h'.fderiv]
  rfl

theorem inverseVector_contDiffAt (P : E → Matrix I I ℝ) (m : E → I → ℝ)
    (W : E × (I → ℝ) → ℝ) (f : E × (I → ℝ) → I → ℝ)
    (J : ℕ) (p : E × (I → ℝ))
    (h : ∀ r : ℕ, ∃ (S : Set E) (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
      (B : ℝ) (d : ℕ), IsOpen S ∧ p.1 ∈ S ∧ 1 ≤ B ∧
      (Fintype.card I : ℝ) ≤ B ∧
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) ∧
      (∀ w ∈ S, JetAt r m w B) ∧ (∀ w ∈ S, JetAt r R w B) ∧
      (∀ i w, w ∈ S → ∀ z, JetAt r
        (fun y => coordDeriv i (fun u => W (y.1,u)) y.2) (w,z) (B * (1 + ‖z‖) ^ d)) ∧
      (∀ j w, w ∈ S → ∀ z, JetAt r (fun y => f y j) (w,z) (B * (1 + ‖z‖) ^ d)))
    (i j : I) :
    ContDiffAt ℝ (⊤ : ENat)
      (fun y => liftInverseVector (P y.1) (m y.1)
        (fun z => W (y.1,z)) (fun z => f (y.1,z)) J y.2 i j) p := by
  classical
  apply contDiffAt_infty.mpr
  intro r
  obtain ⟨S,R,B,d,hS,hp,hB,hcard,hLaw,hm,hR,hW,hf⟩ := h r
  let T := fun (g : E × (I → ℝ) → I → ℝ) (y : E × (I → ℝ)) j =>
    -(∑ i, coordDeriv i (fun z => W (y.1,z)) y.2 *
      gaussianG1 (P y.1) (m y.1) (fun z => g (y.1,z)) y.2 i j)
  have hslice (k : ℕ) (w : E) :
      (fun z => (T^[k] f) (w,z)) =
        (liftInverseVectorStep (P w) (m w) (fun z => W (w,z)))^[k]
          (fun z => f (w,z)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext z j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change -(∑ i, coordDeriv i (fun z => W (w,z)) z *
        gaussianG1 (P w) (m w) (fun z => (T^[k] f) (w,z)) z i j) = _
      rw [ih]
      rfl
  have hterm (k : ℕ) :
      ContDiffAt ℝ r (fun y => gaussianG1 (P y.1) (m y.1)
        (fun z => (T^[k] f) (y.1,z)) y.2 i j) p := by
    obtain ⟨K,e,hK,hiter⟩ := gaussianG1_param_contract_iterate_growth B 0 0 r d 0 d k hB
    have hiter' := hiter 1 B B S P m R
      (fun y i => coordDeriv i (fun z => W (y.1,z)) y.2) f
      le_rfl (zero_le_one.trans hB) (zero_le_one.trans hB) hS
      (by simpa using hcard) hLaw (by simpa using hm) (by simpa using hR)
      (by simpa using hW) hf
    obtain ⟨G,hG,hangle⟩ := gaussianG1_param_growth B 0 0 r (d+k*d) hB
    have hh := hangle 1 (K * B * B^k * 1^e) S P m R (T^[k] f)
      le_rfl (by positivity [hK]) hS (by simpa using hcard) hLaw
      (by simpa using hm) (by simpa using hR)
      (fun j w hw z => by simpa using hiter' j (w,z) hw) i j p hp
    exact hh.smooth
  unfold liftInverseVector
  simp_rw [← hslice]
  exact ContDiffAt.sum fun k _ => hterm k

end

end SigmaModel.PinPatch
