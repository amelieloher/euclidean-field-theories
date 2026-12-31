module

public import SigmaModel.Proofs.Cost.ExteriorTwo.RotationFields
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
public import SigmaModel.Proofs.Cost.LiftTwo.Action
public import SigmaModel.Defs.Pin.History
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Tangency and averaging of rotation forms in the primitive, L4694 and L4710. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace SigmaModel.PinIdentity

open FormCalc

variable {G : Type} [Fintype G] {n p : ℕ}

/-- Finite sums of component arrays agree with sums of their normalized arrays. -/
theorem arr_sum {I : Type*} (s : Finset I) (W : I → Idx G n p → ℝ) :
    arr (∑ i ∈ s, W i) = ∑ i ∈ s, arr (W i) := by
  apply PiLp.ext
  intro j
  simp [arr, Finset.mul_sum, Finset.sum_apply]

theorem arr_smul (c : ℝ) (W : Idx G n p → ℝ) : arr (c • W) = c • arr W := by
  apply PiLp.ext
  intro j
  simp [arr, mul_left_comm]

theorem arr_zero : arr (0 : Idx G n p → ℝ) = 0 := by
  apply PiLp.ext
  intro j
  simp [arr]

omit [Fintype G] in
private theorem rotation_radial (A : LiftLabel G n → ℝ) (q : Config G n) (x : G) :
    ∑ i, (q x : Amb n) i * liftGenerator A x (q x) i = 0 := by
  suffices he : ⟪(q x : Amb n), liftGenerator A x (q x)⟫_ℝ = 0 by
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using he
  simp only [liftGenerator, sum_apply, smul_apply,
    inner_sum, real_inner_smul_right]
  apply Finset.sum_eq_zero
  intro a _
  have h := Bg.Harmonics.plane_skew a (q x) (q x)
  have he : ⟪(q x : Amb n), Bg.planeGenerator a (q x)⟫_ℝ = 0 := by
    linarith [real_inner_comm (q x : Amb n) (Bg.planeGenerator a (q x))]
  rw [he, mul_zero]

/-- A rotation one-form is tangential. -/
theorem pinOne_fibre (A : LiftLabel G n → ℝ) (q : Config G n) :
    arr (pinOne A q) ∈ fibre ℝ q 1 := by
  constructor
  · intro I k l h
    exact (h (Subsingleton.elim _ _)).elim
  · intro I k x
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simpa [arr, pinOne, oneArr] using rotation_radial A q x

/-- Any rotation wedge is tangential and alternating. -/
theorem pinTwo_fibre (C : Matrix (LiftLabel G n) (LiftLabel G n) ℝ) (q : Config G n) :
    arr (pinTwo C q) ∈ fibre ℝ q 2 := by
  classical
  let Y (a : LiftLabel G n) (x : G × Fin n) :=
    liftGenerator (pinBasis a) x.1 (q x.1) x.2
  have he : pinTwo C q = (1 / 2 : ℝ) •
      ∑ a, ∑ b, C a b • wedgeArr (Y a) (Y b) := by
    funext I
    simp [pinTwo, rotWedge, Y, div_eq_mul_inv, mul_comm]
  rw [he, arr_smul, arr_sum]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro a _
  rw [arr_sum]
  apply Submodule.sum_mem
  intro b _
  rw [arr_smul]
  apply Submodule.smul_mem
  exact CostExteriorTwo.wedge_fibre q (Y a) (Y b)
    (rotation_radial (pinBasis a) q) (rotation_radial (pinBasis b) q)

/-- A coefficient array supported in both rotation labels has its wedge supported
in both physical site labels. -/
theorem pinTwo_support (S : Set G) (C : Matrix (LiftLabel G n) (LiftLabel G n) ℝ)
    (hC : ∀ a b, a.1 ∉ S ∨ b.1 ∉ S → C a b = 0) (q : Config G n)
    (I : Idx G n 2) (hI : ∃ j, (I j).1 ∉ S) :
    pinTwo C q I = 0 := by
  classical
  obtain ⟨j, hj⟩ := hI
  simp only [pinTwo, rotWedge]
  suffices h : (∑ a, ∑ b, C a b * wedgeArr
      (fun x => liftGenerator (pinBasis a) x.1 (q x.1) x.2)
      (fun x => liftGenerator (pinBasis b) x.1 (q x.1) x.2) I) = 0 by rw [h, zero_div]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases ha : a.1 ∈ S
  · by_cases hb : b.1 ∈ S
    · have hna : (I j).1 ≠ a.1 := fun h => hj (h ▸ ha)
      have hnb : (I j).1 ≠ b.1 := fun h => hj (h ▸ hb)
      have h₁ := CostLiftTwo.basis_eval q (I j) a
      have h₂ := CostLiftTwo.basis_eval q (I j) b
      simp only [hna, hnb, ite_false, CostLiftTwo.rotEval, Matrix.of_apply] at h₁ h₂
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> simp [wedgeArr, Bg.wedgeCoeffs, h₁, h₂]
    · rw [hC a b (Or.inr hb), zero_mul]
  · rw [hC a b (Or.inl ha), zero_mul]

/-- Integrating fibre-valued arrays with the spins fixed preserves the fibre. -/
theorem integral_fibre {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Config G n) (W : Ω → Idx G n p → ℝ)
    (hW : ∀ I, Integrable (fun r => W r I) μ)
    (hf : ∀ᵐ r ∂μ, arr (W r) ∈ fibre ℝ q p) :
    arr (fun I => ∫ r, W r I ∂μ) ∈ fibre ℝ q p := by
  have hi : Integrable (fun r => arr (W r)) μ := by
    apply Integrable.of_eval_piLp
    intro I
    unfold arr
    exact (hW I).const_mul _
  have h := (fibre ℝ q p).convex.integral_mem (isClosed_fibre ℝ q p) hf hi
  have he : arr (fun I => ∫ r, W r I ∂μ) = ∫ r, arr (W r) ∂μ := by
    apply PiLp.ext
    intro I
    change _ = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Idx G n p => ℝ) I)
      (∫ r, arr (W r) ∂μ)
    rw [← (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Idx G n p => ℝ) I).integral_comp_comm hi]
    exact (integral_const_mul _ _).symm
  rwa [he]

end SigmaModel.PinIdentity
