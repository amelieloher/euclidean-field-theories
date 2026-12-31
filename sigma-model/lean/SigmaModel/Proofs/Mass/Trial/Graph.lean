module

public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
public import SigmaModel.Proofs.Mass.Trial.Weights

/-! Embedding of smooth scalar tests into the closed graph and contraction with
a rotation field, for MassAngleTrial (L6349–L6351, L6366–L6373). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MassTrial

open FormCalc Bg Bg.Codifferential

variable {ι : Type} [Fintype ι] {n : ℕ} {μ : Measure (Config ι n)}
  [IsFiniteMeasure μ]

/-- Smooth scalar tests and their tangential derivatives lie in the closed graph. -/
@[expose] noncomputable def scalarGraph (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    extGraph ℝ μ (fun _ => 1) 0 := by
  let a := FiniteGap.scalarTest F hF
  obtain ⟨_, _, hg⟩ := (SmoothFormClass.proof ℝ ι n 0 a (fun _ => 1)).2.2 μ
  rw [FiniteGap.scalarTest_val] at hg
  have hd : a.ext (fun _ => 1) = massDifferential F := by
    funext q I
    exact FiniteGap.scalarTest_ext F hF q I
  rw [hd] at hg
  exact ⟨WithLp.toLp 2 (funCls μ (F ∘ ambient), cls μ (massDifferential F)), hg⟩

theorem scalarGraph_fst (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    (scalarGraph (μ := μ) F hF).val.fst = funCls μ (F ∘ ambient) := rfl

theorem scalarGraph_snd (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    (scalarGraph (μ := μ) F hF).val.snd = cls μ (massDifferential F) := rfl

theorem scalarGraph_deriv (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    IsClass (scalarGraph (μ := μ) F hF).val.snd (massDifferential F) := by
  have he := ((SmoothFormClass.proof ℝ ι n 0 (FiniteGap.scalarTest F hF)
    (fun _ => 1)).2.2 μ).2.1
  have hd : (FiniteGap.scalarTest F hF).ext (fun _ => 1) = massDifferential F := by
    funext q I
    exact FiniteGap.scalarTest_ext F hF q I
  rw [hd] at he
  exact he

variable {R : ℕ} [NeZero R]

/-- The tangent velocity of the logarithmic rotation about a given box. -/
@[expose] noncomputable def profileVelocity (o : Site R R) (ℓ M : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (q : Config (Site R R) n) :
    Site R R → Amb n :=
  fun x => massRotationProfile o ℓ M x • rotField A q x

omit [NeZero R] in
theorem profile_outside (o : Site R R) (ℓ M : ℕ) (x : Site R R)
    (hx : x ∉ massRotationBox o ℓ M) : massRotationProfile o ℓ M x = 0 := by
  unfold massRotationProfile
  exact ite_eq_right hx

omit [NeZero R] in
private theorem frame_velocity (o : Site R R) (ℓ M : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : SpinSkew (rotation A))
    (q : Config (Site R R) n) :
    (∑ x ∈ massRotationBox o ℓ M, massRotationProfile o ℓ M x •
      ∑ i : Fin n, (rotField A q x) i • frame q (x,i)) =
      profileVelocity o ℓ M A q := by
  classical
  have ht (x : Site R R) : tang (q x : Amb n) (rotField A q x) = rotField A q x := by
    unfold tang
    have h : ⟪(q x : Amb n), rotField A q x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact skew_self hA _
    rw [h, zero_smul, sub_zero]
  have hframe (x : Site R R) : ∑ i : Fin n, (rotField A q x) i • frame q (x,i) =
      Pi.single (M := fun _ : Site R R => Amb n) x (rotField A q x) := by
    let P := ContinuousLinearMap.id ℝ (Amb n) -
      (innerSL ℝ (q x : Amb n)).smulRight (q x : Amb n)
    let S := ContinuousLinearMap.single ℝ (fun _ : Site R R => Amb n) x
    have he (i : Fin n) : frame q (x,i) = S (P (basisVec i)) := by
      classical
      simp [frame, ambFrame, ambient, tang, P, S, ContinuousLinearMap.single_apply]
      funext z
      by_cases hz : z = x <;> simp [hz]
    simp_rw [he, ← map_smul, ← map_sum, FormClasses.sum_smul_basisVec]
    change S (tang (q x : Amb n) (rotField A q x)) = _
    rw [ht]
    rfl
  simp_rw [hframe]
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, profileVelocity]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y hy hyx
    simp [Pi.single_eq_of_ne (Ne.symm hyx)]
  · intro hx
    simp [profile_outside o ℓ M x hx]

theorem action_scalar (o : Site R R) (ℓ M : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : SpinSkew (rotation A))
    {ν : Measure (Config (Site R R) n)} [IsFiniteMeasure ν]
    (F : (Site R R → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    (fun q => massRotationAction o ℓ M A (scalarGraph (μ := ν) F hF).val.snd q) =ᵐ[ν]
      fun q => fderiv ℝ F (ambient q) (profileVelocity o ℓ M A q) := by
  filter_upwards [scalarGraph_deriv (μ := ν) F hF] with q hq
  unfold massRotationAction
  have he : ∀ I, ((scalarGraph (μ := ν) F hF).val.snd.val q) I =
      massDifferential F q I := by
    intro I
    change (scalarGraph (μ := ν) F hF).val.snd.val q = _ at hq
    rw [hq]
    simp [arr]
  simp_rw [he, massDifferential, ← smul_eq_mul, ← map_smul, ← map_sum]
  rw [← frame_velocity o ℓ M A hA q]
  simp [map_sum, map_smul]

end SigmaModel.MassTrial

