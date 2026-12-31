module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ScoreDerivative
public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow

/-! Joint score identities from common rotations, L4005–L4006 and L4014. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftUncut

open Bg Matrix Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

theorem joint_path_derivative (S : Config X n → Config Y n → ℝ)
    (f : (X → Amb n) × (Y → Amb n) → ℝ) (P : X → Y → ℝ)
    (B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n)
    (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = S q V)
    (γ : ℝ → Config X n) (δ : ℝ → Config Y n)
    (hγ₀ : γ 0 = q) (hδ₀ : δ 0 = V)
    (hγ : ∀ x, HasDerivAt (fun t => (γ t x : Amb n))
      (liftGenerator (liftPlaneKernel P *ᵥ B) x (q x)) 0)
    (hδ : ∀ y, HasDerivAt (fun t => (δ t y : Amb n))
      (liftGenerator B y (V y)) 0) :
    HasDerivAt (fun t => S (γ t) (δ t))
      (liftJointDiv S (fun _ _ => liftPlaneKernel P) B q V) 0 := by
  have hp : HasDerivAt (fun t => (ambientConfig (γ t), ambientConfig (δ t)))
      (liftVelocity (fun _ _ => liftPlaneKernel P) B q V) 0 :=
    (hasDerivAt_pi.mpr hγ).prodMk (hasDerivAt_pi.mpr hδ)
  have hdf : DifferentiableAt ℝ f (ambientConfig (γ 0), ambientConfig (δ 0)) :=
    (hf.differentiable (by simp)).differentiableAt
  have hd := hdf.hasFDerivAt.comp_hasDerivAt 0 hp
  rw [hγ₀, hδ₀, ← jointDiv_derivative S f P B q V hf htrace] at hd
  simpa only [Function.comp_def, htrace] using hd

theorem joint_constant_zero (S : Config X n → Config Y n → ℝ)
    (f : (X → Amb n) × (Y → Amb n) → ℝ) (P : X → Y → ℝ)
    (a : RotPlane n → ℝ) (q : Config X n) (V : Config Y n)
    (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = S q V)
    (hinv : ∀ r q V, S (rotConfig r q) (rotConfig r V) = S q V)
    (hP : liftPlaneKernel P *ᵥ (fun α => a α.2) = fun α => a α.2) :
    liftJointDiv S (fun _ _ => liftPlaneKernel P) (fun α => a α.2) q V = 0 := by
  let A := ∑ α, a α • planeGenerator α
  have hA : SpinSkew A := generator_skew (fun α : LiftLabel Unit n => a α.2) ()
  obtain ⟨r, _, hr₀, _, hder⟩ := RotationFlow.proof n A hA
  have h0 (G : Type) (p : Config G n) : rotConfig (r 0) p = p := by
    funext x
    exact Subtype.ext (hr₀ (p x))
  have hγ (x : X) : HasDerivAt (fun t => (rotConfig (r t) q x : Amb n))
      (liftGenerator (liftPlaneKernel P *ᵥ (fun α => a α.2)) x (q x)) 0 := by
    rw [hP]
    simpa [liftGenerator, A, hr₀, rotConfig, rotSpin] using hder 0 (q x : Amb n)
  have hδ (y : Y) : HasDerivAt (fun t => (rotConfig (r t) V y : Amb n))
      (liftGenerator (fun α : LiftLabel Y n => a α.2) y (V y)) 0 := by
    simpa [liftGenerator, A, hr₀, rotConfig, rotSpin] using hder 0 (V y : Amb n)
  have hh := joint_path_derivative S f P (fun α => a α.2) q V hf htrace
    (fun t => rotConfig (r t) q) (fun t => rotConfig (r t) V) (h0 _ q) (h0 _ V) hγ hδ
  simp_rw [hinv] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem joint_rotate (S : Config X n → Config Y n → ℝ)
    (f : (X → Amb n) × (Y → Amb n) → ℝ) (P : X → Y → ℝ)
    (B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = S q V)
    (hinv : ∀ r q V, S (rotConfig r q) (rotConfig r V) = S q V) :
    liftJointDiv S (fun _ _ => liftPlaneKernel P) (liftConj r B)
      (rotConfig r q) (rotConfig r V) =
      liftJointDiv S (fun _ _ => liftPlaneKernel P) B q V := by
  classical
  choose rx hxExp hx₀ hxAdd hx using fun x : X => RotationFlow.proof n
    (liftGenerator (liftPlaneKernel P *ᵥ B) x) (generator_skew _ x)
  choose ry hyExp hy₀ hyAdd hy using fun y : Y => RotationFlow.proof n
    (liftGenerator B y) (generator_skew _ y)
  let γ (t : ℝ) : Config X n := fun x => rotSpin (rx x t) (q x)
  let δ (t : ℝ) : Config Y n := fun y => rotSpin (ry y t) (V y)
  have hγ₀ : γ 0 = q := funext fun x => Subtype.ext (hx₀ x (q x))
  have hδ₀ : δ 0 = V := funext fun y => Subtype.ext (hy₀ y (V y))
  have hγ x : HasDerivAt (fun t => (γ t x : Amb n))
      (liftGenerator (liftPlaneKernel P *ᵥ B) x (q x)) 0 := by
    simpa only [γ, rotSpin, Subtype.coe_mk, hx₀] using hx x 0 (q x : Amb n)
  have hδ y : HasDerivAt (fun t => (δ t y : Amb n))
      (liftGenerator B y (V y)) 0 := by
    simpa only [δ, rotSpin, Subtype.coe_mk, hy₀] using hy y 0 (V y : Amb n)
  have hγ' x : HasDerivAt (fun t => (rotConfig r (γ t) x : Amb n))
      (liftGenerator (liftPlaneKernel P *ᵥ liftConj r B) x (rotConfig r q x)) 0 := by
    rw [prediction_conj, generator_liftConj]
    simpa [rotConfig, rotSpin, Function.comp_def] using
      r.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hγ x)
  have hδ' y : HasDerivAt (fun t => (rotConfig r (δ t) y : Amb n))
      (liftGenerator (liftConj r B) y (rotConfig r V y)) 0 := by
    rw [generator_liftConj]
    simpa [rotConfig, rotSpin, Function.comp_def] using
      r.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hδ y)
  have h1 := joint_path_derivative S f P B q V hf htrace γ δ hγ₀ hδ₀ hγ hδ
  have h2 := joint_path_derivative S f P (liftConj r B) (rotConfig r q) (rotConfig r V)
    hf htrace (fun t => rotConfig r (γ t)) (fun t => rotConfig r (δ t))
    (congrArg (rotConfig r) hγ₀) (congrArg (rotConfig r) hδ₀) hγ' hδ'
  simp_rw [hinv] at h2
  exact h2.unique h1

end SigmaModel.LiftUncut

