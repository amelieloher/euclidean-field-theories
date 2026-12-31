module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ScoreAlgebra
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame

/-! Joint score identities from common rotations, L4005–L4006 and L4014. -/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftUncut

open Bg Matrix Classical

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

/-- The partial rotation derivative is the ambient differential applied to a
single-site velocity. -/
theorem basis_deriv {G : Type} [Fintype G] (a : LiftLabel G n)
    (F : Config G n → ℝ) (f : (G → Amb n) → ℝ) (q : Config G n)
    (hf : DifferentiableAt ℝ f (ambientConfig q))
    (htrace : ∀ p, f (ambientConfig p) = F p) :
    liftBasisDeriv a F q = fderiv ℝ f (ambientConfig q)
      (fun x => if x = a.1 then planeGenerator a.2 (q x) else 0) := by
  classical
  let γ := LocScore.siteCurve a.1 (planeGenerator a.2) q
  have hγ : HasDerivAt (fun t => ambientConfig (γ t))
      (fun x => if x = a.1 then planeGenerator a.2 (q x) else 0) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    have hh := LocScore.hasDerivAt_siteCurve a.1 (Bg.Harmonics.plane_skew a.2) q x
    by_cases hx : x = a.1 <;> simpa [γ, ambientConfig, hx] using hh
  have hγ₀ : γ 0 = q := LocScore.siteCurve_zero a.1 (Bg.Harmonics.plane_skew a.2) q
  have hd := hf.hasFDerivAt
  rw [← hγ₀] at hd
  have hh := hd.comp_hasDerivAt 0 hγ
  apply LocScore.wordDeriv_singleton
  simpa only [Function.comp_def, htrace, hγ₀] using hh

private theorem sum_single_vel {G : Type} [Fintype G] (B : LiftLabel G n → ℝ)
    (q : Config G n) :
    (∑ a : LiftLabel G n, B a • (fun x => if x = a.1 then planeGenerator a.2 (q x) else 0)) =
      fun x => liftGenerator B x (q x) := by
  classical
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, liftGenerator,
    _root_.sum_apply, _root_.smul_apply, smul_ite, smul_zero]
  simp

theorem jointDiv_derivative (S : Config X n → Config Y n → ℝ)
    (f : (X → Amb n) × (Y → Amb n) → ℝ) (P : X → Y → ℝ)
    (B : LiftLabel Y n → ℝ) (q : Config X n) (V : Config Y n)
    (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = S q V) :
    liftJointDiv S (fun _ _ => liftPlaneKernel P) B q V =
      fderiv ℝ f (ambientConfig q, ambientConfig V)
        (liftVelocity (fun _ _ => liftPlaneKernel P) B q V) := by
  classical
  let p := (ambientConfig q, ambientConfig V)
  let df := fderiv ℝ f p
  let I := ContinuousLinearMap.inl ℝ (X → Amb n) (Y → Amb n)
  let O := ContinuousLinearMap.inr ℝ (X → Amb n) (Y → Amb n)
  have hx (a : LiftLabel X n) : liftBasisDeriv a (fun v => S v V) q =
      df (I (fun x => if x = a.1 then planeGenerator a.2 (q x) else 0)) := by
    let g := fun v : X → Amb n => f (v, ambientConfig V)
    have hcg : ContDiff ℝ (⊤ : ENat) g := hf.comp (contDiff_id.prodMk contDiff_const)
    have hg : DifferentiableAt ℝ g (ambientConfig q) :=
      (hcg.differentiable (by simp)).differentiableAt
    rw [basis_deriv a _ g q hg (fun v => htrace v V)]
    have hd : HasFDerivAt f df p := (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    have ha : HasFDerivAt (fun v : X → Amb n => (v, ambientConfig V)) I
        (ambientConfig q) := by exact hasFDerivAt_id _ |>.prodMk (hasFDerivAt_const _ _)
    exact congrArg (fun L : (X → Amb n) →L[ℝ] ℝ => L _) (hd.comp (ambientConfig q) ha).fderiv
  have hy (a : LiftLabel Y n) : liftBasisDeriv a (S q) V =
      df (O (fun y => if y = a.1 then planeGenerator a.2 (V y) else 0)) := by
    let g := fun v : Y → Amb n => f (ambientConfig q, v)
    have hcg : ContDiff ℝ (⊤ : ENat) g := hf.comp (contDiff_const.prodMk contDiff_id)
    have hg : DifferentiableAt ℝ g (ambientConfig V) :=
      (hcg.differentiable (by simp)).differentiableAt
    rw [basis_deriv a _ g V hg (fun v => htrace q v)]
    have hd : HasFDerivAt f df p := (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    have ha : HasFDerivAt (fun v : Y → Amb n => (ambientConfig q, v)) O
        (ambientConfig V) := by exact (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact congrArg (fun L : (Y → Amb n) →L[ℝ] ℝ => L _) (hd.comp (ambientConfig V) ha).fderiv
  rw [jointDiv_const]
  simp_rw [hx, hy, ← smul_eq_mul, ← map_smul, ← map_sum, sum_single_vel, ← map_add]
  congr 1
  simp [I, O, liftVelocity]

end SigmaModel.LiftUncut
