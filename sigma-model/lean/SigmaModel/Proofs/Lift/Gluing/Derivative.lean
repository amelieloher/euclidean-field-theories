module

public import SigmaModel.Defs.Lift.Rotations
public import SigmaModel.Proofs.Loc.Score.Chart
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame

/-! Comparing the site rotation derivatives in LiftGluing (L4018 and L4058). -/

public section

namespace SigmaModel.LiftGluingTools

open Filter
open scoped Topology

/-- Equality up to an additive constant on the two single-site curves suffices to identify
their basis derivatives. No differentiability assumption is needed for this congruence. -/
theorem basisDeriv_congr {G H : Type*} {n : ℕ} (a : LiftLabel G n) (b : LiftLabel H n)
    (q : Config G n) (v : Config H n) (F : Config G n → ℝ) (K : Config H n → ℝ)
    (c : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0,
      F (LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t) =
        K (LocScore.siteCurve b.1 (Bg.planeGenerator b.2) v t) + c) :
    liftBasisDeriv a F q = liftBasisDeriv b K v := by
  let P : (Fin 1 → ℝ) → ℝ := fun t => t 0
  have hp : ContinuousAt P (0 : Fin 1 → ℝ) := (continuous_apply 0).continuousAt
  have ht : ∀ᶠ t : Fin 1 → ℝ in 𝓝 0,
      F (locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q) =
        K (locSpinFlow [(b.1, Bg.planeGenerator b.2)] t v) + c := by
    filter_upwards [hp.tendsto.eventually h] with t ht
    have he : t = fun _ => t 0 := funext fun i => congrArg t (Fin.eq_zero i)
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    exact ht
  unfold liftBasisDeriv locWordDeriv
  change iteratedFDeriv ℝ 1 (fun t : Fin 1 → ℝ =>
    F (locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q)) 0 (fun j => Pi.single j 1) =
    iteratedFDeriv ℝ 1 (fun t : Fin 1 → ℝ =>
    K (locSpinFlow [(b.1, Bg.planeGenerator b.2)] t v)) 0 (fun j => Pi.single j 1)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
  have he : (fun t : Fin 1 → ℝ => F (locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q))
      =ᶠ[𝓝 0] (fun t => K (locSpinFlow [(b.1, Bg.planeGenerator b.2)] t v) + c) := ht
  rw [he.fderiv_eq (𝕜 := ℝ), fderiv_add_const]

/-- The rotation curve changes only its indicated site, even when the configuration is
specified only on the spheres. -/
theorem siteCurve_update {G : Type*} [DecidableEq G] {n : ℕ}
    (a : LiftLabel G n) (q : Config G n) (t : ℝ) :
    LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t =
      Function.update q a.1 (LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t a.1) := by
  funext x
  by_cases hx : x = a.1
  · subst x
    simp
  · rw [Function.update_of_ne hx]
    apply Subtype.ext
    rw [LocScore.siteCurve_apply a.1 (Bg.Harmonics.plane_skew a.2), ite_eq_right hx]

/-- The singleton rotation curve commutes with relabelling the sites. -/
theorem siteCurve_reindex {G H : Type*} {n : ℕ} (e : G ≃ H)
    (x : G) (τ : Bg.RotPlane n) (q : Config H n) (t : ℝ) :
    LocScore.siteCurve x (Bg.planeGenerator τ) (q ∘ e) t =
      LocScore.siteCurve (e x) (Bg.planeGenerator τ) q t ∘ e := by
  classical
  funext y
  apply Subtype.ext
  rw [LocScore.siteCurve_apply x (Bg.Harmonics.plane_skew τ)]
  change _ = (LocScore.siteCurve (e x) (Bg.planeGenerator τ) q t (e y) : Amb n)
  rw [LocScore.siteCurve_apply (e x) (Bg.Harmonics.plane_skew τ)]
  simp [e.injective.eq_iff]

end SigmaModel.LiftGluingTools
