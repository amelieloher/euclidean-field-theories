module

public import SigmaModel.Defs.Point.Range
public import SigmaModel.Proofs.Loc.Score.Chart
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-! One-site rotation pullbacks and the angle parameter of L7429–L7435. -/

public section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace SigmaModel.WaveMoved

open Bg

open Classical in
/-- Turn exactly one spin by a linear isometry. -/
@[expose] noncomputable def turn {ι : Type*} {n : ℕ} (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) : Config ι n := fun x =>
  if x = y then rotSpin g (q x) else q x

theorem turn_at {ι : Type*} {n : ℕ} (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) : turn y g q y = rotSpin g (q y) := by
  simp [turn]

theorem turn_off {ι : Type*} {n : ℕ} {y x : ι} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) (h : x ≠ y) : turn y g q x = q x := by
  simp [turn, h]

theorem turn_inverse {ι : Type*} {n : ℕ} (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Config ι n) : turn y g.symm (turn y g q) = q := by
  funext x
  by_cases hx : x = y
  · subst x
    simp [turn, rotSpin]
  · simp [turn, hx]

theorem measurable_turn {ι : Type*} {n : ℕ} (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Measurable (turn y g : Config ι n → Config ι n) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x = y
  · subst x
    simp only [turn_at]
    exact (SphereUniform.proof n g).measurable.comp (measurable_pi_apply y)
  · simpa only [turn_off g _ hx] using (measurable_pi_apply (X := fun _ : ι => Sph n) x)

/-- A one-site turn is a measurable equivalence. -/
@[expose] noncomputable def turnEquiv {ι : Type*} {n : ℕ} (y : ι) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Config ι n ≃ᵐ Config ι n where
  toFun := turn y g
  invFun := turn y g.symm
  left_inv := turn_inverse y g
  right_inv := turn_inverse y g.symm
  measurable_toFun := measurable_turn y g
  measurable_invFun := measurable_turn y g.symm

/-- Directional plane motion as an orthogonal action. -/
noncomputable abbrev planeIso {n : ℕ} (τ : RotPlane n) (θ : ℝ) :=
  rotationExpIso (planeGenerator τ) (Harmonics.plane_skew τ) θ

theorem rangeMove_eq_turn {t w n : ℕ} (y : Site t w) (τ : RotPlane n) (θ : ℝ)
    (q : Config (Site t w) n) : rangeMove y τ θ q = turn y (planeIso τ θ) q := by
  funext x
  apply Subtype.ext
  change (LocScore.siteCurve y (planeGenerator τ) q θ x : Amb n) = _
  rw [LocScore.siteCurve_apply y (Harmonics.plane_skew τ)]
  by_cases hx : x = y
  · subst x
    simp [turn, rotSpin, rotationExpIso_apply]
  · simp [turn, hx]

theorem productUnif_turn {ι : Type*} [Fintype ι] {n : ℕ} (y : ι)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (turn y g) (productUnif ι n) (productUnif ι n) := by
  classical
  let h (x : ι) := if x = y then g else LinearIsometryEquiv.refl ℝ (Amb n)
  have he : siteRot h = turn y g := by
    funext q x
    by_cases hx : x = y <;> simp [siteRot, h, turn, hx, rotSpin]
  rw [← he]
  exact ProductRotation.proof n h

end SigmaModel.WaveMoved
