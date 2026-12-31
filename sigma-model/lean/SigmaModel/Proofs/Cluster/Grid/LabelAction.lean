module

public import SigmaModel.Statements.Cluster.Grid
public import SigmaModel.Proofs.Bg.Sphere.Quaternion.Action
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# ScreenLabelAction
The endpoints and unit norm of the quaternion arcs in L6147–L6151,
and the inverse and area-preserving properties used in L6151.
-/

public section

open MeasureTheory

namespace SigmaModel

private theorem axisArc_norm (θ : ℝ) : ‖screenAxisArc θ‖ = 1 := by
  have h : Quaternion.normSq (screenAxisArc θ) = 1 := by
    rw [Quaternion.normSq_def']
    simp [screenAxisArc, add_comm]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (screenAxisArc θ)]

private theorem edgeArc_one (g h : ZMod 4) :
    screenEdgeArc g h 1 = screenAxisArc (screenLabelAngle h) := by
  have hv : h.val = (g.val + (h - g).val) % 4 := by
    simpa only [add_sub_cancel] using ZMod.val_add g (h - g)
  let k : ℕ := (g.val + (h - g).val) / 4
  have hs : g.val + (h - g).val = h.val + 4 * k := by omega
  have hr : (g.val : ℝ) + ((h - g).val : ℝ) = (h.val : ℝ) + 4 * (k : ℝ) := by
    exact_mod_cast hs
  have ha : screenLabelAngle g + screenLabelAngle (h - g) =
      screenLabelAngle h + (k : ℤ) * (2 * Real.pi) := by
    unfold screenLabelAngle
    push_cast
    linear_combination (Real.pi / 2) * hr
  simp only [screenEdgeArc, one_mul, ha, screenAxisArc,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem arcAt_norm {a b t w : ℕ} (o : Site t w) (S : ℕ)
    (g : ScreenLabels (Site a b)) (x : Site t w) : ‖screenArcAt o S g x‖ = 1 := by
  dsimp only [screenArcAt]
  split <;> exact axisArc_norm _

private theorem spinAction_eq_rotSpin {n : ℕ} (hn : 3 ≤ n)
    (a : Quaternion ℝ) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : ∀ v, g v = Bg.quaternionSpin hn a v) : screenSpinAction hn a = rotSpin g := by
  funext q
  have hq : ‖g (q : Amb n)‖ = 1 := by simp
  rw [hg] at hq
  apply Subtype.ext
  simp [screenSpinAction, hq, rotSpin, hg]

private theorem screenRotate_preserving {n a b t w S : ℕ} (hn : 3 ≤ n)
    (o : Site t w) (G : Finset (Site t w)) (g : ScreenLabels (Site a b)) (inverse : Bool) :
    MeasurePreserving (screenRotate hn o S G g inverse) (productUnif G n) (productUnif G n) := by
  let u (x : G) := if inverse then star (screenArcAt o S g x) else screenArcAt o S g x
  have hu (x : G) : ‖u x‖ = 1 := by
    cases inverse <;> simp [u, arcAt_norm]
  choose R hR _ using fun x => (Bg.Quaternion.proof.2.2 n hn).1 (u x) (hu x)
  have he : screenRotate hn o S G g inverse = Bg.siteRot R := by
    funext σ x
    exact congrFun (spinAction_eq_rotSpin hn (u x) (R x) (hR x)) (σ x)
  rw [he]
  exact Bg.ProductRotation.proof n R

private theorem spinAction_val {n : ℕ} (hn : 3 ≤ n) (a : Quaternion ℝ)
    (ha : ‖a‖ = 1) (q : Sph n) :
    (screenSpinAction hn a q : Amb n) = Bg.quaternionSpin hn a q := by
  obtain ⟨R, hR, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1 a ha
  rw [spinAction_eq_rotSpin hn a R hR]
  exact hR q

private theorem quaternionSpin_one {n : ℕ} (hn : 3 ≤ n) (v : Amb n) :
    Bg.quaternionSpin hn 1 v = v := by
  ext i
  change (if i.val = 0 then _ else if i.val = 1 then _ else
    if i.val = 2 then _ else v i) = v i
  simp only [star_one, one_mul, mul_one, Bg.spinImaginary]
  split_ifs with h₀ h₁ h₂
  · exact congrArg v (Fin.ext h₀.symm)
  · exact congrArg v (Fin.ext h₁.symm)
  · exact congrArg v (Fin.ext h₂.symm)
  · rfl

private theorem spinAction_cancel {n : ℕ} (hn : 3 ≤ n) (a b : Quaternion ℝ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a * b = 1) (q : Sph n) :
    screenSpinAction hn a (screenSpinAction hn b q) = q := by
  apply Subtype.ext
  rw [spinAction_val hn a ha, spinAction_val hn b hb,
    ← (Bg.Quaternion.proof.2.2 n hn).2.1 a b ha hb, hab, quaternionSpin_one]

theorem ScreenLabelAction.proof : ScreenLabelAction.Stmt := by
  refine ⟨fun g h => ⟨by simp [screenEdgeArc], edgeArc_one g h, fun _ => axisArc_norm _⟩, ?_⟩
  intro n a b t w S hn o G g
  have hu (x : G) : ‖screenArcAt o S g x‖ = 1 := arcAt_norm o S g x
  have hs (x : G) : ‖star (screenArcAt o S g x)‖ = 1 :=
    (Quaternion.norm_star _).trans (hu x)
  have hsq (x : G) : Quaternion.normSq (screenArcAt o S g x) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hu, mul_one]
  refine ⟨screenRotate_preserving hn o G g, ?_, ?_⟩
  · intro σ
    funext x
    change screenSpinAction hn (star (screenArcAt o S g x))
      (screenSpinAction hn (screenArcAt o S g x) (σ x)) = σ x
    exact spinAction_cancel hn _ _ (hs x) (hu x)
      (by rw [Quaternion.star_mul_self, hsq, Quaternion.coe_one]) (σ x)
  · intro σ
    funext x
    change screenSpinAction hn (screenArcAt o S g x)
      (screenSpinAction hn (star (screenArcAt o S g x)) (σ x)) = σ x
    exact spinAction_cancel hn _ _ (hu x) (hs x)
      (by rw [Quaternion.self_mul_star, hsq, Quaternion.coe_one]) (σ x)

end SigmaModel
