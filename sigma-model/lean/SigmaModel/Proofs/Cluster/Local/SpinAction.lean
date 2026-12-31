module

public import SigmaModel.Proofs.Cluster.Grid.LabelAction

/-!
# Relative spin actions for ScreenBadRatio and ScreenBadLocal
Composition and the inverse used at L6153 and L6157.
The identity and the action on unit spins follow the SigmaModel repository's
`SigmaModel/Proofs/Cluster/Grid/LabelAction.lean`.
-/

public section

namespace SigmaModel.ScreenLocal

variable {n a b t w S : ℕ}

theorem arcAt_norm (o : Site t w) (g : ScreenLabels (Site a b)) (x : Site t w) :
    ‖screenArcAt o S g x‖ = 1 := by
  unfold screenArcAt
  dsimp only
  split <;> exact (ScreenLabelAction.proof.1 _ _).2.2 _

private theorem spinAction_val (hn : 3 ≤ n) (u : Quaternion ℝ) (hu : ‖u‖ = 1) (q : Sph n) :
    (screenSpinAction hn u q : Amb n) = Bg.quaternionSpin hn u q := by
  obtain ⟨R, hR, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1 u hu
  have h : ‖Bg.quaternionSpin hn u q‖ = 1 := by rw [← hR]; simp
  simp [screenSpinAction, h]

private theorem quaternionSpin_one (hn : 3 ≤ n) (v : Amb n) :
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

theorem spinAction_one (hn : 3 ≤ n) (q : Sph n) : screenSpinAction hn 1 q = q :=
  Subtype.ext ((spinAction_val hn 1 (by simp) q).trans (quaternionSpin_one hn _))

private theorem spinAction_mul (hn : 3 ≤ n) (u v : Quaternion ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (q : Sph n) :
    screenSpinAction hn (u * v) q = screenSpinAction hn u (screenSpinAction hn v q) := by
  apply Subtype.ext
  rw [spinAction_val hn _ (by simp [norm_mul, hu, hv]), spinAction_val hn u hu,
    spinAction_val hn v hv]
  exact (Bg.Quaternion.proof.2.2 n hn).2.1 u v hu hv q

theorem measurable_spinAction (hn : 3 ≤ n) (u : Quaternion ℝ) (hu : ‖u‖ = 1) :
    Measurable (screenSpinAction hn u) := by
  obtain ⟨R, hR, _⟩ := (Bg.Quaternion.proof.2.2 n hn).1 u hu
  have he : screenSpinAction hn u = rotSpin R := by
    funext q
    exact Subtype.ext ((spinAction_val hn u hu q).trans (hR q).symm)
  rw [he]
  exact ((R.continuous.comp continuous_subtype_val).subtype_mk
    (fun q => (rotSpin R q).property)).measurable

theorem measurable_changed (hn : 3 ≤ n) (o : Site t w) (G : Finset (Site t w))
    (old new : ScreenLabels (Site a b)) : Measurable (screenChanged hn o S G old new) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ G
  · have hu : ‖screenRelativeArc o S old new x‖ = 1 := by
      simp [screenRelativeArc, norm_mul, arcAt_norm]
    simpa only [screenChanged, ite_eq_left hx, Function.comp_def] using
      (measurable_spinAction hn _ hu).comp (measurable_pi_apply x)
  · simpa only [screenChanged, ite_eq_right hx] using (measurable_pi_apply x :
      Measurable (fun q : Config (Site t w) n => q x))

theorem restrict_changed_eq_rotate (hn : 3 ≤ n) (o : Site t w) (G : Finset (Site t w))
    (old new : ScreenLabels (Site a b)) (q : Config (Site t w) n) :
    G.restrict (screenChanged hn o S G old new q) =
      screenRotate hn o S G new false (screenRotate hn o S G old true (G.restrict q)) := by
  funext x
  simpa only [Finset.restrict, screenChanged, x.property, ite_true, screenRelativeArc,
    screenRotate, Bool.false_eq_true, ↓reduceIte, Bool.true_eq] using
    spinAction_mul hn (screenArcAt o S new x) (star (screenArcAt o S old x))
      (arcAt_norm o new x) (by rw [Quaternion.norm_star, arcAt_norm]) (q x)

end SigmaModel.ScreenLocal
