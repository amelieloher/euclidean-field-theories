module

public import SigmaModel.Statements.JoinCont.Variation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # A and B, P2:L4162–4171
Joint regularity of the compensated continuum step from the sphere variation.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace SigmaModel

private noncomputable def rawStep (c : Sph 3) (a : Fin 3) (w : Amb 3) (b t : ℝ) : Amb 3 :=
  w + (t * b) • (joinDefect c w • EuclideanSpace.single a (1 : ℝ) - w a • (w - (c : Amb 3))) +
    (t ^ 2 * b ^ 2 / 2) • (((1 + joinDefect c w) / 3) •
      ((c : Amb 3) - inner ℝ (c : Amb 3) w • w))

private theorem rawStep_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {w : X → Amb 3} {b t : X → ℝ} (c : Sph 3) (a : Fin 3)
    (hw : ContDiffOn ℝ 2 w U) (hb : ContDiffOn ℝ 2 b U) (ht : ContDiffOn ℝ 2 t U) :
    ContDiffOn ℝ 2 (fun x => rawStep c a (w x) (b x) (t x)) U := by
  have hi : ContDiffOn ℝ 2 (fun x => inner ℝ (c : Amb 3) (w x)) U :=
    contDiffOn_const.inner ℝ hw
  have hd : ContDiffOn ℝ 2 (fun x => joinDefect c (w x)) U :=
    contDiffOn_const.sub hi
  have ha : ContDiffOn ℝ 2 (fun x => w x a) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn hw
  have hVector : ContDiffOn ℝ 2
      (fun x => joinDefect c (w x) • EuclideanSpace.single a (1 : ℝ) -
        w x a • (w x - (c : Amb 3))) U :=
    (hd.smul contDiffOn_const).sub (ha.smul (hw.sub contDiffOn_const))
  have hDrift : ContDiffOn ℝ 2
      (fun x => ((1 + joinDefect c (w x)) / 3) •
        ((c : Amb 3) - inner ℝ (c : Amb 3) (w x) • w x)) U :=
    ((contDiffOn_const.add hd).div_const 3).smul (contDiffOn_const.sub (hi.smul hw))
  exact (hw.add ((ht.mul hb).smul hVector)).add
    ((((ht.pow 2).mul (hb.pow 2)).div_const 2).smul hDrift)

private theorem step_eq {v : JoinContField} (c : Sph 3) (χ : E2 → ℝ) (a : Fin 3)
    (τ : ℝ) {x : E2} (h : ‖v x‖ = 1) :
    joinContStep v c χ a τ x =
      joinCurve c ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using h⟩ a (χ x) τ := by
  unfold joinContStep
  rw [dite_eq_left h]

private theorem step_smooth (hV : JoinVariation.Stmt)
    {R : ℝ} {v : JoinContField} (hv : JoinContRegular R v)
    (c : Sph 3) (χ : E2 → ℝ) (hχ : ContDiff ℝ 2 χ) (a : Fin 3) :
    ContDiffOn ℝ 2 (fun p : ℝ × E2 => joinContStep v c χ a p.1 p.2)
      (Set.univ ×ˢ joinContRegion R) := by
  let U : Set (ℝ × E2) := Set.univ ×ˢ joinContRegion R
  have cv : ContDiffOn ℝ 2 (fun p : ℝ × E2 => v p.2) U :=
    hv.1.comp contDiffOn_snd fun _ hp => hp.2
  have cχ : ContDiffOn ℝ 2 (fun p : ℝ × E2 => χ p.2) U :=
    (hχ.comp contDiff_snd).contDiffOn
  have cr := rawStep_smooth c a cv cχ (contDiffOn_fst :
    ContDiffOn ℝ 2 (Prod.fst : ℝ × E2 → ℝ) U)
  have ne (p : ℝ × E2) (hp : p ∈ U) : rawStep c a (v p.2) (χ p.2) p.1 ≠ 0 := by
    let w : Sph 3 := ⟨v p.2, by simpa [Metric.mem_sphere, dist_zero_right] using hv.2 _ hp.2⟩
    exact ((hV c w a).2.2.1 (χ p.2) p.1).1
  have hn := (cr.norm ℝ ne).inv fun p hp => norm_ne_zero_iff.2 (ne p hp)
  refine (hn.smul cr).congr fun p hp => ?_
  rw [step_eq c χ a p.1 (hv.2 _ hp.2)]
  rfl

private theorem chord_le_angle (p q : Amb 3) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - q‖ ≤ InnerProductGeometry.angle p q := by
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm p q
  rw [hp, hq, mul_one, mul_one] at hcos
  have h := Real.one_sub_sq_div_two_le_cos (x := InnerProductGeometry.angle p q)
  have hsq : ‖p - q‖ ^ 2 ≤ InnerProductGeometry.angle p q ^ 2 := by
    rw [norm_sub_sq_real, hp, hq]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (InnerProductGeometry.angle_nonneg _ _)).2

private theorem step_regular_slice (hV : JoinVariation.Stmt)
    {R : ℝ} {v : JoinContField} (hv : JoinContRegular R v) (c : Sph 3) (χ : E2 → ℝ)
    (a : Fin 3) (τ : ℝ) (hs : ContDiffOn ℝ 2 (fun p : ℝ × E2 => joinContStep v c χ a p.1 p.2)
      (Set.univ ×ˢ joinContRegion R)) : JoinContRegular R (joinContStep v c χ a τ) := by
  have hpair : ContDiffOn ℝ 2 (fun x : E2 => (τ, x)) (joinContRegion R) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hm : MapsTo (fun x : E2 => (τ, x)) (joinContRegion R)
      ((Set.univ : Set ℝ) ×ˢ joinContRegion R) := fun _ hx => ⟨mem_univ _, hx⟩
  have hh := hs.comp hpair hm
  unfold JoinContRegular
  refine ⟨hh, ?_⟩
  intro x hx
  have h := hv.2 x hx
  let w : Sph 3 := ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using h⟩
  rw [step_eq c χ a τ h]
  exact ((hV c w a).2.2.1 (χ x) τ).2

private theorem step_zero_time (hV : JoinVariation.Stmt)
    (v : JoinContField) (c : Sph 3) (χ : E2 → ℝ) (a : Fin 3) :
    joinContStep v c χ a 0 = v := by
  funext x
  by_cases h : ‖v x‖ = 1
  · let w : Sph 3 := ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using h⟩
    rw [step_eq c χ a 0 h]
    exact ((hV c w a).2.2.2.1 (χ x)).2.1
  · simp [joinContStep, h]

private theorem step_zero_cutoff (hV : JoinVariation.Stmt)
    (v : JoinContField) (c : Sph 3) (χ : E2 → ℝ) (a : Fin 3) (τ : ℝ) (x : E2) (hx : χ x = 0) :
    joinContStep v c χ a τ x = v x := by
  by_cases h : ‖v x‖ = 1
  · let w : Sph 3 := ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using h⟩
    rw [step_eq c χ a τ h, hx]
    exact ((hV c w a).2.2.2.2.1 0 τ).2
  · simp [joinContStep, h]

private theorem step_chord (hV : JoinVariation.Stmt) (v : JoinContField)
    (c : Sph 3) (χ : E2 → ℝ) (a : Fin 3) (s t : ℝ) (x : E2) (hx : ‖v x‖ = 1) :
    ‖joinContStep v c χ a s x - joinContStep v c χ a t x‖ ≤
      InnerProductGeometry.angle
        (joinCurve c ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩ a (χ x) s)
        (joinCurve c ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩ a (χ x) t) := by
  let w : Sph 3 := ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩
  rw [step_eq c χ a s hx, step_eq c χ a t hx]
  exact chord_le_angle _ _ ((hV c w a).2.2.1 (χ x) s).2 ((hV c w a).2.2.1 (χ x) t).2

/-- The normalized sphere variation is jointly C² on the buffered disk. -/
theorem joinContStepRegular_of_variation (hV : JoinVariation.Stmt) (hT : JoinStepTaylor.Stmt) :
    JoinContStepRegular.Stmt := by
  obtain ⟨C, hC, _, hspeed, _⟩ := hT
  refine ⟨C, hC, ?_⟩
  intro R v hv c χ hχ hχ01 a
  have hs := step_smooth hV hv c χ hχ a
  refine ⟨hs, fun τ => step_regular_slice hV hv c χ a τ hs, step_zero_time hV v c χ a,
    step_zero_cutoff hV v c χ a, ?_⟩
  intro s hs' t ht x hx
  have h := hv.2 x hx
  let w : Sph 3 := ⟨v x, by simpa [Metric.mem_sphere, dist_zero_right] using h⟩
  exact (step_chord hV v c χ a s t x h).trans (hspeed c w a (χ x) (hχ01 x) s hs' t ht)

end SigmaModel
