module

public import SigmaModel.Proofs.Replace.Boundary.SiteCurve
public import SigmaModel.Proofs.Replace.Boundary.PenaltyScalar
public import SigmaModel.Proofs.Replace.Boundary.Geometry
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! One-site penalty variation, P2:L1400–1404. -/

public section

namespace SigmaModel.Replace
open Compact CompactQuartic Filter Set
open scoped Topology

noncomputable section

theorem penalty_extension_smooth {R : ℕ} [NeZero R] (d : Tests)
    (q : Config (Site R R) 3) :
    ContDiffAt ℝ 2 (normalizedExtension d.V) (fun x => (q x : Amb 3)) := by
  let p := fun x => (q x : Amb 3)
  have hnear (x : Site R R) : ∀ᶠ w : Site R R → Amb 3 in 𝓝 p, w x ≠ 0 :=
    (continuous_apply x).continuousAt.eventually_ne (spin_ne_zero (q x))
  have he : normalizedExtension d.V =ᶠ[𝓝 p] fun w =>
      d.ζ * ∑ e : Bond R,
        penaltyPrimitive d (‖hat (w e.1)-hat (w e.tip)‖^2/2) := by
    filter_upwards [Filter.eventually_all.mpr hnear] with w hw
    unfold normalizedExtension
    rw [dite_eq_left hw]
    unfold Tests.V
    simp only [penaltyPrimitive_eq, chord, unitSpin]
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro e _
  have h (x : Site R R) : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Site R R → Amb 3 => hat (w x)) p :=
    (hat_smooth (spin_ne_zero (q x))).comp (f := fun w : Site R R → Amb 3 => w x)
      (g := @hat 3) p (by fun_prop)
  exact ((penaltyPrimitive_smooth d).contDiffAt.comp p
    ((((h e.1).sub (h e.tip)).norm_sq ℝ).div_const 2)).of_le (by simp)

theorem spinEnergy_extension_smooth {R : ℕ} [NeZero R] (d : Tests)
    {U : Config (Site R R) 3 → ℝ} {τ C rate : ℝ} (hU : IsRegularEnergy τ C rate U)
    {q : Config (Site R R) 3} (hq : q ∈ chart τ) :
    ContDiffAt ℝ 2 (normalizedExtension (spinEnergy d U)) (fun x => (q x : Amb 3)) := by
  have he : normalizedExtension (spinEnergy d U) =
      normalizedExtension U + normalizedExtension d.V := by
    funext p
    unfold normalizedExtension
    by_cases h : ∀ x, p x ≠ 0
    · rw [dite_eq_left h, Pi.add_apply, dite_eq_left h, dite_eq_left h]
      unfold spinEnergy
      rfl
    · rw [dite_eq_right h, Pi.add_apply, dite_eq_right h, dite_eq_right h, add_zero]
  rw [he]
  exact ((smooth_at_config hU.1 hq).of_le (by simp)).add (penalty_extension_smooth d q)

namespace SiteTurn

variable {R : ℕ} [NeZero R] {q : Config (Site R R) 3} (T : SiteTurn q)

def chordArg (e : Bond R) (t : ℝ) : ℝ :=
  1 - inner ℝ (T.config t e.1 : Amb 3) (T.config t e.tip : Amb 3)

def chordArg' (e : Bond R) (t : ℝ) : ℝ :=
  -inner ℝ ((Pi.single T.site (T.velocity t) : Site R R → Amb 3) e.1) (T.config t e.tip : Amb 3) -
    inner ℝ (T.config t e.1 : Amb 3) ((Pi.single T.site (T.velocity t) : Site R R → Amb 3) e.tip)

def chordArg'' (e : Bond R) (t : ℝ) : ℝ :=
  -inner ℝ ((Pi.single T.site (-T.point t) : Site R R → Amb 3) e.1) (T.config t e.tip : Amb 3) -
    2*inner ℝ ((Pi.single T.site (T.velocity t) : Site R R → Amb 3) e.1)
      ((Pi.single T.site (T.velocity t) : Site R R → Amb 3) e.tip) -
    inner ℝ (T.config t e.1 : Amb 3) ((Pi.single T.site (-T.point t) : Site R R → Amb 3) e.tip)

omit [NeZero R] in
theorem chordArg_eq (e : Bond R) (t : ℝ) :
    T.chordArg e t = chord (T.config t) e ^ 2 / 2 := by
  unfold chordArg chord
  rw [norm_sub_sq_real, spin_norm, spin_norm]
  ring

omit [NeZero R] in
theorem chordArg_bounds (e : Bond R) (t : ℝ) : 0 ≤ T.chordArg e t ∧ T.chordArg e t ≤ 2 := by
  have h := abs_real_inner_le_norm (T.config t e.1 : Amb 3) (T.config t e.tip : Amb 3)
  simp only [spin_norm, mul_one] at h
  unfold chordArg
  constructor <;> linarith [abs_le.mp h]

omit [NeZero R] in
theorem chordArg_deriv (e : Bond R) (t : ℝ) :
    HasDerivAt (T.chordArg e) (T.chordArg' e t) t := by
  have h := hasDerivAt_pi.mp (T.config_deriv t)
  have hh := ((h e.1).inner ℝ (h e.tip)).const_sub 1
  convert hh using 1
  · rfl
  · unfold chordArg'
    ring

omit [NeZero R] in
theorem chordArg_deriv₂ (e : Bond R) (t : ℝ) :
    HasDerivAt (T.chordArg' e) (T.chordArg'' e t) t := by
  have h := hasDerivAt_pi.mp (T.config_deriv t)
  have h' := hasDerivAt_pi.mp (T.field_velocity_deriv t)
  have hh := (((h' e.1).inner ℝ (h e.tip)).neg).sub ((h e.1).inner ℝ (h' e.tip))
  convert hh using 1
  · rfl
  · unfold chordArg''
    ring

omit [NeZero R] in
private theorem single_norm_le (v : Amb 3) (hv : ‖v‖ ≤ 1) (x : Site R R) :
    ‖(Pi.single T.site v : Site R R → Amb 3) x‖ ≤ 1 := by
  by_cases hx : x = T.site
  · simpa [hx] using hv
  · simp [Pi.single_eq_of_ne hx]

private theorem small_inner {a b : Amb 3} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |inner ℝ a b| ≤ 1 :=
  (abs_real_inner_le_norm a b).trans
    ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (by simpa using hb))

omit [NeZero R] in
theorem chordArg'_bound (e : Bond R) (t : ℝ) : |T.chordArg' e t| ≤ 2 := by
  have hv (x : Site R R) := T.single_norm_le (T.velocity t) (T.velocity_norm t).le x
  have h₁ := small_inner (hv e.1) (show ‖(T.config t e.tip : Amb 3)‖ ≤ 1 by simp)
  have h₂ := small_inner (show ‖(T.config t e.1 : Amb 3)‖ ≤ 1 by simp) (hv e.tip)
  unfold chordArg'
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
    (abs_le.mp h₂).1, (abs_le.mp h₂).2], by linarith [(abs_le.mp h₁).1,
    (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2]⟩

omit [NeZero R] in
theorem chordArg''_bound (e : Bond R) (t : ℝ) : |T.chordArg'' e t| ≤ 4 := by
  have hv (x : Site R R) := T.single_norm_le (T.velocity t) (T.velocity_norm t).le x
  have ha (x : Site R R) := T.single_norm_le (-T.point t) (by simp [T.point_norm]) x
  have h₁ := abs_le.mp (small_inner (ha e.1)
    (show ‖(T.config t e.tip : Amb 3)‖ ≤ 1 by simp))
  have h₂ := abs_le.mp (small_inner (hv e.1) (hv e.tip))
  have h₃ := abs_le.mp (small_inner (show ‖(T.config t e.1 : Amb 3)‖ ≤ 1 by simp) (ha e.tip))
  unfold chordArg''
  exact abs_le.mpr ⟨by linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2],
    by linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]⟩

private theorem chordArg_outside (e : Bond R) (t : ℝ)
    (he : e ∉ touchingBonds ({T.site} : Finset (Site R R))) :
    T.chordArg' e t = 0 ∧ T.chordArg'' e t = 0 := by
  simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, not_or] at he
  simp [chordArg', chordArg'', Pi.single_eq_of_ne he.1, Pi.single_eq_of_ne he.2]

private theorem touching_card (y : Site R R) :
    (touchingBonds ({y} : Finset (Site R R))).card ≤ 4 := by
  classical
  let A := (Finset.univ : Finset (Fin 2)).image (fun i => (y,i))
  let B := (Finset.univ : Finset (Fin 2)).image (fun i => (y-step R R i,i))
  have hsub : touchingBonds ({y} : Finset (Site R R)) ⊆ A ∪ B := by
    intro e he
    simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at he
    rcases he with he | he
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨e.2, Finset.mem_univ _, Prod.ext he.symm rfl⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨e.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩
      change e.1 + step R R e.2 = y at he
      rw [← he, add_sub_cancel_right]
  have hA : A.card ≤ 2 := Finset.card_image_le.trans (by simp)
  have hB : B.card ≤ 2 := Finset.card_image_le.trans (by simp)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

def penaltyVelocity (d : Tests) (t : ℝ) : ℝ :=
  d.ζ * ∑ e : Bond R, deriv (penaltyPrimitive d) (T.chordArg e t) * T.chordArg' e t

def penaltyAccel (d : Tests) (t : ℝ) : ℝ :=
  d.ζ * ∑ e : Bond R, (deriv (deriv (penaltyPrimitive d)) (T.chordArg e t) *
    (T.chordArg' e t)^2 + deriv (penaltyPrimitive d) (T.chordArg e t) * T.chordArg'' e t)

theorem penalty_deriv (d : Tests) (t : ℝ) :
    HasDerivAt (fun s => d.V (T.config s)) (T.penaltyVelocity d t) t := by
  have he : (fun s => d.V (T.config s)) =
      fun s => d.ζ * ∑ e : Bond R, penaltyPrimitive d (T.chordArg e s) := by
    funext s
    simp only [Tests.V, penaltyPrimitive_eq, chordArg_eq]
  rw [he, penaltyVelocity, penaltyPrimitive_deriv]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun e _ =>
    ((penaltyPrimitive_hasDerivAt d (T.chordArg e t)).comp t (T.chordArg_deriv e t))).const_mul _

theorem penalty_velocity_deriv (d : Tests) (t : ℝ) :
    HasDerivAt (T.penaltyVelocity d) (T.penaltyAccel d t) t := by
  unfold penaltyVelocity penaltyAccel
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro e _
  have hc : ContDiff ℝ 2 (penaltyPrimitive d) := (penaltyPrimitive_smooth d).of_le (by simp)
  have hd : DifferentiableAt ℝ (deriv (penaltyPrimitive d)) (T.chordArg e t) :=
    hc.differentiable_deriv_two _
  have hh := (hd.hasDerivAt.comp t (T.chordArg_deriv e t)).mul (T.chordArg_deriv₂ e t)
  convert hh using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

theorem penalty_accel_bound (d : Tests) (hδ : 0 < d.δ) (hδ1 : d.δ ≤ 1)
    (hζ : 0 ≤ d.ζ) (hζ1 : d.ζ ≤ 1) (t : ℝ) :
    |T.penaltyAccel d t| ≤ 128*Real.exp 1*d.δ^(-5/4:ℝ) := by
  let B := 4*Real.exp 1*d.δ^(-5/4:ℝ)
  let g := fun e : Bond R =>
    deriv (deriv (penaltyPrimitive d)) (T.chordArg e t) * (T.chordArg' e t)^2 +
      deriv (penaltyPrimitive d) (T.chordArg e t) * T.chordArg'' e t
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg (e : Bond R) : |g e| ≤ 8*B := by
    have h := T.chordArg_bounds e t
    have hp := penaltyPrimitive_bounds d hδ hδ1 h.1 h.2
    change |deriv (penaltyPrimitive d) (T.chordArg e t)| ≤ B ∧
      |deriv (deriv (penaltyPrimitive d)) (T.chordArg e t)| ≤ B at hp
    have h₁ := T.chordArg'_bound e t
    have h₂ := T.chordArg''_bound e t
    have hsq : (T.chordArg' e t)^2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h₁ 2).trans_eq (by norm_num)
    calc
      _ ≤ |deriv (deriv (penaltyPrimitive d)) (T.chordArg e t) *
          (T.chordArg' e t)^2| +
          |deriv (penaltyPrimitive d) (T.chordArg e t) * T.chordArg'' e t| :=
        abs_add_le _ _
      _ ≤ B*4 + B*4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (T.chordArg' e t))]
        exact add_le_add (mul_le_mul hp.2 hsq (sq_nonneg _) hB)
          (mul_le_mul hp.1 h₂ (abs_nonneg _) hB)
      _ = _ := by ring
  have hz (e : Bond R) (he : e ∉ touchingBonds ({T.site} : Finset (Site R R))) : g e = 0 := by
    have hh := T.chordArg_outside e t he
    simp [g, hh.1, hh.2]
  have he : ∑ e : Bond R, g e = ∑ e ∈ touchingBonds ({T.site} : Finset (Site R R)), g e :=
    (Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hz e he)).symm
  change |d.ζ * ∑ e : Bond R, g e| ≤ _
  rw [abs_mul, abs_of_nonneg hζ, he]
  have hs := (Finset.abs_sum_le_sum_abs g (touchingBonds ({T.site} : Finset (Site R R)))).trans
    (Finset.sum_le_sum fun e _ => hg e)
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have hcard : ((touchingBonds ({T.site} : Finset (Site R R))).card : ℝ) ≤ 4 :=
    by exact_mod_cast touching_card T.site
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 8*B))
  calc
    _ ≤ 1*(4*(8*B)) := mul_le_mul hζ1 hs' (abs_nonneg _) zero_le_one
    _ = _ := by dsimp [B]; ring

end SiteTurn
end
end SigmaModel.Replace

