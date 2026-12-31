module

public import Phi44.Proofs.S1314.Cubic.AngularSamples

/-!
# Removing the singular legs of the periodic summand

The regularized summand is continuous on the full angular chart.
Its factor at each leg increases to one wherever the precision
is positive.
-/

open Filter MeasureTheory Complex Set
open scoped Topology

namespace Phi44.Proofs

@[expose] public noncomputable def cubicLegCutoff (e x : ℝ) : ℝ :=
  min 1 (max 0 (x / e - 1))

public theorem cubic_leg_cutoff_range (e x : ℝ) : cubicLegCutoff e x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

public theorem cubic_leg_cutoff_one {e x : ℝ} (he : 0 < e) (hx : 2 * e ≤ x) :
    cubicLegCutoff e x = 1 := by
  have hh : 2 ≤ x / e := (le_div_iff₀ he).mpr hx
  exact min_eq_left ((by linarith only [hh] : 1 ≤ x / e - 1).trans (le_max_right ..))

private theorem cubic_leg_cutoff_zero {e x : ℝ} (he : 0 < e) (hx : x ≤ e) :
    cubicLegCutoff e x = 0 := by
  have hh := (div_le_one he).mpr hx
  unfold cubicLegCutoff
  rw [max_eq_left (sub_nonpos.mpr hh), min_eq_right zero_le_one]

private theorem cubic_leg_cutoff_antitone {e f x : ℝ} (he : 0 < e) (hef : e ≤ f) (hx : 0 ≤ x) :
    cubicLegCutoff f x ≤ cubicLegCutoff e x :=
  min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right (div_le_div_of_nonneg_left hx he hef) _))

@[expose] public noncomputable def cubicAngularWindow (s : ℕ) [NeZero s]
    (τ ν t e : ℝ) (z : CubicAngularPair) : ℝ :=
  let a := cubicAngularPrecision s τ ν t z.1
  let b := cubicAngularPrecision s τ ν t z.2
  let c := cubicAngularPrecision s τ ν t (-z.1 - z.2)
  cubicLegCutoff e a * cubicLegCutoff e b * cubicLegCutoff e c

public theorem cubic_angular_window_range (s : ℕ) [NeZero s] (τ ν t e : ℝ) (z : CubicAngularPair) :
    cubicAngularWindow s τ ν t e z ∈ Icc (0 : ℝ) 1 := by
  unfold cubicAngularWindow
  have H (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩
  exact H _ _ (H _ _ (cubic_leg_cutoff_range ..) (cubic_leg_cutoff_range ..)) (cubic_leg_cutoff_range ..)

@[expose] public noncomputable def cubicPeriodicRegular (s : ℕ) [NeZero s]
    (τ umin e u ν t : ℝ) (z : CubicAngularPair) : ℝ :=
  let v := cubicClampedNu ν
  let w := cubicClampedMass t
  let a := max e (cubicAngularPrecision s τ v w z.1)
  let b := max e (cubicAngularPrecision s τ v w z.2)
  let c := max e (cubicAngularPrecision s τ v w (-z.1 - z.2))
  ‖cubicProfileMultiplier s τ v w (fun i => (z.1 i : ℂ)) (fun i => (z.2 i : ℂ))
    (fun i => ((-z.1 - z.2) i : ℂ))‖ ^ 2 *
    (a⁻¹ * b⁻¹ * c⁻¹ / (max umin u + a + b + c) ^ 2) *
      cubicAngularWindow s τ v w e z

/-- Continuity of the nonsingular summand jointly in rate, stiffness,
and mass, and in the two free angular variables. -/
public theorem cubic_periodic_regular_continuous {s : ℕ} [NeZero s] (hs : Odd s)
    {τ umin e : ℝ} (hτ : τ ∈ Icc 0 2) (hmin : 0 < umin) (he : 0 < e) :
    Continuous (fun z : (ℝ × ℝ × ℝ) × CubicAngularPair =>
      cubicPeriodicRegular s τ umin e z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let n (z : (ℝ × ℝ × ℝ) × CubicAngularPair) := (z.1.2.1, z.1.2.2, z.2)
  have hn : Continuous n := by unfold n; fun_prop
  have hN := (cubic_periodic_numerator_continuous hs hτ).comp hn
  let P (z : ℝ × ℝ × (Fin 4 → ℝ)) :=
    cubicAngularPrecision s τ (cubicClampedNu z.1) (cubicClampedMass z.2.1) z.2.2
  have hP : Continuous P := cubic_angular_precision_continuous hs hτ
  let e₁ (z : (ℝ × ℝ × ℝ) × CubicAngularPair) : ℝ × ℝ × (Fin 4 → ℝ) := (z.1.2.1, z.1.2.2, z.2.1)
  let e₂ (z : (ℝ × ℝ × ℝ) × CubicAngularPair) : ℝ × ℝ × (Fin 4 → ℝ) := (z.1.2.1, z.1.2.2, z.2.2)
  let e₃ (z : (ℝ × ℝ × ℝ) × CubicAngularPair) : ℝ × ℝ × (Fin 4 → ℝ) := (z.1.2.1, z.1.2.2, -z.2.1 - z.2.2)
  have he₁ : Continuous e₁ := by unfold e₁; fun_prop
  have he₂ : Continuous e₂ := by unfold e₂; fun_prop
  have he₃ : Continuous e₃ := by unfold e₃; fun_prop
  have h₁ := hP.comp he₁
  have h₂ := hP.comp he₂
  have h₃ := hP.comp he₃
  have hχ : Continuous (cubicLegCutoff e) := by unfold cubicLegCutoff; fun_prop
  let a (z : (ℝ × ℝ × ℝ) × CubicAngularPair) := max e (P (e₁ z))
  let b (z : (ℝ × ℝ × ℝ) × CubicAngularPair) := max e (P (e₂ z))
  let c (z : (ℝ × ℝ × ℝ) × CubicAngularPair) := max e (P (e₃ z))
  let u (z : (ℝ × ℝ × ℝ) × CubicAngularPair) := max umin z.1.1 + a z + b z + c z
  have ha : Continuous a := continuous_const.max h₁
  have hb : Continuous b := continuous_const.max h₂
  have hc : Continuous c := continuous_const.max h₃
  have hu : Continuous u := (((continuous_const.max (continuous_fst.comp continuous_fst)).add ha).add hb).add hc
  have hA (x : ℝ) : 0 < max e x := he.trans_le (le_max_left ..)
  have hu₀ (z : (ℝ × ℝ × ℝ) × CubicAngularPair) : 0 < u z :=
    add_pos (add_pos (add_pos (hmin.trans_le (le_max_left ..)) (hA _)) (hA _)) (hA _)
  have hD : Continuous (fun z => (a z)⁻¹ * (b z)⁻¹ * (c z)⁻¹ / (u z) ^ 2) :=
    (((ha.inv₀ (fun _ => (hA _).ne')).mul (hb.inv₀ (fun _ => (hA _).ne'))).mul
      (hc.inv₀ (fun _ => (hA _).ne'))).div (hu.pow 2) (fun z => pow_ne_zero _ (hu₀ z).ne')
  have hW := ((hχ.comp h₁).mul (hχ.comp h₂)).mul (hχ.comp h₃)
  exact (hN.mul hD).mul hW

/-- The clamped expression equals the actual summand times the
three-leg window on the physical parameter range. -/
public theorem cubic_periodic_regular_eq {s : ℕ} [NeZero s] {τ umin e u ν t : ℝ}
    (he : 0 < e) (hu : umin ≤ u) (hν : ν ∈ Icc (1 / 2) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (z : CubicAngularPair) :
    cubicPeriodicRegular s τ umin e u ν t z =
      cubicAngularWindow s τ ν t e z * cubicAngularWeight s τ ν t u z := by
  let a := cubicAngularPrecision s τ ν t z.1
  let b := cubicAngularPrecision s τ ν t z.2
  let c := cubicAngularPrecision s τ ν t (-z.1 - z.2)
  dsimp only [cubicPeriodicRegular]
  rw [cubic_clampedNu_eq hν, cubic_clampedMass_eq ht, max_eq_right hu]
  by_cases ha : a ≤ e
  · have h : cubicAngularWindow s τ ν t e z = 0 := by
      dsimp only [cubicAngularWindow]
      rw [cubic_leg_cutoff_zero he ha, zero_mul, zero_mul]
    rw [h, mul_zero, zero_mul]
  by_cases hb : b ≤ e
  · have h : cubicAngularWindow s τ ν t e z = 0 := by
      dsimp only [cubicAngularWindow]
      rw [cubic_leg_cutoff_zero he hb, mul_zero, zero_mul]
    rw [h, mul_zero, zero_mul]
  by_cases hc : c ≤ e
  · have h : cubicAngularWindow s τ ν t e z = 0 := by
      dsimp only [cubicAngularWindow]
      rw [cubic_leg_cutoff_zero he hc, mul_zero]
    rw [h, mul_zero, zero_mul]
  rw [max_eq_right (le_of_not_ge ha), max_eq_right (le_of_not_ge hb), max_eq_right (le_of_not_ge hc)]
  exact mul_comm _ _

/-- The angular integrand is nonnegative on the physical range. -/
public theorem cubic_angular_weight_nonneg {s : ℕ} [NeZero s] (hs : Odd s) {τ ν t u : ℝ}
    (hτ : τ ∈ Icc 0 2) (hν : ν ∈ Icc (1 / 2) 2) (ht : t ∈ Icc (0 : ℝ) 1) (z : CubicAngularPair) :
    0 ≤ cubicAngularWeight s τ ν t u z := by
  unfold cubicAngularWeight
  exact mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (cubic_angular_precision_nonneg hs hτ hν ht _))
      (inv_nonneg.mpr (cubic_angular_precision_nonneg hs hτ hν ht _)))
    (inv_nonneg.mpr (cubic_angular_precision_nonneg hs hτ hν ht _))) (sq_nonneg _))

/-- The windows increase as their precision thresholds decrease. -/
public theorem cubic_angular_window_antitone {s : ℕ} [NeZero s] (hs : Odd s) {τ ν t e f : ℝ}
    (hτ : τ ∈ Icc 0 2) (hν : ν ∈ Icc (1 / 2) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : 0 < e) (hef : e ≤ f) (z : CubicAngularPair) :
    cubicAngularWindow s τ ν t f z ≤ cubicAngularWindow s τ ν t e z := by
  have h (x) := cubic_leg_cutoff_antitone he hef (cubic_angular_precision_nonneg hs hτ hν ht x)
  let a := cubicAngularPrecision s τ ν t z.1
  let b := cubicAngularPrecision s τ ν t z.2
  let c := cubicAngularPrecision s τ ν t (-z.1 - z.2)
  change cubicLegCutoff f a * cubicLegCutoff f b * cubicLegCutoff f c ≤
    cubicLegCutoff e a * cubicLegCutoff e b * cubicLegCutoff e c
  have H (d x : ℝ) : 0 ≤ cubicLegCutoff d x := (cubic_leg_cutoff_range d x).1
  exact mul_le_mul (mul_le_mul (h z.1) (h z.2) (H ..) (H ..)) (h (-z.1 - z.2))
    (H ..) (mul_nonneg (H ..) (H ..))

end Phi44.Proofs
