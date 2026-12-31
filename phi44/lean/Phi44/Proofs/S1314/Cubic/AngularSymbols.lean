module

public import Phi44.Proofs.S1314.Cubic.FiniteProfileSymbol
public import Phi44.Proofs.S1314.Cubic.ReferenceTails
public import Phi44.Proofs.S1314.Cubic.CenteredGrid
import Phi44.Proofs.S7.Ref.ProfileChart
import Phi44.Proofs.S7.Ref.StripPrecision

/-!
# Periodic symbols in the fixed-level Riemann sum

All angular arguments can be unwrapped before applying the
periodic covariance and profile symbols. Clamping the physical
parameters preserves continuity at mass zero.
-/

open Filter MeasureTheory Complex Set
open scoped Matrix Topology ComplexConjugate

namespace Phi44.Proofs

public abbrev CubicAngularPair := (Fin 4 → ℝ) × (Fin 4 → ℝ)

@[expose] public noncomputable def cubicAngularPrecision (s : ℕ) [NeZero s] (τ ν t : ℝ)
    (q : Fin 4 → ℝ) : ℝ :=
  (periodicRefPrecision s τ ν t (fun i => (q i : ℂ))).re

private noncomputable def clampReal (a b x : ℝ) : ℝ := max a (min b x)

private theorem clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clampReal a b x ∈ Icc a b :=
  ⟨le_max_left .., max_le h (min_le_left ..)⟩

private theorem clamp_eq {a b x : ℝ} (hx : x ∈ Icc a b) : clampReal a b x = x := by
  unfold clampReal
  rw [min_eq_right hx.2, max_eq_right hx.1]

@[expose] public noncomputable def cubicClampedNu (ν : ℝ) : ℝ := max (1 / 2) (min 2 ν)

@[expose] public noncomputable def cubicClampedMass (t : ℝ) : ℝ := max 0 (min 1 t)

public theorem cubic_clampedNu_eq {ν : ℝ} (h : ν ∈ Icc (1 / 2 : ℝ) 2) : cubicClampedNu ν = ν := clamp_eq h

public theorem cubic_clampedMass_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : cubicClampedMass t = t := clamp_eq h

private noncomputable def cubicSymbolChart (z : ℝ × ℝ × (Fin 4 → ℝ)) : ℂ × ℂ × (Fin 4 → ℂ) :=
  ((cubicClampedNu z.1 : ℂ), (cubicClampedMass z.2.1 : ℂ), fun i => (z.2.2 i : ℂ))

private theorem symbolChart_continuous : Continuous cubicSymbolChart := by
  unfold cubicSymbolChart cubicClampedNu cubicClampedMass
  fun_prop

/-- Continuity of the inverse covariance in the real angular variables
and in the clamped stiffness and mass parameters. -/
public theorem cubic_angular_precision_continuous {s : ℕ} [NeZero s] (hs : Odd s)
    {τ : ℝ} (hτ : τ ∈ Icc 0 2) :
    Continuous (fun z : ℝ × ℝ × (Fin 4 → ℝ) =>
      cubicAngularPrecision s τ (cubicClampedNu z.1) (cubicClampedMass z.2.1) z.2.2) := by
  obtain ⟨ε, hε, h⟩ := periodicRefPrecision_differentiable_bounded
  apply continuous_iff_continuousAt.mpr
  intro z
  have hν : cubicClampedNu z.1 ∈ Icc (1 / 2 : ℝ) 2 := clamp_mem (by norm_num) _
  have ht : cubicClampedMass z.2.1 ∈ Icc (0 : ℝ) 1 := clamp_mem zero_le_one _
  have hh := (h s hs τ hτ _ hν _ ht (cubicSymbolChart z)
    (show ‖(cubicClampedNu z.1 : ℂ) - (cubicClampedNu z.1 : ℂ)‖ < ε by simpa)
    (show ‖(cubicClampedMass z.2.1 : ℂ) - (cubicClampedMass z.2.1 : ℂ)‖ < ε by simpa)
    (fun i => show |(z.2.2 i : ℂ).im| < ε by simpa)).1.continuousAt
  exact Complex.continuous_re.continuousAt.comp (hh.comp symbolChart_continuous.continuousAt)

/-- Continuity of a fixed-offset periodic profile through mass zero. -/
public theorem cubic_angular_profile_continuous {s : ℕ} [NeZero s] (hs : Odd s)
    {τ : ℝ} (hτ : τ ∈ Icc 0 2) (d : Site) (hd : ∀ i, |(d i : ℝ)| ≤ s) :
    Continuous (fun z : ℝ × ℝ × (Fin 4 → ℝ) =>
      periodicRefProfile s τ (cubicClampedNu z.1) (cubicClampedMass z.2.1) (fun i => (z.2.2 i : ℂ)) d none) := by
  obtain ⟨ε, hε, K, hK, h⟩ := periodicRefProfile_differentiable_bounded
  apply continuous_iff_continuousAt.mpr
  intro z
  have hν : cubicClampedNu z.1 ∈ Icc (1 / 2 : ℝ) 2 := clamp_mem (by norm_num) _
  have ht : cubicClampedMass z.2.1 ∈ Icc (0 : ℝ) 1 := clamp_mem zero_le_one _
  have hh := (h s hs τ hτ _ hν _ ht d hd none (cubicSymbolChart z)
    (show ‖(cubicClampedNu z.1 : ℂ) - (cubicClampedNu z.1 : ℂ)‖ < ε by simpa)
    (show ‖(cubicClampedMass z.2.1 : ℂ) - (cubicClampedMass z.2.1 : ℂ)‖ < ε by simpa)
    (fun i => show |(z.2.2 i : ℂ).im| < ε by simpa)).1.continuousAt
  exact hh.comp symbolChart_continuous.continuousAt

/-- The clamped periodic numerator is continuous in the two free
angular arguments and in the two physical parameters. -/
public theorem cubic_periodic_numerator_continuous {s : ℕ} [NeZero s] (hs : Odd s)
    {τ : ℝ} (hτ : τ ∈ Icc 0 2) :
    Continuous (fun z : ℝ × ℝ × CubicAngularPair =>
      ‖cubicProfileMultiplier s τ (cubicClampedNu z.1) (cubicClampedMass z.2.1)
        (fun i => (z.2.2.1 i : ℂ)) (fun i => (z.2.2.2 i : ℂ))
        (fun i => ((-z.2.2.1 - z.2.2.2) i : ℂ))‖ ^ 2) := by
  let t (z : ℝ × ℝ × CubicAngularPair) := cubicClampedMass z.2.1
  have ht : Continuous t := by unfold t cubicClampedMass; fun_prop
  have ht₀ (z) : 0 ≤ t z := le_max_left ..
  let F (d : TorusSite s) (z : ℝ × ℝ × (Fin 4 → ℝ)) :=
    periodicRefProfile s τ (cubicClampedNu z.1) (cubicClampedMass z.2.1) (fun i => (z.2.2 i : ℂ)) (liftSite d) none
  have hF (d : TorusSite s) : Continuous (F d) := by
    refine cubic_angular_profile_continuous hs hτ _ fun i => ?_
    have he : (liftSite d i : ℝ) = ((d i).val : ℝ) := by simp [liftSite]
    rw [he, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (ZMod.val_lt (d i)).le
  let q₁ (z : ℝ × ℝ × CubicAngularPair) : ℝ × ℝ × (Fin 4 → ℝ) := (z.1, z.2.1, z.2.2.1)
  let q₂ (z : ℝ × ℝ × CubicAngularPair) : ℝ × ℝ × (Fin 4 → ℝ) := (z.1, z.2.1, z.2.2.2)
  let q₃ (z : ℝ × ℝ × CubicAngularPair) : ℝ × ℝ × (Fin 4 → ℝ) := (z.1, z.2.1, -z.2.2.1 - z.2.2.2)
  have hc₁ : Continuous q₁ := by unfold q₁; fun_prop
  have hc₂ : Continuous q₂ := by unfold q₂; fun_prop
  have hc₃ : Continuous q₃ := by unfold q₃; fun_prop
  have hc (d : TorusSite s) : Continuous (fun z =>
      conj (F d (q₁ z)) * conj (F d (q₂ z)) * conj (F d (q₃ z))) :=
    (((Complex.continuous_conj.comp ((hF d).comp hc₁)).mul
      (Complex.continuous_conj.comp ((hF d).comp hc₂))).mul
      (Complex.continuous_conj.comp ((hF d).comp hc₃)))
  have hA : Continuous (fun z => (((1 + τ * t z : ℝ) : ℂ))⁻¹) := by
    apply Continuous.inv₀ (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul ht)))
    intro z
    exact Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hτ.1 (ht₀ z))).ne'
  let H (z : ℝ × ℝ × CubicAngularPair) :=
    (((1 + τ * t z : ℝ) : ℂ))⁻¹ * ((s : ℂ) ^ 4)⁻¹ *
      ∑ d : TorusSite s, conj (F d (q₁ z)) * conj (F d (q₂ z)) * conj (F d (q₃ z))
  have hH : Continuous H :=
    (hA.mul continuous_const).mul (continuous_finsetSum _ (fun d _ => hc d))
  exact hH.norm.pow 2

/-- The actual precision is nonnegative, including at the massless
boundary by continuity from positive mass. -/
public theorem cubic_angular_precision_nonneg {s : ℕ} [NeZero s] (hs : Odd s)
    {τ ν t : ℝ} (hτ : τ ∈ Icc 0 2) (hν : ν ∈ Icc (1 / 2) 2) (ht : t ∈ Icc 0 1)
    (q : Fin 4 → ℝ) : 0 ≤ cubicAngularPrecision s τ ν t q := by
  have hpos (t' : ℝ) (ht' : 0 < t') : 0 ≤ cubicAngularPrecision s τ ν t' q := by
    have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
    rw [cubicAngularPrecision, periodicRefPrecision_ofReal hs τ ν t' hν₀ ht', Complex.ofReal_re]
    apply inv_nonneg.mpr (add_nonneg hτ.1 (Finset.sum_nonneg fun k _ => ?_))
    exact div_nonneg (sq_nonneg _) (complexAlias_ofReal hs ν t' hν₀ ht' q k).2.1.le
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    let j (t : ℝ) : ℝ × ℝ × (Fin 4 → ℝ) := (ν, t, q)
    have hj : Continuous j := by unfold j; fun_prop
    have hc := (cubic_angular_precision_continuous hs hτ).comp hj
    have hlim := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hh : ∀ᶠ t' in 𝓝[>] (0 : ℝ), 0 ≤ (fun z : ℝ × ℝ × (Fin 4 → ℝ) =>
      cubicAngularPrecision s τ (cubicClampedNu z.1) (cubicClampedMass z.2.1) z.2.2) (j t') := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t' ht'
      change 0 ≤ cubicAngularPrecision s τ (cubicClampedNu ν) (cubicClampedMass t') q
      rw [cubic_clampedNu_eq hν, cubic_clampedMass_eq ⟨ht'.1.le, ht'.2⟩]
      exact hpos t' ht'.1
    have he := ge_of_tendsto hlim hh
    change 0 ≤ cubicAngularPrecision s τ (cubicClampedNu ν) (cubicClampedMass 0) q at he
    rwa [cubic_clampedNu_eq hν, cubic_clampedMass_eq ⟨le_rfl, zero_le_one⟩] at he
  · exact hpos _ h

end Phi44.Proofs
