module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rescaled stationary point and the centered quartic at the first observation
(paper lines 920–926). The stationary-point and quadratic-discriminant arguments
are adapted from `Frontier/W1A/EntryMode.lean` of an earlier formalization. -/

open Filter
open scoped Topology ContDiff

namespace Phi44.Proofs.Entry

public theorem existsUnique_mode (mass u : ℝ) (hmass : -64 < mass) :
    ∃! m : ℝ, (1 + mass / 64) * m + m ^ 3 / 64 = u := by
  let a := 1 + mass / 64
  let G (x : ℝ) := a * x + x ^ 3 / 64
  have ha : 0 < a := by dsimp [a]; linarith
  have hM : StrictMono G := fun _ _ hab => add_lt_add (mul_lt_mul_of_pos_left hab ha)
    (div_lt_div_of_pos_right ((show Odd (3 : ℕ) by decide).strictMono_pow hab) (by norm_num))
  let r := |u| / a + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) ha.le) zero_lt_one
  have hh : |u| ≤ G r := by
    have har : a * r = |u| + a := by
      unfold r
      rw [mul_add, mul_one, mul_comm a (|u| / a), div_mul_cancel₀ _ ha.ne']
    change |u| ≤ a * r + r ^ 3 / 64
    rw [har]
    linarith only [div_nonneg (pow_nonneg hr.le 3) (by norm_num : (0 : ℝ) ≤ 64), ha]
  have hneg : G (-r) = -G r := by dsimp [G]; ring
  have hc : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨m, _, hm⟩ := intermediate_value_Icc (show -r ≤ r by linarith only [hr]) hc.continuousOn
    (show u ∈ Set.Icc (G (-r)) (G r) from
      ⟨by rw [hneg]; exact (neg_le_neg hh).trans (neg_abs_le _), (le_abs_self _).trans hh⟩)
  exact ⟨m, hm, fun m' hm' => hM.injective (hm'.trans hm.symm)⟩

@[expose] public noncomputable def mode (mass : ℝ) (hmass : -64 < mass) (u : ℝ) : ℝ :=
  Classical.choose (existsUnique_mode mass u hmass).exists

public theorem mode_spec (mass : ℝ) (hmass : -64 < mass) (u : ℝ) :
    (1 + mass / 64) * mode mass hmass u + mode mass hmass u ^ 3 / 64 = u :=
  Classical.choose_spec (existsUnique_mode mass u hmass).exists

public theorem mode_neg (mass : ℝ) (hmass : -64 < mass) (u : ℝ) :
    mode mass hmass (-u) = -mode mass hmass u := by
  symm
  apply (existsUnique_mode mass (-u) hmass).unique _ (mode_spec mass hmass (-u))
  linarith only [mode_spec mass hmass u,
    show (1 + mass / 64) * -mode mass hmass u + (-mode mass hmass u) ^ 3 / 64 =
      -((1 + mass / 64) * mode mass hmass u + mode mass hmass u ^ 3 / 64) by ring]

@[expose] public def precision (mass m : ℝ) : ℝ := 64 + mass + 3 * m ^ 2

public theorem precision_pos {mass : ℝ} (hmass : -64 < mass) (m : ℝ) :
    0 < precision mass m := by
  unfold precision
  linarith only [hmass, sq_nonneg m]

public theorem hasDerivAt_mode (mass : ℝ) (hmass : -64 < mass) (u : ℝ) :
    HasDerivAt (mode mass hmass) (64 / precision mass (mode mass hmass u)) u := by
  let G (m : ℝ) := (1 + mass / 64) * m + m ^ 3 / 64
  let m := mode mass hmass u
  have hG : ContDiff ℝ 1 G := by dsimp [G]; fun_prop
  have hd : HasDerivAt G (precision mass m / 64) m := by
    have hh := ((hasDerivAt_id m).const_mul (1 + mass / 64)).add
      (((hasDerivAt_id m).pow 3).div_const 64)
    convert hh using 1
    · ext x
      simp only [G, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [Nat.cast_ofNat, Nat.reduceSub, id_eq]
      unfold precision
      ring
  have hs : HasStrictDerivAt G (precision mass m / 64) m :=
    hG.contDiffAt.hasStrictDerivAt' hd (by norm_num)
  have hp := precision_pos hmass m
  have hleft : ∀ᶠ x in 𝓝 m, mode mass hmass (G x) = x :=
    Eventually.of_forall fun x => (existsUnique_mode mass (G x) hmass).unique
      (mode_spec mass hmass (G x)) rfl
  have hu : G m = u := mode_spec mass hmass u
  simpa only [hu, inv_div] using
    (hs.to_local_left_inverse (div_ne_zero hp.ne' (by norm_num)) hleft).hasDerivAt

public theorem contDiff_mode (mass : ℝ) (hmass : -64 < mass) :
    ContDiff ℝ ∞ (mode mass hmass) := by
  have hd : Differentiable ℝ (mode mass hmass) :=
    fun u => (hasDerivAt_mode mass hmass u).differentiableAt
  have hderiv : deriv (mode mass hmass) =
      fun u => 64 / precision mass (mode mass hmass u) :=
    funext fun u => (hasDerivAt_mode mass hmass u).deriv
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, hderiv]
      refine ⟨hd, by simp, contDiff_const.div ?_ fun u => (precision_pos hmass _).ne'⟩
      unfold precision
      exact contDiff_const.add (contDiff_const.mul (ih.pow 2))

@[expose] public noncomputable def inverseScale (mass : ℝ) (hmass : -64 < mass) (u : ℝ) : ℝ :=
  (√(precision mass (mode mass hmass u)))⁻¹

@[expose] public noncomputable def scaledMode (mass : ℝ) (hmass : -64 < mass) (u : ℝ) : ℝ :=
  mode mass hmass u * inverseScale mass hmass u

public theorem inverseScale_sq (mass : ℝ) (hmass : -64 < mass) (u : ℝ) :
    inverseScale mass hmass u ^ 2 * precision mass (mode mass hmass u) = 1 := by
  have hp := precision_pos hmass (mode mass hmass u)
  unfold inverseScale
  rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

public theorem hasDerivAt_inverseScale (mass : ℝ) (hmass : -64 < mass) (u : ℝ) :
    HasDerivAt (inverseScale mass hmass)
      (-192 * scaledMode mass hmass u * inverseScale mass hmass u ^ 4) u := by
  have hp := precision_pos hmass (mode mass hmass u)
  have hs := Real.sqrt_pos.mpr hp
  have hd := hasDerivAt_mode mass hmass u
  have hprec := (hd.pow 2).const_mul 3 |>.const_add (64 + mass)
  change HasDerivAt (fun v => precision mass (mode mass hmass v)) _ u at hprec
  have hh := (hprec.sqrt hp.ne').inv hs.ne'
  convert hh using 1
  · unfold inverseScale
    rfl
  · simp only [scaledMode, inverseScale, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hs.ne', hp.ne']
    rw [Real.sq_sqrt hp.le]
    ring

public theorem hasDerivAt_scaledMode (mass : ℝ) (hmass : -64 < mass) (u : ℝ) :
    HasDerivAt (scaledMode mass hmass)
      (64 * (1 - 3 * scaledMode mass hmass u ^ 2) * inverseScale mass hmass u ^ 3) u := by
  have hp := precision_pos hmass (mode mass hmass u)
  have hs := inverseScale_sq mass hmass u
  have he : 64 / precision mass (mode mass hmass u) = 64 * inverseScale mass hmass u ^ 2 := by
    apply (div_eq_iff hp.ne').mpr
    rw [mul_assoc, hs, mul_one]
  rw [← show (fun v => mode mass hmass v * inverseScale mass hmass v) = scaledMode mass hmass from rfl]
  convert (hasDerivAt_mode mass hmass u).mul (hasDerivAt_inverseScale mass hmass u) using 1
  rw [he]
  unfold scaledMode
  ring

public theorem scale_le_one (mass : ℝ) (hmass : -64 < mass) (hlower : -1 ≤ mass) (u : ℝ) :
    0 < inverseScale mass hmass u ∧ inverseScale mass hmass u ≤ 1 ∧ |scaledMode mass hmass u| ≤ 1 := by
  let m := mode mass hmass u
  let σ := inverseScale mass hmass u
  have hp := precision_pos hmass m
  have hσ : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have he : σ ^ 2 * precision mass m = 1 := inverseScale_sq mass hmass u
  have hprec : 1 ≤ precision mass m := by
    unfold precision
    linarith only [hlower, sq_nonneg m]
  have hσsq : σ ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hprec (sq_nonneg σ)
    rwa [mul_one, he] at this
  have hmσ : (m * σ) ^ 2 ≤ 1 := by
    have hmp : m ^ 2 ≤ precision mass m := by
      unfold precision
      linarith only [hlower, sq_nonneg m]
    have := mul_le_mul_of_nonneg_left hmp (sq_nonneg σ)
    rw [he] at this
    nlinarith only [this]
  exact ⟨hσ, by nlinarith only [hσsq, hσ], by
    change |m * σ| ≤ 1
    rw [← sq_abs (m * σ)] at hmσ
    nlinarith only [hmσ, abs_nonneg (m * σ)]⟩

public theorem centeredQuartic_lower {A B : ℝ} (hB : 0 ≤ B) (hAB : A ^ 2 ≤ 4 * B / 3)
    (z : ℝ) : z ^ 2 / 6 ≤ z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4 := by
  rcases hB.eq_or_lt with rfl | hB
  · have hA : A = 0 := by nlinarith only [hAB, sq_nonneg A]
    simp only [hA, zero_mul, add_zero]
    linarith only [sq_nonneg z]
  have hq : 0 ≤ 1 / 3 + A * z + B * z ^ 2 := by
    apply nonneg_of_mul_nonneg_right ?_ (show 0 < 4 * B by positivity)
    nlinarith only [sq_nonneg (2 * B * z + A), hAB]
  have h := mul_nonneg (sq_nonneg z) hq
  linarith only [show z ^ 2 * (1 / 3 + A * z + B * z ^ 2) =
    z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4 - z ^ 2 / 6 by ring, h]

/-- The stationary-point shift and rescaling of the site exponent, from lines 920–924. -/
public theorem centeredQuartic_identity (mass g y : ℝ) (hg : 0 < g) (hmass : -64 < mass) :
    let m := mode mass hmass (√g * y)
    let σ := (√(precision mass m))⁻¹
    let x := m / √g
    let V := fun s : ℝ => 32 * (s - y) ^ 2 + mass / 2 * s ^ 2 + g / 4 * s ^ 4
    let A := √g * m * σ ^ 3
    let B := g * σ ^ 4 / 4
    0 < σ ∧ 0 < B ∧ A ^ 2 ≤ 4 * B / 3 ∧
      ∀ z, V (x + σ * z) - V x = z ^ 2 / 2 + A * z ^ 3 + B * z ^ 4 := by
  intro m σ x V A B
  have hp := precision_pos hmass m
  have hσ : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hσp : σ ^ 2 * precision mass m = 1 := by
    change ((√(precision mass m))⁻¹) ^ 2 * precision mass m = 1
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hs : 0 < √g := Real.sqrt_pos.mpr hg
  have hgs := Real.sq_sqrt hg.le
  have hx2 : g * x ^ 2 = m ^ 2 := by
    change g * (m / √g) ^ 2 = _
    field_simp
    rw [hgs, mul_comm]
  have hx1 : g * x = √g * m := by
    change g * (m / √g) = _
    field_simp
    nth_rw 1 [← hgs]
    ring
  have hmx : √g * x = m := by
    change √g * (m / √g) = m
    field_simp
  have hm : (1 + mass / 64) * m + m ^ 3 / 64 = √g * y := mode_spec mass hmass _
  have hx : 64 * (x - y) + mass * x + g * x ^ 3 = 0 := by
    apply mul_left_cancel₀ (a := √g) hs.ne'
    calc
      _ = (64 + mass) * (√g * x) + (g * x ^ 2) * (√g * x) - 64 * (√g * y) := by ring
      _ = _ := by
        rw [hmx, hx2]
        linarith only [hm, show m ^ 2 * m = m ^ 3 by ring]
  refine ⟨hσ, by dsimp [B]; positivity, ?_, fun z => ?_⟩
  · have hq : 3 * m ^ 2 * σ ^ 2 ≤ 1 := by
      unfold precision at hσp
      nlinarith only [hσp, mul_nonneg (sq_nonneg σ) (show 0 ≤ 64 + mass by linarith)]
    have hb := mul_le_mul_of_nonneg_left hq (show 0 ≤ g * σ ^ 4 by positivity)
    dsimp only [A, B]
    rw [mul_pow, mul_pow, hgs]
    nlinarith only [hb]
  · have he : V (x + σ * z) - V x =
      (64 * (x - y) + mass * x + g * x ^ 3) * σ * z +
      σ ^ 2 * (64 + mass + 3 * (g * x ^ 2)) * z ^ 2 / 2 +
      (g * x) * σ ^ 3 * z ^ 3 + g * σ ^ 4 / 4 * z ^ 4 := by
      dsimp only [V]
      ring
    rw [he, hx2, hx1, hx]
    change 0 * σ * z + (σ ^ 2 * precision mass m) * z ^ 2 / 2 +
      (√g * m) * σ ^ 3 * z ^ 3 + B * z ^ 4 = _
    rw [hσp]
    dsimp only [A]
    ring

end Phi44.Proofs.Entry
