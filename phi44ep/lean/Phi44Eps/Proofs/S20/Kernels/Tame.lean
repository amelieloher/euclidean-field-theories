module

public import Phi44Eps.Defs.S20.Operators
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symbols whose derivatives cost powers of `Ξ`

The multipliers of Lemma 20.5 (`paper/phi44eps.tex`, line 8838) are functions of `u = -r_t²Δ` on the support of `f_t`, that is for `Ξ⁻³ ≤ u ≤ 2Ξ⁻¹`. `Tame g` says that `g ε Ξ` is smooth on
`(Ξ⁻⁴, 3)` and that there each derivative is at most `Ξ^C`, uniformly in `0 < ε ≤ 1/5` and `Ξ ≥ 2`. This class is closed under sums, products and compositions with bounded functions. It contains
`u⁻¹`, `u^{α/2}` and the function `F` of (e.crit.F): each satisfies a differential equation that expresses the derivative by the function itself (`tame_of_ode`), for `F` it is (e.crit.Fode).

`annular_multiplier`: the product of a tame function with the cutoff `f̂(Ξ²u)` is smooth on `ℝ`, vanishes for `u ≥ 2`, and its derivatives on `[0,2]` are at most `Ξ^C`.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace Phi44Eps.Proofs.LowerKernel

/-- The interval on which the symbols are controlled. -/
@[expose] def zone (Ξ : ℝ) : Set ℝ := Ioo ((Ξ ^ 4)⁻¹) 3

/-- The derivatives of order at most `n` are at most `Ξ^C` on the zone. -/
@[expose] def TameTo (n : ℕ) (g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ∀ u ∈ zone Ξ, ∀ i ≤ n, |iteratedDeriv i (g ε Ξ) u| ≤ Ξ ^ C

/-- Smooth on the zone. -/
@[expose] def SmoothOnZone (g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ∀ u ∈ zone Ξ, ContDiffAt ℝ ∞ (g ε Ξ) u

/-- Smooth on the zone, with derivatives of the size `Ξ^C`. -/
structure Tame (g : ℝ → ℝ → ℝ → ℝ) : Prop where
  smooth : SmoothOnZone g
  bound : ∀ n, TameTo n g

theorem isOpen_zone (Ξ : ℝ) : IsOpen (zone Ξ) := isOpen_Ioo

theorem zone_pos {Ξ u : ℝ} (hΞ : 2 ≤ Ξ) (hu : u ∈ zone Ξ) : 0 < u := lt_trans (by positivity) hu.1

/-- Constants are absorbed by the exponent. -/
theorem exists_le_rpow (K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Ξ : ℝ, 2 ≤ Ξ → K ≤ Ξ ^ C := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨n, Nat.cast_nonneg n, fun Ξ hΞ => hn.le.trans ?_⟩
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ zero_le_two hΞ n

theorem rpow_mono_exp {Ξ C C' : ℝ} (hΞ : 2 ≤ Ξ) (h : C ≤ C') : Ξ ^ C ≤ Ξ ^ C' := Real.rpow_le_rpow_of_exponent_le (by linarith) h

theorem one_le_rpow' {Ξ C : ℝ} (hΞ : 2 ≤ Ξ) (h : 0 ≤ C) : 1 ≤ Ξ ^ C := Real.one_le_rpow (by linarith) h

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

/-! ### Rules -/

private theorem TameTo.congr {n : ℕ} {g h : ℝ → ℝ → ℝ → ℝ} (hg : TameTo n g)
    (he : ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ∀ u ∈ zone Ξ, h ε Ξ u = g ε Ξ u) : TameTo n h := by
  obtain ⟨C, hC, hb⟩ := hg
  refine ⟨C, hC, fun ε Ξ hε hε1 hΞ u hu i hi => ?_⟩
  have hev : h ε Ξ =ᶠ[𝓝 u] g ε Ξ := by
    filter_upwards [(isOpen_zone Ξ).mem_nhds hu] with v hv
    exact he ε Ξ hε hε1 hΞ v hv
  rw [hev.iteratedDeriv_eq i]
  exact hb ε Ξ hε hε1 hΞ u hu i hi

theorem Tame.congr {g h : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (he : ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ∀ u ∈ zone Ξ, h ε Ξ u = g ε Ξ u) : Tame h := by
  refine ⟨fun ε Ξ hε hε1 hΞ u hu => ?_, fun n => (hg.bound n).congr he⟩
  refine (hg.smooth ε Ξ hε hε1 hΞ u hu).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_zone Ξ).mem_nhds hu] with v hv
  exact he ε Ξ hε hε1 hΞ v hv

private theorem TameTo.mul {n : ℕ} {g h : ℝ → ℝ → ℝ → ℝ} (sg : SmoothOnZone g) (sh : SmoothOnZone h) (hg : TameTo n g) (hh : TameTo n h) :
    TameTo n fun ε Ξ u => g ε Ξ u * h ε Ξ u := by
  obtain ⟨C, hC, hb⟩ := hg
  obtain ⟨C', hC', hb'⟩ := hh
  obtain ⟨K, hK, hK'⟩ := exists_le_rpow (2 ^ n)
  refine ⟨K + (C + C'), by positivity, fun ε Ξ hε hε1 hΞ u hu i hi => ?_⟩
  have hΞ0 : 0 < Ξ := by linarith
  change |iteratedDeriv i (g ε Ξ * h ε Ξ) u| ≤ _
  rw [iteratedDeriv_mul ((sg ε Ξ hε hε1 hΞ u hu).of_le (cast_le_infty i)) ((sh ε Ξ hε hε1 hΞ u hu).of_le (cast_le_infty i))]
  calc _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (Ξ ^ C * Ξ ^ C') := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul (hb ε Ξ hε hε1 hΞ u hu k (hk'.trans hi)) (hb' ε Ξ hε hε1 hΞ u hu _ ((Nat.sub_le i k).trans hi)) (abs_nonneg _) (by positivity)
    _ = 2 ^ i * (Ξ ^ C * Ξ ^ C') := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ Ξ ^ K * (Ξ ^ C * Ξ ^ C') := by
        gcongr
        exact (pow_le_pow_right₀ one_le_two hi).trans (hK' Ξ hΞ)
    _ = _ := by rw [Real.rpow_add hΞ0, Real.rpow_add hΞ0]

theorem Tame.mul {g h : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (hh : Tame h) : Tame fun ε Ξ u => g ε Ξ u * h ε Ξ u :=
  ⟨fun ε Ξ hε hε1 hΞ u hu => (hg.smooth ε Ξ hε hε1 hΞ u hu).mul (hh.smooth ε Ξ hε hε1 hΞ u hu), fun n => (hg.bound n).mul hg.smooth hh.smooth (hh.bound n)⟩

private theorem TameTo.sub {n : ℕ} {g h : ℝ → ℝ → ℝ → ℝ} (sg : SmoothOnZone g) (sh : SmoothOnZone h) (hg : TameTo n g) (hh : TameTo n h) :
    TameTo n fun ε Ξ u => g ε Ξ u - h ε Ξ u := by
  obtain ⟨C, hC, hb⟩ := hg
  obtain ⟨C', hC', hb'⟩ := hh
  refine ⟨1 + (C + C'), by positivity, fun ε Ξ hε hε1 hΞ u hu i hi => ?_⟩
  have hΞ0 : 0 < Ξ := by linarith
  change |iteratedDeriv i (g ε Ξ - h ε Ξ) u| ≤ _
  rw [iteratedDeriv_sub ((sg ε Ξ hε hε1 hΞ u hu).of_le (cast_le_infty i)) ((sh ε Ξ hε hε1 hΞ u hu).of_le (cast_le_infty i))]
  refine (abs_sub _ _).trans ((add_le_add (hb ε Ξ hε hε1 hΞ u hu i hi) (hb' ε Ξ hε hε1 hΞ u hu i hi)).trans ?_)
  have h1 : Ξ ^ C ≤ Ξ ^ (C + C') := rpow_mono_exp hΞ (by linarith)
  have h2 : Ξ ^ C' ≤ Ξ ^ (C + C') := rpow_mono_exp hΞ (by linarith)
  rw [Real.rpow_add hΞ0 1, Real.rpow_one]
  have h3 : 0 < Ξ ^ (C + C') := by positivity
  nlinarith

theorem Tame.sub {g h : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (hh : Tame h) : Tame fun ε Ξ u => g ε Ξ u - h ε Ξ u :=
  ⟨fun ε Ξ hε hε1 hΞ u hu => (hg.smooth ε Ξ hε hε1 hΞ u hu).sub (hh.smooth ε Ξ hε hε1 hΞ u hu), fun n => (hg.bound n).sub hg.smooth hh.smooth (hh.bound n)⟩

/-- Numbers that depend on `ε` and `Ξ`. -/
theorem tame_const {c : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → |c ε Ξ| ≤ Ξ ^ C) : Tame fun ε Ξ _ => c ε Ξ :=
  ⟨fun _ _ _ _ _ _ _ => contDiffAt_const, fun n => ⟨C, hC, fun ε Ξ hε hε1 hΞ u _ i _ => by
    rw [iteratedDeriv_const]
    split_ifs
    · exact h ε Ξ hε hε1 hΞ
    · rw [abs_zero]
      exact Real.rpow_nonneg (by linarith) _⟩⟩

theorem tame_one : Tame fun _ _ _ => 1 := tame_const le_rfl fun _ Ξ _ _ _ => by simp

theorem tame_id : Tame fun _ _ u => u := by
  obtain ⟨K, hK, hK'⟩ := exists_le_rpow 3
  refine ⟨fun _ _ _ _ _ _ _ => contDiffAt_id, fun n => ⟨K, hK, fun ε Ξ hε hε1 hΞ u hu i _ => ?_⟩⟩
  refine le_trans ?_ (hK' Ξ hΞ)
  have h : iteratedDeriv i (fun u : ℝ => u) u = if i = 0 then u else if i = 1 then 1 else 0 := iteratedDeriv_id
  rw [h]
  split_ifs
  · rw [abs_of_pos (zone_pos hΞ hu)]
    exact hu.2.le
  · norm_num
  · norm_num

/-- Compositions with a function whose derivatives are bounded on the values. -/
theorem Tame.comp {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ∀ u ∈ zone Ξ, |iteratedDeriv n h (g ε Ξ u)| ≤ Ξ ^ C) :
    Tame fun ε Ξ u => h (g ε Ξ u) := by
  refine ⟨fun ε Ξ hε hε1 hΞ u hu => hh.contDiffAt.comp u (hg.smooth ε Ξ hε hε1 hΞ u hu), fun n => ?_⟩
  choose C hC hb using hb
  obtain ⟨C', hC', hb'⟩ := hg.bound n
  obtain ⟨K, hK, hK'⟩ := exists_le_rpow (n.factorial : ℝ)
  set C₁ : ℝ := ∑ i ∈ Finset.range (n + 1), C i with hC₁
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun i _ => hC i
  refine ⟨K + C₁ + C' * n, by positivity, fun ε Ξ hε hε1 hΞ u hu i hi => ?_⟩
  have hΞ0 : 0 < Ξ := by linarith
  have hD : 1 ≤ Ξ ^ C' := one_le_rpow' hΞ hC'
  have hmain := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := h) (f := g ε Ξ) (n := i) (N := ∞) (s := zone Ξ) (t := univ) (x := u)
    (C := Ξ ^ C₁) (D := Ξ ^ C') hh.contDiffOn (fun v hv => (hg.smooth ε Ξ hε hε1 hΞ v hv).contDiffWithinAt) (cast_le_infty i) uniqueDiffOn_univ
    (isOpen_zone Ξ).uniqueDiffOn (mapsTo_univ _ _) hu (fun k hk => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (hb k ε Ξ hε hε1 hΞ u hu).trans (rpow_mono_exp hΞ ?_)
      exact Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_range.mpr (by omega))) fun k hk1 hk => by
    rw [iteratedFDerivWithin_of_isOpen k (isOpen_zone Ξ) hu, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hb' ε Ξ hε hε1 hΞ u hu k (hk.trans hi)).trans (le_self_pow₀ hD (by omega))
  rw [iteratedFDerivWithin_of_isOpen i (isOpen_zone Ξ) hu, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hmain
  refine hmain.trans ?_
  have hif : (i.factorial : ℝ) ≤ Ξ ^ K := (by exact_mod_cast Nat.factorial_le hi : (i.factorial : ℝ) ≤ n.factorial).trans (hK' Ξ hΞ)
  calc _ ≤ Ξ ^ K * Ξ ^ C₁ * (Ξ ^ C') ^ n := by
        gcongr
    _ = _ := by rw [Real.rpow_add hΞ0, Real.rpow_add hΞ0, Real.rpow_mul hΞ0.le, Real.rpow_natCast]

/-- The exponential of a tame function that is bounded from above. -/
theorem Tame.exp {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) {K : ℝ} (h : ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ∀ u ∈ zone Ξ, g ε Ξ u ≤ K) :
    Tame fun ε Ξ u => Real.exp (g ε Ξ u) := by
  obtain ⟨C, hC, hC'⟩ := exists_le_rpow (Real.exp K)
  refine hg.comp Real.contDiff_exp fun n => ⟨C, hC, fun ε Ξ hε hε1 hΞ u hu => ?_⟩
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_le_exp.mpr (h ε Ξ hε hε1 hΞ u hu)).trans (hC' Ξ hΞ)

/-- A function is tame if it is bounded and its derivative is an expression in the function itself. -/
private theorem tame_of_ode {g G : ℝ → ℝ → ℝ → ℝ} (hs : SmoothOnZone g) (h0 : TameTo 0 g)
    (hd : ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ∀ u ∈ zone Ξ, deriv (g ε Ξ) u = G ε Ξ u) (hG : ∀ n, TameTo n g → TameTo n G) : Tame g := by
  refine ⟨hs, fun n => ?_⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨C, hC, hb⟩ := h0
    obtain ⟨C', hC', hb'⟩ := (hG n ih).congr hd
    refine ⟨C + C', by positivity, fun ε Ξ hε hε1 hΞ u hu i hi => ?_⟩
    rcases i with _ | i
    · exact (hb ε Ξ hε hε1 hΞ u hu 0 le_rfl).trans (rpow_mono_exp hΞ (by linarith))
    · rw [iteratedDeriv_succ']
      exact (hb' ε Ξ hε hε1 hΞ u hu i (by omega)).trans (rpow_mono_exp hΞ (by linarith))

/-! ### The functions of the paper -/

theorem tame_inv : Tame fun _ _ u => u⁻¹ := by
  have hs : SmoothOnZone fun _ _ u => u⁻¹ := fun ε Ξ _ _ hΞ u hu => contDiffAt_inv ℝ (zone_pos hΞ hu).ne'
  refine tame_of_ode (G := fun _ _ u => (-1) * (u⁻¹ * u⁻¹)) hs ⟨4, by norm_num, fun ε Ξ hε hε1 hΞ u hu i hi => ?_⟩ (fun ε Ξ _ _ hΞ u hu => ?_) fun n h => ?_
  · obtain rfl : i = 0 := by omega
    have hu0 := zone_pos hΞ hu
    rw [iteratedDeriv_zero, abs_of_pos (inv_pos.mpr hu0), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    exact (inv_lt_of_inv_lt₀ (by positivity) hu.1).le
  · rw [deriv_inv]
    rw [sq, mul_inv]
    ring
  · exact TameTo.mul (fun _ _ _ _ _ _ _ => contDiffAt_const) (fun ε Ξ h1 h2 h3 u hu => (hs ε Ξ h1 h2 h3 u hu).mul (hs ε Ξ h1 h2 h3 u hu))
      ((tame_const (c := fun _ _ => -1) le_rfl fun _ Ξ _ _ _ => by simp).bound n) (h.mul hs hs h)

theorem Tame.pow {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (i : ℕ) : Tame fun ε Ξ u => g ε Ξ u ^ i := by
  induction i with
  | zero => simpa using tame_one
  | succ i ih => simpa only [pow_succ] using ih.mul hg

private theorem half_alpha {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) : 3 / 4 ≤ alphaExp ε / 2 ∧ alphaExp ε / 2 ≤ 4 / 5 :=
  Cutoff.half_alphaExp_bounds hε.le hε1

private theorem tame_half : Tame fun ε _ _ => alphaExp ε / 2 :=
  tame_const (c := fun ε _ => alphaExp ε / 2) le_rfl fun ε Ξ hε hε1 _ => by
    have h := half_alpha hε hε1
    rw [Real.rpow_zero, abs_of_pos (by linarith)]
    linarith

private theorem rpow_le_three {ε Ξ u : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) (hΞ : 2 ≤ Ξ) (hu : u ∈ zone Ξ) : u ^ (alphaExp ε / 2) ≤ 3 := by
  have h := half_alpha hε hε1
  have hu0 := zone_pos hΞ hu
  calc u ^ (alphaExp ε / 2) ≤ 3 ^ (alphaExp ε / 2) := Real.rpow_le_rpow hu0.le hu.2.le (by linarith)
    _ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 3 := Real.rpow_one 3

theorem tame_rpow : Tame fun ε _ u => u ^ (alphaExp ε / 2) := by
  have hs : SmoothOnZone fun ε _ u => u ^ (alphaExp ε / 2) := fun ε Ξ _ _ hΞ u hu => Real.contDiffAt_rpow_const_of_ne (zone_pos hΞ hu).ne'
  obtain ⟨K, hK, hK'⟩ := exists_le_rpow 3
  have hc := tame_half.mul tame_inv
  refine tame_of_ode (G := fun ε _ u => alphaExp ε / 2 * u⁻¹ * u ^ (alphaExp ε / 2)) hs ⟨K, hK, fun ε Ξ hε hε1 hΞ u hu i hi => ?_⟩
    (fun ε Ξ _ _ hΞ u hu => ?_) fun n h => (hc.bound n).mul hc.smooth hs h
  · obtain rfl : i = 0 := by omega
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.rpow_nonneg (zone_pos hΞ hu).le _)]
    exact (rpow_le_three hε hε1 hΞ hu).trans (hK' Ξ hΞ)
  · have hu0 := zone_pos hΞ hu
    rw [Real.deriv_rpow_const, Real.rpow_sub_one hu0.ne']
    ring

/-- `F(0) = 1/Γ(1-α/2)` is between absolute constants. -/
theorem exists_profile_zero_bounds : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 5 → cutoffProfile ε 0 ≤ K ∧ (cutoffProfile ε 0)⁻¹ ≤ K := by
  obtain ⟨m, hm, K, hK, h⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨m⁻¹ + K, by positivity, fun ε hε hε1 => ?_⟩
  have hβ := half_alpha hε hε1
  obtain ⟨h1, h2⟩ := h (1 - alphaExp ε / 2) ⟨by linarith, by linarith⟩
  have hm' : 0 < m⁻¹ := inv_pos.mpr hm
  rw [cutoffProfile_zero, inv_inv]
  exact ⟨(inv_anti₀ hm h1).trans (by linarith), by linarith⟩

theorem tame_profile_zero_inv : Tame fun ε _ _ => (cutoffProfile ε 0)⁻¹ := by
  obtain ⟨K, _, h⟩ := exists_profile_zero_bounds
  obtain ⟨C, hC, hC'⟩ := exists_le_rpow K
  refine tame_const (c := fun ε _ => (cutoffProfile ε 0)⁻¹) hC fun ε Ξ hε hε1 hΞ => ?_
  rw [abs_of_pos (inv_pos.mpr (Cutoff.cutoffProfile_zero_pos hε.le hε1))]
  exact (h ε hε hε1).2.trans (hC' Ξ hΞ)

/-- `F` is tame, by (e.crit.Fode). -/
theorem tame_profile : Tame fun ε _ u => cutoffProfile ε u := by
  obtain ⟨_, hF⟩ := cutoffProfileEquation
  have hs : SmoothOnZone fun ε _ u => cutoffProfile ε u := fun ε Ξ hε hε1 _ u _ => (hF ε hε.le hε1).1.contDiffAt
  obtain ⟨K, hK0, hK⟩ := exists_profile_zero_bounds
  obtain ⟨C, hC, hC'⟩ := exists_le_rpow (3 + K)
  obtain ⟨C₂, hC₂, hC₂'⟩ := exists_le_rpow K
  have h1 := tame_half.mul tame_inv
  have hF0 : Tame fun ε _ _ => cutoffProfile ε 0 := tame_const (c := fun ε _ => cutoffProfile ε 0) hC₂ fun ε Ξ hε hε1 hΞ => by
    rw [abs_of_pos (Cutoff.cutoffProfile_zero_pos hε.le hε1)]
    exact (hK ε hε hε1).1.trans (hC₂' Ξ hΞ)
  have he : Tame fun _ _ u => Real.exp ((-1) * u) :=
    ((tame_const (c := fun _ _ => -1) le_rfl fun _ Ξ _ _ _ => by simp).mul tame_id).exp (K := 0) fun ε Ξ _ _ hΞ u hu => by linarith [zone_pos hΞ hu]
  have h2 := h1.mul (hF0.mul he)
  refine tame_of_ode (G := fun ε _ u => alphaExp ε / 2 * u⁻¹ * cutoffProfile ε u - alphaExp ε / 2 * u⁻¹ * (cutoffProfile ε 0 * Real.exp ((-1) * u))) hs
    ⟨C, hC, fun ε Ξ hε hε1 hΞ u hu i hi => ?_⟩ (fun ε Ξ hε hε1 hΞ u hu => ?_) fun n h =>
      TameTo.sub (fun ε Ξ a b c u hu => (h1.smooth ε Ξ a b c u hu).mul (hs ε Ξ a b c u hu)) h2.smooth ((h1.bound n).mul h1.smooth hs h) (h2.bound n)
  · obtain rfl : i = 0 := by omega
    have hu0 := zone_pos hΞ hu
    have h3 := Cutoff.symbol_eq hε.le hε1 one_pos hu0.le
    rw [Real.one_rpow, one_mul, one_pow, one_mul] at h3
    have h4 := Cutoff.cutMultiplier_le hε.le hε1 one_pos hu0.le
    have h5 := Cutoff.cutMultiplier_nonneg hε.le hε1 one_pos u
    have h6 : cutMass ε 1 = cutoffProfile ε 0 := by rw [cutMass_eq_mul_cutoffProfile, Real.one_rpow, one_mul]
    have h7 := Real.rpow_nonneg hu0.le (alphaExp ε / 2)
    rw [iteratedDeriv_zero]
    change |cutoffProfile ε u| ≤ _
    rw [← h3, abs_of_nonneg (by linarith)]
    refine le_trans ?_ (hC' Ξ hΞ)
    linarith [rpow_le_three hε hε1 hΞ hu, (hK ε hε hε1).1]
  · have hu0 := zone_pos hΞ hu
    have h3 := (hF ε hε.le hε1).2.2.2.2.2.1 u
    rw [neg_one_mul]
    field_simp
    linarith

/-! ### The cutoff -/

private theorem contDiff_bump : ContDiff ℝ ∞ bump := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem bump_bounds (n : ℕ) : ∃ K : ℝ, ∀ x, |iteratedDeriv n bump x| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn (contDiff_bump.continuous_iteratedDeriv n (cast_le_infty n)).continuousOn
  refine ⟨max K 1, fun x => ?_⟩
  rcases lt_or_ge x 1 with h | h
  · have hev : bump =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact bump_of_le_one (le_of_lt hy)
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const]
    split_ifs <;> simp
  · rcases le_or_gt x 2 with h' | h'
    · exact (hK x ⟨h, h'⟩).trans (le_max_left _ _)
    · have hev : bump =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds h'] with y hy
        exact bump_of_two_le (le_of_lt hy)
      rw [hev.iteratedDeriv_eq n, iteratedDeriv_const]
      split_ifs <;> simp

private theorem Tame.bump {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) : Tame fun ε Ξ u => Phi44Eps.bump (g ε Ξ u) :=
  hg.comp contDiff_bump fun n => by
    obtain ⟨K, hK⟩ := bump_bounds n
    obtain ⟨C, hC, hC'⟩ := exists_le_rpow K
    exact ⟨C, hC, fun ε Ξ _ _ hΞ u _ => (hK _).trans (hC' Ξ hΞ)⟩

private theorem tame_Xi_pow (k : ℕ) : Tame fun _ Ξ _ => Ξ ^ k :=
  tame_const (c := fun _ Ξ => Ξ ^ k) (C := k) (Nat.cast_nonneg k) fun ε Ξ _ _ hΞ => by
    rw [Real.rpow_natCast, abs_of_nonneg (by positivity)]

/-- The symbol of `f_t` as a function of `u = -r_t²Δ`. -/
@[expose] noncomputable def cutSym (ε Ξ u : ℝ) : ℝ := cubicProfile ε Ξ (Ξ ^ 2 * u)

theorem tame_cutSym : Tame cutSym := by
  have h1 : Tame fun ε Ξ _ => -(Ξ ^ 2) ^ (alphaExp ε / 2) := tame_const (c := fun ε Ξ => -(Ξ ^ 2) ^ (alphaExp ε / 2)) (C := 2) (by norm_num) fun ε Ξ hε hε1 hΞ => by
    have hβ := half_alpha hε hε1
    have h2 : 1 ≤ Ξ ^ 2 := one_le_pow₀ (by linarith)
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le h2 (by linarith)).trans_eq (Real.rpow_one _)
  have h2 := (h1.mul tame_rpow).exp (K := 0) fun ε Ξ _ _ hΞ u hu => by
    have h3 : 0 ≤ (Ξ ^ 2) ^ (alphaExp ε / 2) := Real.rpow_nonneg (by positivity) _
    have h4 : 0 ≤ u ^ (alphaExp ε / 2) := Real.rpow_nonneg (zone_pos hΞ hu).le _
    nlinarith [mul_nonneg h3 h4]
  have h3 := (h2.mul (tame_one.sub ((tame_Xi_pow 3).mul tame_id).bump)).mul ((tame_Xi_pow 1).mul tame_id).bump
  refine h3.congr fun ε Ξ _ _ hΞ u hu => ?_
  have hu0 := zone_pos hΞ hu
  have hΞ0 : 0 < Ξ := by linarith
  have h4 : Ξ * (Ξ ^ 2 * u) = Ξ ^ 3 * u := by ring
  have h5 : Ξ ^ 2 * u / Ξ = Ξ ^ 1 * u := by field_simp
  rw [cutSym, cubicProfile, Real.mul_rpow (by positivity) hu0.le, neg_mul, h4, h5]

theorem cutSym_eq_zero_of_ge {ε Ξ u : ℝ} (hΞ : 2 ≤ Ξ) (hu : 1 ≤ u) : cutSym ε Ξ u = 0 := by
  have hΞ0 : 0 < Ξ := by linarith
  have h : bump (Ξ ^ 2 * u / Ξ) = 0 := bump_of_two_le (by
    rw [show Ξ ^ 2 * u / Ξ = Ξ * u by field_simp]
    nlinarith)
  rw [cutSym, cubicProfile, h, mul_zero]

theorem cutSym_eq_zero_of_le {ε Ξ u : ℝ} (hu : Ξ ^ 3 * u ≤ 1) : cutSym ε Ξ u = 0 := by
  have h : bump (Ξ * (Ξ ^ 2 * u)) = 1 := bump_of_le_one (le_of_eq_of_le (by ring) hu)
  rw [cutSym, cubicProfile, h, sub_self, mul_zero, zero_mul]

/-- **Annular multipliers.** The product of the cutoff with a tame function is smooth on `ℝ`, and its derivatives on `[0,2]` are at most `Ξ^C`. -/
theorem annular_multiplier {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) :
    (∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ContDiff ℝ ∞ fun u => cutSym ε Ξ u * g ε Ξ u) ∧
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε Ξ : ℝ, 0 < ε → ε ≤ 1 / 5 → 2 ≤ Ξ → ∀ i ≤ n, ∀ u ∈ Icc (0 : ℝ) 2,
      |iteratedDeriv i (fun u => cutSym ε Ξ u * g ε Ξ u) u| ≤ Ξ ^ C := by
  have hS := tame_cutSym.mul hg
  have hlow {ε Ξ u : ℝ} (hΞ : 2 ≤ Ξ) (hu : u ≤ (Ξ ^ 4)⁻¹) : (fun u => cutSym ε Ξ u * g ε Ξ u) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    have hΞ0 : 0 < Ξ := by linarith
    have h : u < (Ξ ^ 3)⁻¹ := hu.trans_lt (inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by linarith) (by norm_num)))
    filter_upwards [gt_mem_nhds h] with v hv
    have hv' : Ξ ^ 3 * v ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hv) (by positivity : 0 ≤ Ξ ^ 3)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    rw [cutSym_eq_zero_of_le hv', zero_mul]
  refine ⟨fun ε Ξ hε hε1 hΞ => contDiff_iff_contDiffAt.mpr fun u => ?_, fun n => ?_⟩
  · rcases le_or_gt u ((Ξ ^ 4)⁻¹) with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (hlow hΞ h)
    · rcases lt_or_ge u 3 with h' | h'
      · exact hS.smooth ε Ξ hε hε1 hΞ u ⟨h, h'⟩
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (by linarith : 1 < u)] with v hv
        rw [cutSym_eq_zero_of_ge hΞ (le_of_lt hv), zero_mul]
  · obtain ⟨C, hC, hb⟩ := hS.bound n
    refine ⟨C, hC, fun ε Ξ hε hε1 hΞ i hi u hu => ?_⟩
    rcases le_or_gt u ((Ξ ^ 4)⁻¹) with h | h
    · rw [(hlow hΞ h).iteratedDeriv_eq i, iteratedDeriv_fun_const_zero, abs_zero]
      exact Real.rpow_nonneg (by linarith) _
    · exact hb ε Ξ hε hε1 hΞ u ⟨h, by linarith [hu.2]⟩ i hi

end Phi44Eps.Proofs.LowerKernel
