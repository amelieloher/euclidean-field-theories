module

public import SigmaModel.Statements.Stiff.ClockSteps
import SigmaModel.Proofs.Bg.Lattice.Sums.PowerSum
import SigmaModel.Proofs.Drift.Phi.Increment
import SigmaModel.Proofs.Stiff.ClockExit.Logarithm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CompactClockExit, P2:L3034–3058

The stopped prefix includes the first potentially exiting output. The logarithmic
increment uses the reciprocal cancellation of L2646–2651. Summation, rounding
and secant bounds give the clock estimates with constants fixed before the schedule.
-/

public section

open Real
open SigmaModel.Compact
open scoped BigOperators

namespace SigmaModel.CompactClockExit

private structure Prefix (γ C ρ H : ℝ) (b : ℕ → ℝ) (k : ℕ) : Prop where
  input_ge : ∀ i < k, H ≤ b i
  increment : ∀ i < k,
    |b (i + 1) - b i + γ + γ / (2 * π * b i)| ≤ C * (ρ ^ i + b i ^ (-(3 / 2 : ℝ)))

private noncomputable def incrementBound (γ C : ℝ) : ℝ := γ + γ / (2 * π) + 2 * C

private theorem power_le_reciprocal {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(3 / 2 : ℝ)) ≤ 1 / x := by
  simpa only [Real.rpow_neg_one, one_div] using
    Real.rpow_le_rpow_of_exponent_le hx (show -(3 / 2 : ℝ) ≤ -1 by norm_num)

private theorem step_size {γ C ρ H : ℝ} {b : ℕ → ℝ} {k i : ℕ}
    (P : Prefix γ C ρ H b k) (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hH : 1 ≤ H) (hi : i < k) :
    |b (i + 1) - b i| ≤ incrementBound γ C := by
  have hx := hH.trans (P.input_ge i hi)
  have hr : ρ ^ i + b i ^ (-(3 / 2 : ℝ)) ≤ 2 := by
    have hp := (power_le_reciprocal hx).trans (by simpa using div_le_self zero_le_one hx)
    linarith only [pow_le_one₀ hρ hρ' (n := i), hp]
  have hd : γ / (2 * π * b i) ≤ γ / (2 * π) := by
    rw [← div_div]
    exact div_le_self (by positivity) hx
  have hs := P.increment i hi
  have hpos : 0 ≤ γ + γ / (2 * π * b i) :=
    add_nonneg hγ (div_nonneg hγ (mul_nonneg (by positivity) (zero_le_one.trans hx)))
  calc
    _ = |(b (i + 1) - b i + γ + γ / (2 * π * b i)) - (γ + γ / (2 * π * b i))| := by
      congr 1
      ring
    _ ≤ |b (i + 1) - b i + γ + γ / (2 * π * b i)| + |γ + γ / (2 * π * b i)| :=
      abs_sub _ _
    _ ≤ incrementBound γ C := by
      rw [abs_of_nonneg hpos]
      unfold incrementBound
      linarith only [hs, mul_le_mul_of_nonneg_left hr hC, hd]

private theorem prefix_output_ge {γ C ρ H β : ℝ} {b : ℕ → ℝ} {k : ℕ}
    (P : Prefix γ C ρ H b k) (hb₀ : b 0 = β) (hβ : H ≤ β)
    (hH : 1 ≤ H) (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    ∀ i ≤ k, H - incrementBound γ C ≤ b i := by
  intro i hi
  cases i with
  | zero =>
    rw [hb₀]
    exact (sub_le_self _ (by unfold incrementBound; positivity)).trans hβ
  | succ i =>
    have hi' : i < k := by omega
    have hs := (abs_le.mp (step_size P hγ hC hρ hρ' hH hi')).1
    linarith only [P.input_ge i hi', hs]

private theorem geometric_sum_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, ρ ^ i) ≤ (1 - ρ)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hρ hρ']
  exact (summable_geometric_of_lt_one hρ hρ').sum_le_tsum _ fun i _ => pow_nonneg hρ i

private theorem backward_spacing {γ C ρ H : ℝ} {b : ℕ → ℝ} {k : ℕ}
    (P : Prefix γ C ρ H b k) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH : 1 ≤ H) (hHγ : 2 * C / γ ≤ H) :
    ∀ l ≤ k, b k + γ * (k - l : ℕ) / 2 - C * (1 - ρ)⁻¹ ≤ b l := by
  have hstep (i : ℕ) (hi : i < k) : b (i + 1) + γ / 2 - C * ρ ^ i ≤ b i := by
    have hx := P.input_ge i hi
    have hx₀ := zero_lt_one.trans_le (hH.trans hx)
    have hprod := (div_le_iff₀ hγ).mp (hHγ.trans hx)
    have hsmall : C * b i ^ (-(3 / 2 : ℝ)) ≤ γ / 2 := by
      refine (mul_le_mul_of_nonneg_left (power_le_reciprocal (hH.trans hx)) hC).trans ?_
      rw [mul_one_div, div_le_iff₀ hx₀]
      linarith only [hprod, show b i * γ = 2 * (γ / 2 * b i) by ring]
    have hr := (abs_le.mp (P.increment i hi)).2
    have hn : 0 ≤ γ / (2 * π * b i) := by positivity
    linarith only [hr, hsmall, hn,
      show C * (ρ ^ i + b i ^ (-(3 / 2 : ℝ))) =
        C * ρ ^ i + C * b i ^ (-(3 / 2 : ℝ)) by ring]
  intro l hl
  have ht : b k + γ * (k - l : ℕ) / 2 - C * (∑ i ∈ Finset.Ico l k, ρ ^ i) ≤ b l := by
    refine Nat.decreasingInduction
      (motive := fun l _ =>
        b k + γ * (k - l : ℕ) / 2 - C * (∑ i ∈ Finset.Ico l k, ρ ^ i) ≤ b l) ?_ ?_ hl
    · intro i hi ih
      rw [Finset.sum_eq_sum_Ico_succ_bot hi,
        show k - i = (k - (i + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]
      linarith only [ih, hstep i hi,
        show γ * ((k - (i + 1) : ℕ) + (1 : ℝ)) / 2 =
          γ * (k - (i + 1) : ℕ) / 2 + γ / 2 by ring,
        mul_add C (ρ ^ i) (∑ j ∈ Finset.Ico (i + 1) k, ρ ^ j)]
    · simp
  have hsum : (∑ i ∈ Finset.Ico l k, ρ ^ i) ≤ (1 - ρ)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
      (fun i _ _ => pow_nonneg hρ i)).trans (geometric_sum_le hρ hρ' k)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hsum hC) _).trans ht

private theorem power_sum_le {γ A : ℝ} {b : ℕ → ℝ} {k : ℕ} (hγ : 0 < γ)
    (hk : 1 + A ≤ b k) (hspace : ∀ l ≤ k, b k + γ * (k - l : ℕ) / 2 - A ≤ b l) :
    (∑ i ∈ Finset.range k, b i ^ (-(3 / 2 : ℝ))) ≤ 1 + 4 / γ := by
  let rev := fun j : ℕ => b (k - 1 - j)
  have hrev (j : ℕ) (hj : j < k) : 1 + γ / 2 * j ≤ rev j := by
    have hidx : k - (k - 1 - j) = j + 1 := by omega
    have hs := hspace (k - 1 - j) (by omega)
    rw [hidx, Nat.cast_add, Nat.cast_one] at hs
    dsimp [rev]
    linarith only [hs, hk, hγ, show γ * ((j : ℝ) + 1) / 2 = γ / 2 * j + γ / 2 by ring]
  have hs := Bg.PowerSumComparison.proof (3 / 2) 1 (γ / 2) (by norm_num) zero_lt_one
    (by positivity) k rev hrev
  rw [← Finset.sum_range_reflect (fun i => b i ^ (-(3 / 2 : ℝ))) k]
  simp only [Real.one_rpow] at hs
  exact hs.trans_eq (by ring)

private theorem clock_increment {n L : ℕ} {C B r x y : ℝ}
    (hd : 0 < (n : ℝ) - 2) (hγ : 0 ≤ stiffGamma n L)
    (hr : 0 ≤ r) (hx : 1 ≤ x) (hhalf : x / 2 ≤ y)
    (hstep : |y - x| ≤ B)
    (herror : |y - x + stiffGamma n L + stiffGamma n L / (2 * π * x)| ≤
      C * (r + x ^ (-(3 / 2 : ℝ)))) :
    |logLength n y - logLength n x + log L| ≤
      ((2 * π * C + stiffGamma n L / (2 * π) + 2 * B ^ 2) / ((n : ℝ) - 2)) *
        (r + x ^ (-(3 / 2 : ℝ))) := by
  let q := 2 * π
  let γ := stiffGamma n L
  let e := y - x + γ + γ / (q * x)
  let u := log y - log x - (y - x) / x
  let w := r + x ^ (-(3 / 2 : ℝ))
  have hq : 0 < q := by dsimp [q]; positivity
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ : 0 < y := by linarith
  have hw : 1 / x ^ 2 ≤ w := by
    have hp := Real.rpow_le_rpow_of_exponent_le hx (show (-2 : ℝ) ≤ -(3 / 2) by norm_num)
    rw [Real.rpow_neg hx₀.le, Real.rpow_ofNat] at hp
    exact (by simpa only [one_div] using hp : 1 / x ^ 2 ≤ x ^ (-(3 / 2 : ℝ))).trans
      (le_add_of_nonneg_left hr)
  have hu : |u| ≤ (2 * B ^ 2) * w := by
    have hs : (y - x) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (y - x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hstep _
    calc
      _ ≤ (y - x) ^ 2 / (x * y) := log_tangent_error hx₀ hy₀
      _ ≤ B ^ 2 / (x * y) := div_le_div_of_nonneg_right hs (by positivity)
      _ ≤ B ^ 2 / (x * (x / 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hhalf hx₀.le)
      _ = (2 * B ^ 2) * (1 / x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have hcoef : |q - 1 / x| ≤ q := by
    have hinv : 1 / x ≤ 1 := by simpa using div_le_self zero_le_one hx
    have hqp : 1 ≤ q := by dsimp [q]; linarith [pi_gt_three]
    rw [abs_of_nonneg (sub_nonneg.mpr (hinv.trans hqp))]
    exact sub_le_self _ (by positivity)
  have he : |(q - 1 / x) * e| ≤ q * C * w := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hcoef herror (abs_nonneg _) hq.le
  have hg : |γ / q * (1 / x ^ 2)| ≤ (γ / q) * w := by
    rw [abs_of_nonneg (by dsimp [γ]; positivity)]
    exact mul_le_mul_of_nonneg_left hw (div_nonneg hγ hq.le)
  have hid : logLength n y - logLength n x + log L =
      ((q - 1 / x) * e + γ / q * (1 / x ^ 2) - u) / ((n : ℝ) - 2) := by
    dsimp [logLength, q, e, γ, stiffGamma, u]
    field_simp [hd.ne', hx₀.ne', pi_ne_zero]
    ring
  rw [hid, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  change _ ≤ (q * C + γ / q + 2 * B ^ 2) / ((n : ℝ) - 2) * w * ((n : ℝ) - 2)
  have hcancel : ((q * C + γ / q + 2 * B ^ 2) / ((n : ℝ) - 2)) * w * ((n : ℝ) - 2) =
      (q * C + γ / q + 2 * B ^ 2) * w := by field_simp
  rw [hcancel]
  calc
    _ ≤ |(q - 1 / x) * e| + |γ / q * (1 / x ^ 2)| + |u| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [add_mul, add_mul]
      linarith only [he, hg, hu]

private theorem prefix_clock_error {Φ : ℝ → ℝ} {b : ℕ → ℝ} {β ℓ C₁ : ℝ} {k : ℕ}
    (hb : b 0 = β)
    (herror : (∑ i ∈ Finset.range k, |Φ (b (i + 1)) - Φ (b i) + ℓ|) ≤ C₁) :
    ∀ i ≤ k, |Φ (b i) - Φ β + i * ℓ| ≤ C₁ := by
  intro i hi
  let f := fun j : ℕ => -(Φ (b j) + j * ℓ)
  have hf (j : ℕ) : f j - f (j + 1) = Φ (b (j + 1)) - Φ (b j) + ℓ := by
    dsimp [f]
    push_cast
    ring
  have he : Φ (b i) - Φ β + i * ℓ = ∑ j ∈ Finset.range i, (f j - f (j + 1)) := by
    rw [Finset.sum_range_sub']
    simp [f, hb]
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [hf]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
    (fun _ _ _ => abs_nonneg _)).trans herror

private theorem rounded_clock_bounds (s : Schedule) {i : ℕ} {x A : ℝ}
    (hlog : 0 < log (s.L : ℝ)) (hgap : 0 ≤ logLength s.n s.β - logLength s.n s.H - s.D₀)
    (hi : i ≤ s.J) (hclock : |logLength s.n x - logLength s.n s.β + i * log s.L| ≤ A) :
    s.D₀ - A + (s.J - i : ℕ) * log s.L ≤ logLength s.n x - logLength s.n s.H ∧
      logLength s.n x - logLength s.n s.H ≤
        s.D₀ + A + log s.L + (s.J - i : ℕ) * log s.L := by
  let z := (logLength s.n s.β - logLength s.n s.H - s.D₀) / log s.L
  have hlo := (le_div_iff₀ hlog).mp (Nat.floor_le (div_nonneg hgap hlog.le))
  have hup := (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one z)
  change (s.J : ℝ) * log s.L ≤ _ at hlo
  change _ < ((s.J : ℝ) + 1) * log s.L at hup
  obtain ⟨h₁, h₂⟩ := abs_le.mp hclock
  rw [Nat.cast_sub hi]
  constructor <;> linarith only [hlo, hup, h₁, h₂]

private theorem upper_comparison {n : ℕ} {H x m ℓ A : ℝ}
    (hd : 0 < (n : ℝ) - 2) (hH : 1 ≤ H)
    (hm : 0 ≤ m) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (hclock : logLength n x - logLength n H ≤ H + A + ℓ + m * ℓ) :
    x ≤ (1 + ((n : ℝ) - 2) * (1 + A + ℓ)) * (H + m) := by
  have hHm : H ≤ H + m := le_add_of_nonneg_right hm
  have hbound : H + A + ℓ + m * ℓ ≤ (1 + A + ℓ) * (H + m) := by
    have hsum := mul_nonneg (add_nonneg hA hℓ) (sub_nonneg.mpr hH)
    have hmul := mul_nonneg (add_nonneg zero_le_one hA) hm
    nlinarith only [hsum, hmul]
  by_cases hHx : H ≤ x
  · have hs := (logLength_slopes hd.ne' hH hHx).1
    have hdiff := mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three])
      (sub_nonneg.mpr hHx)
    have hu := mul_le_mul_of_nonneg_left (hclock.trans hbound) hd.le
    nlinarith only [hs, hdiff, hu, hHm]
  · calc
      x ≤ H + m := (le_of_not_ge hHx).trans hHm
      _ ≤ _ := le_mul_of_one_le_left (zero_le_one.trans (hH.trans hHm))
        (le_add_of_nonneg_right (by positivity))

private theorem lower_comparison {n : ℕ} {H x m ℓ : ℝ}
    (hn : 3 ≤ n) (hH : 1 ≤ H) (hx : 1 ≤ x) (hm : 0 ≤ m) (hℓ : 0 < ℓ)
    (hclock : m * ℓ ≤ logLength n x - logLength n H) :
    H ≤ x ∧ (H + m) / (1 + 2 * π / (((n : ℝ) - 2) * ℓ)) ≤ x := by
  have hd := DriftPhi.denominator_pos hn
  have hπ : 0 < 2 * π := by positivity
  have hπ₁ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have hbranch : (2 * π)⁻¹ ≤ (1 : ℝ) := by
    simpa only [one_div] using div_le_self zero_le_one hπ₁
  have hHx : H ≤ x := ((logLength_strictMonoOn hn).le_iff_le
    (hbranch.trans hH) (hbranch.trans hx)).mp
      (sub_nonneg.mp ((mul_nonneg hm hℓ.le).trans hclock))
  have hs := (logLength_slopes hd.ne' hH hHx).2
  have hden : 0 < ((n : ℝ) - 2) * ℓ := mul_pos hd hℓ
  have hm' : m ≤ (2 * π / (((n : ℝ) - 2) * ℓ)) * x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hclock hd.le,
      mul_nonneg hπ.le (zero_le_one.trans hH)]
  refine ⟨hHx, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_add, mul_one, mul_comm x]
  linarith only [hHx, hm']

theorem proof : CompactClockExit.Stmt := by
  intro n L hn hL C ρ hC hρ hρ'
  let d := (n : ℝ) - 2
  let ℓ := log (L : ℝ)
  let γ := stiffGamma n L
  let B := incrementBound γ C
  let A := C * (1 - ρ)⁻¹
  let K := (2 * π * C + γ / (2 * π) + 2 * B ^ 2) / d
  let C₁ := K * ((1 - ρ)⁻¹ + (1 + 4 / γ))
  let U := 1 + d * (1 + C₁ + ℓ)
  let V := 1 + 2 * π / (d * ℓ)
  let T := d * (2 * C₁ + 2 + ℓ)
  let C' := U + V + T + A
  let H₀ := max (C₁ + 2) (2 * B + A + 2 + 2 * C / γ)
  have hd : 0 < d := DriftPhi.denominator_pos hn
  have hℓ : 0 < ℓ := log_pos (by exact_mod_cast (show 1 < L by omega))
  have hγ : 0 < γ := by change 0 < d * ℓ / (2 * π); positivity
  have hB : 0 < B := by dsimp only [B, incrementBound]; positivity
  have hρinv : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (sub_pos.mpr hρ')
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  have hC' : 0 < C' := by dsimp only [C']; positivity
  have hUC : U ≤ C' := by dsimp only [C']; linarith
  have hVC : V ≤ C' := by dsimp only [C']; linarith
  have hTC : T ≤ C' := by dsimp only [C']; linarith
  have hAC : A ≤ C' := by dsimp only [C']; linarith
  have hleft : C₁ + 2 ≤ H₀ := le_max_left _ _
  refine ⟨C₁, C', hC₁, hC', H₀, by linarith only [hC₁, hleft], hleft, ?_⟩
  intro s hsn hsL hsH _ hD hs bZ hbZ k hk hinput hinc
  obtain ⟨_, _, _, _, hH, hβ, _, hgap, _, _⟩ := hs
  let b := fun i : ℕ => bZ (i : ℤ)
  have hb : b 0 = s.β := hbZ
  have P : Prefix γ C ρ s.H b k := ⟨hinput, hinc⟩
  have hthreshold : 2 * B + A + 2 + 2 * C / γ ≤ s.H := (le_max_right _ _).trans hsH
  have hrecip : 0 ≤ 2 * C / γ := by positivity
  have hbig : 2 * B ≤ s.H := by linarith only [hthreshold, hA, hrecip]
  have hspace := backward_spacing P hγ hC.le hρ.le hρ' hH
    (show 2 * C / γ ≤ s.H by linarith only [hthreshold, hB, hA])
  have houtput := prefix_output_ge P hb hβ hH hγ.le hC.le hρ.le hρ'.le
  have hterminal : 1 + A ≤ b k := by linarith only [houtput k le_rfl, hthreshold, hB, hrecip]
  have hb₁ (i : ℕ) (hi : i ≤ k) : 1 ≤ b i := by
    linarith only [houtput i hi, hthreshold, hB, hA, hrecip]
  have hpow := power_sum_le hγ hterminal hspace
  have hstep (i : ℕ) (hi : i < k) :
      |logLength n (b (i + 1)) - logLength n (b i) + ℓ| ≤
        K * (ρ ^ i + b i ^ (-(3 / 2 : ℝ))) := by
    have hBstep := step_size P hγ.le hC.le hρ.le hρ'.le hH hi
    have hhalf : b i / 2 ≤ b (i + 1) := by
      linarith only [(abs_le.mp hBstep).1, P.input_ge i hi, hbig]
    exact clock_increment hd hγ.le (pow_nonneg hρ.le _) (hb₁ i hi.le) hhalf
      hBstep (P.increment i hi)
  have hsum : (∑ i ∈ Finset.range k, |logLength n (b (i + 1)) - logLength n (b i) + ℓ|) ≤
      C₁ := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, K * (ρ ^ i + b i ^ (-(3 / 2 : ℝ))) :=
        Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)
      _ ≤ C₁ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (geometric_sum_le hρ.le hρ' k) hpow) hK.le
  have hclock := prefix_clock_error hb hsum
  have hround (i : ℕ) (hi : i ≤ k) :
      s.D₀ - C₁ + (s.J - i : ℕ) * ℓ ≤ logLength n (b i) - logLength n s.H ∧
        logLength n (b i) - logLength n s.H ≤ s.D₀ + C₁ + ℓ + (s.J - i : ℕ) * ℓ := by
    have hh := rounded_clock_bounds s (i := i) (x := b i) (A := C₁)
      (by simpa only [hsL] using hℓ) hgap (hi.trans hk)
      (by simpa only [hsn, hsL] using hclock i hi)
    simpa only [hsn, hsL] using hh
  have hupper (i : ℕ) (hi : i ≤ k) : b i ≤ C' * (s.H + (s.J - i : ℕ)) := by
    have hm : 0 ≤ ((s.J - i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hu := upper_comparison hd hH hm hℓ.le hC₁.le
      (show logLength n (b i) - logLength n s.H ≤ s.H + C₁ + ℓ + (s.J - i : ℕ) * ℓ
        by linarith only [(hround i hi).2, hD])
    exact hu.trans (mul_le_mul_of_nonneg_right hUC (add_nonneg (by linarith) hm))
  have hlower (hDmin : C₁ + 2 ≤ s.D₀) (i : ℕ) (hi : i ≤ k) :
      s.H ≤ b i ∧ (s.H + (s.J - i : ℕ)) / C' ≤ b i := by
    have hm : 0 ≤ ((s.J - i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hl := lower_comparison hn hH (hb₁ i hi) hm hℓ
      (show (s.J - i : ℕ) * ℓ ≤ logLength n (b i) - logLength n s.H
        by linarith only [(hround i hi).1, hDmin])
    exact ⟨hl.1, (div_le_div_of_nonneg_left (add_nonneg (by linarith) hm) hV hVC).trans hl.2⟩
  refine ⟨hb₁, hsum, hclock, hupper, ?_, hlower, ?_⟩
  · intro l hl
    exact (sub_le_sub_left hAC _).trans (hspace l hl)
  · intro hkJ hDmin
    have hHk := (hlower (le_of_eq hDmin.symm) k le_rfl).1
    have hslope := (logLength_slopes hd.ne' hH hHk).1
    have hlog : logLength n (b k) - logLength n s.H ≤ 2 * C₁ + 2 + ℓ := by
      have hh := (hround k le_rfl).2
      rw [← hkJ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, hDmin] at hh
      linarith only [hh]
    have hdiff := mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three])
      (sub_nonneg.mpr hHk)
    have ht := mul_le_mul_of_nonneg_left hlog hd.le
    change b k ≤ s.H + C'
    have hbT : b k ≤ s.H + T := by
      dsimp only [T, d]
      nlinarith only [hslope, hdiff, ht]
    exact hbT.trans (add_le_add le_rfl hTC)

end SigmaModel.CompactClockExit
