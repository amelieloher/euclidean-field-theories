module

public import KPZ.Defs.SHF.Parameters
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The sum over the dyadic radii (e.B.flow), elementary part

Source: `paper-shf/sections/05-coupling.tex:113-117`. With `u_n = u_{2^n R_0}`,
`e_n = 1/g_n - 1/u_n - 𝔠₀ - 𝔠₁ u_n` and `1/u_n - 1/u_{n+1} = log 2/(2π)`:
`1/g_{n+1} - 1/g_n + log 2/(2π) = 𝔠₁ (u_{n+1} - u_n) + e_{n+1} - e_n` and
`u_n u_{n+1} = (2π/log 2)(u_{n+1} - u_n)`; so the sum is at most `C u_j`, and `u_j ≤ 2 g_j` by the
choice of `u⋆`.

* `runningCoupling_mem`: `0 < u_R ≤ u⋆` for `0 < R ≤ R_e = R̄ e^{-2π/u⋆}`.
* `sum_le_aux`: the telescoping bound, for sequences on an interval of integers.
* `flow_sum`: (e.B.flow) from (e.B.second) at every radius `R ≤ R_e`.
-/

open Real

namespace KPZ.SHF.TheoremBProof

/-- `R_e = R̄ e^{-2π/u⋆}`. -/
public noncomputable def exitRadius (θ uStar : ℝ) : ℝ :=
  scatteringLength θ * Real.exp (-(2 * π / uStar))

public theorem exitRadius_def (θ uStar : ℝ) :
    exitRadius θ uStar = scatteringLength θ * Real.exp (-(2 * π / uStar)) := by
  rw [exitRadius]

public theorem scatteringLength_pos (θ : ℝ) : 0 < scatteringLength θ := by
  unfold scatteringLength; positivity

/-- `R_e < R̄`. -/
public theorem exitRadius_lt {θ uStar : ℝ} (hu : 0 < uStar) : exitRadius θ uStar < scatteringLength θ := by
  have hb := scatteringLength_pos θ
  have : Real.exp (-(2 * π / uStar)) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 2 * π / uStar := by positivity
    linarith)
  rw [exitRadius]
  nlinarith

/-- `log(R̄/R) ≥ 2π/u⋆` for `0 < R ≤ R_e`. -/
public theorem log_ge_of_le_exitRadius {θ uStar R : ℝ} (hR : 0 < R) (hRe : R ≤ exitRadius θ uStar) :
    2 * π / uStar ≤ Real.log (scatteringLength θ / R) := by
  have hb := scatteringLength_pos θ
  have h1 : Real.exp (2 * π / uStar) ≤ scatteringLength θ / R := by
    rw [le_div_iff₀ hR]
    calc Real.exp (2 * π / uStar) * R ≤ Real.exp (2 * π / uStar) * exitRadius θ uStar :=
          mul_le_mul_of_nonneg_left hRe (Real.exp_pos _).le
      _ = scatteringLength θ := by
          rw [exitRadius, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc 2 * π / uStar = Real.log (Real.exp (2 * π / uStar)) := (Real.log_exp _).symm
    _ ≤ Real.log (scatteringLength θ / R) := Real.log_le_log (Real.exp_pos _) h1

/-- `0 < u_R ≤ u⋆` for `0 < R ≤ R_e`. -/
public theorem runningCoupling_mem {θ uStar R : ℝ} (hu : 0 < uStar) (hR : 0 < R)
    (hRe : R ≤ exitRadius θ uStar) : 0 < runningCoupling θ R ∧ runningCoupling θ R ≤ uStar := by
  have hL := log_ge_of_le_exitRadius hR hRe
  have h2 : 0 < 2 * π / uStar := by positivity
  have hLpos : 0 < Real.log (scatteringLength θ / R) := h2.trans_le hL
  refine ⟨div_pos (by positivity) hLpos, ?_⟩
  rw [runningCoupling, div_le_iff₀ hLpos]
  rw [div_le_iff₀ hu] at hL
  linarith

/-- The telescoping bound. -/
theorem sum_le_aux (u e : ℤ → ℝ) (c₁ C κ : ℝ) (hC : 0 ≤ C) (i : ℤ) :
    ∀ j, i ≤ j → (∀ n, i ≤ n → n ≤ j → 0 < u n) → (∀ n, i ≤ n → n < j → u n ≤ u (n + 1)) →
    (∀ n, i ≤ n → n < j → u n * u (n + 1) = κ * (u (n + 1) - u n)) →
    (∀ n, i ≤ n → n ≤ j → |e n| ≤ C * u n ^ 2) →
    ∑ n ∈ Finset.Ico i j, |c₁ * (u (n + 1) - u n) + e (n + 1) - e n| ≤
      |c₁| * (u j - u i) + 2 * C * (u j ^ 2 + κ * (u j - u i)) := by
  intro j hij
  induction j, hij using Int.leInduction with
  | base =>
    intro _ _ _ _
    simp only [Finset.Ico_self, Finset.sum_empty, sub_self, mul_zero, add_zero]; positivity
  | succ n hn ih =>
    intro hu hmono hprod he
    have ih' := ih (fun k h1 h2 => hu k h1 (by omega)) (fun k h1 h2 => hmono k h1 (by omega))
      (fun k h1 h2 => hprod k h1 (by omega)) (fun k h1 h2 => he k h1 (by omega))
    rw [← Finset.insert_Ico_right_eq_Ico_add_one hn, Finset.sum_insert Finset.right_notMem_Ico]
    have h1 := hmono n hn (by omega)
    have h2 := hprod n hn (by omega)
    have he1 := he (n + 1) (by omega) le_rfl
    have he0 := he n hn (by omega)
    have hun := hu n hn (by omega)
    have hstep : |c₁ * (u (n + 1) - u n) + e (n + 1) - e n| ≤
        |c₁| * (u (n + 1) - u n) + C * u (n + 1) ^ 2 + C * u n ^ 2 := by
      calc |c₁ * (u (n + 1) - u n) + e (n + 1) - e n|
          ≤ |c₁ * (u (n + 1) - u n)| + |e (n + 1)| + |e n| := by
            have a1 := abs_sub (c₁ * (u (n + 1) - u n) + e (n + 1)) (e n)
            have a2 := abs_add_le (c₁ * (u (n + 1) - u n)) (e (n + 1))
            linarith
        _ ≤ |c₁| * (u (n + 1) - u n) + C * u (n + 1) ^ 2 + C * u n ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
            linarith
    have hsq : 3 * u n ^ 2 ≤ u (n + 1) ^ 2 + 2 * κ * (u (n + 1) - u n) := by
      have : 2 * κ * (u (n + 1) - u n) = 2 * (u n * u (n + 1)) := by rw [h2]; ring
      rw [this]
      nlinarith
    have hC3 : C * (3 * u n ^ 2) ≤ C * (u (n + 1) ^ 2 + 2 * κ * (u (n + 1) - u n)) :=
      mul_le_mul_of_nonneg_left hsq hC
    nlinarith

/-- **(e.B.flow)** from (e.B.second) at every radius `R ≤ R_e`. -/
public theorem flow_sum {θ uStar c₀ c₁ C₁ : ℝ} (hu : 0 < uStar) (hu1 : uStar ≤ 1) (hC : 0 ≤ C₁)
    (hK : uStar * (|c₀| + |c₁| + C₁) ≤ 1) (g : ℝ → ℝ)
    (hg : ∀ R, 0 < R → R ≤ exitRadius θ uStar → 0 < g R ∧
      |1 / g R - 1 / runningCoupling θ R - c₀ - c₁ * runningCoupling θ R| ≤
        C₁ * runningCoupling θ R ^ 2)
    (R₀ : ℝ) (i j : ℤ) (hR₀ : 0 < R₀) (hij : i < j) (hj : (2 : ℝ) ^ j * R₀ ≤ exitRadius θ uStar) :
    ∑ n ∈ Finset.Ico i j,
        |1 / g ((2 : ℝ) ^ (n + 1) * R₀) - 1 / g ((2 : ℝ) ^ n * R₀) + Real.log 2 / (2 * π)|
      ≤ 2 * (|c₁| + 2 * C₁ * (1 + 2 * π / Real.log 2)) * g ((2 : ℝ) ^ j * R₀) := by
  set R : ℤ → ℝ := fun n => (2 : ℝ) ^ n * R₀ with hRdef
  have hRpos : ∀ n, 0 < R n := fun n => by positivity
  have hRle : ∀ n, n ≤ j → R n ≤ exitRadius θ uStar := fun n hn =>
    le_trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hn) hR₀.le) hj
  have hR1 : ∀ n, R (n + 1) = 2 * R n := fun n => by
    simp only [hRdef, zpow_add_one₀ (two_ne_zero' ℝ)]; ring
  set L : ℤ → ℝ := fun n => Real.log (scatteringLength θ / R n) with hLdef
  have hL1 : ∀ n, L (n + 1) = L n - Real.log 2 := fun n => by
    simp only [hLdef, hR1]
    rw [show scatteringLength θ / (2 * R n) = scatteringLength θ / R n / 2 by ring,
      Real.log_div (div_pos (scatteringLength_pos θ) (hRpos n)).ne' two_ne_zero]
  have hLpos : ∀ n, n ≤ j → 0 < L n := fun n hn =>
    lt_of_lt_of_le (by positivity) (log_ge_of_le_exitRadius (hRpos n) (hRle n hn))
  set u : ℤ → ℝ := fun n => runningCoupling θ (R n) with hudef
  have hu_eq : ∀ n, u n = 2 * π / L n := fun n => rfl
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set e : ℤ → ℝ := fun n => 1 / g (R n) - 1 / u n - c₀ - c₁ * u n with hedef
  have hupos : ∀ n, n ≤ j → 0 < u n := fun n hn => div_pos (by positivity) (hLpos n hn)
  have hmono : ∀ n, i ≤ n → n < j → u n ≤ u (n + 1) := fun n _ h => by
    rw [hu_eq, hu_eq, hL1]
    exact div_le_div_of_nonneg_left (by positivity) (by rw [← hL1]; exact hLpos _ h)
      (by linarith)
  have hprod : ∀ n, i ≤ n → n < j → u n * u (n + 1) = 2 * π / Real.log 2 * (u (n + 1) - u n) :=
    fun n _ h => by
    rw [hu_eq, hu_eq, hL1]
    have h1 := hLpos n (by omega)
    have h2 : 0 < L n - Real.log 2 := by rw [← hL1]; exact hLpos _ h
    field_simp
    ring
  have he : ∀ n, i ≤ n → n ≤ j → |e n| ≤ C₁ * u n ^ 2 := fun n _ h => (hg _ (hRpos n) (hRle n h)).2
  have hterm : ∀ n, n < j →
      1 / g (R (n + 1)) - 1 / g (R n) + Real.log 2 / (2 * π) =
        c₁ * (u (n + 1) - u n) + e (n + 1) - e n := fun n h => by
    have h1 := hLpos n (by omega)
    have h2 : 0 < L n - Real.log 2 := by rw [← hL1]; exact hLpos _ h
    simp only [hedef, hu_eq, hL1]
    field_simp
    ring
  have hsum := sum_le_aux u e c₁ C₁ (2 * π / Real.log 2) hC i j hij.le
    (fun n _ h => hupos n h) hmono hprod he
  rw [Finset.sum_congr rfl fun n hn => by rw [hterm n (Finset.mem_Ico.1 hn).2]]
  refine hsum.trans ?_
  -- `u_j ≤ 2 g_j` and `0 < u_i`, `u_j ≤ 1`
  have huj := runningCoupling_mem (θ := θ) hu (hRpos j) (hRle j le_rfl)
  have hui := hupos i hij.le
  obtain ⟨hgj, hej⟩ := hg _ (hRpos j) (hRle j le_rfl)
  have hgu : u j ≤ 2 * g (R j) := by
    have hu1' : u j ≤ 1 := huj.2.trans hu1
    have habs := (abs_le.1 hej).2
    have hc0 := le_abs_self c₀
    have hc1 : c₁ * u j ≤ |c₁| * u j := mul_le_mul_of_nonneg_right (le_abs_self c₁) huj.1.le
    have hu2 : C₁ * u j ^ 2 ≤ C₁ * u j := by
      have : u j ^ 2 ≤ u j := by nlinarith
      exact mul_le_mul_of_nonneg_left this hC
    have hK' : u j * (|c₀| + |c₁| + C₁) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right huj.2 (by positivity)) hK
    -- `1/g_j ≤ 1/u_j + |𝔠₀| + |𝔠₁| + C ≤ 2/u_j`
    have hinv : 1 / g (R j) ≤ 2 / u j := by
      have h1 : 1 / g (R j) ≤ 1 / u j + (|c₀| + |c₁| + C₁) := by
        have : |c₁| * u j ≤ |c₁| := by nlinarith [abs_nonneg c₁]
        have : C₁ * u j ≤ C₁ := by nlinarith
        linarith
      have h2 : (|c₀| + |c₁| + C₁) ≤ 1 / u j := by
        rw [le_div_iff₀ huj.1]; linarith
      have h3 : 2 / u j = 1 / u j + 1 / u j := by ring
      linarith
    rw [div_le_div_iff₀ hgj huj.1] at hinv
    linarith
  have hκ : 0 ≤ 2 * π / Real.log 2 := by positivity
  have hA : 0 ≤ |c₁| + 2 * C₁ * (1 + 2 * π / Real.log 2) := by positivity
  have hu1' : u j ≤ 1 := huj.2.trans hu1
  calc |c₁| * (u j - u i) + 2 * C₁ * (u j ^ 2 + 2 * π / Real.log 2 * (u j - u i))
      ≤ (|c₁| + 2 * C₁ * (1 + 2 * π / Real.log 2)) * u j := by
        have : u j ^ 2 ≤ u j := by nlinarith
        have h3 : 2 * π / Real.log 2 * (u j - u i) ≤ 2 * π / Real.log 2 * u j :=
          mul_le_mul_of_nonneg_left (by linarith) hκ
        nlinarith [abs_nonneg c₁]
    _ ≤ (|c₁| + 2 * C₁ * (1 + 2 * π / Real.log 2)) * (2 * g (R j)) :=
        mul_le_mul_of_nonneg_left hgu hA
    _ = 2 * (|c₁| + 2 * C₁ * (1 + 2 * π / Real.log 2)) * g ((2 : ℝ) ^ j * R₀) := by ring

end KPZ.SHF.TheoremBProof
