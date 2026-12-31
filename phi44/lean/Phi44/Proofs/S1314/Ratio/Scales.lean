module

public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical flow on the scales used for the finite-length ratio

The momentum level and the length band in line 5113 are compared using
geometric growth. The resulting bound on the level difference can be used
directly because the stiffness error is multiplied by the dispersion.
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.Ratio

/-- At momenta with `0 < R |p| < 1`, the momentum level is at least the
length level, and the level difference times `R |p|` is bounded. -/
public theorem momentum_gap {b m : ℕ} (hb : 2 ≤ b) {R x : ℝ} (hx : 0 < x)
    (hR : R ∈ Icc ((b : ℝ) ^ m) ((b : ℝ) ^ (m + 1))) (hRx : R * x < 1) :
    let j := momentumLevel b x
    m ≤ j ∧ ((j - m : ℕ) : ℝ) * (R * x) ≤ b := by
  let j := momentumLevel b x
  have hb₁ : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans hb₁
  obtain ⟨hj, hmin⟩ := momentumLevel_spec hb hx
  have hmj : m ≤ j := by
    by_contra! h
    have hpow : (b : ℝ) ^ (j + 1) ≤ (b : ℝ) ^ m :=
      pow_le_pow_right₀ hb₁.le (by omega)
    have hunit := (inv_le_iff_one_le_mul₀ hb₀).mp hj
    rw [mul_right_comm, ← pow_succ] at hunit
    exact (not_le_of_gt hRx) (hunit.trans (mul_le_mul_of_nonneg_right (hpow.trans hR.1) hx.le))
  refine ⟨hmj, ?_⟩
  rcases hmj.eq_or_lt with he | hlt
  · change ((j - m : ℕ) : ℝ) * (R * x) ≤ b
    rw [he, Nat.sub_self, Nat.cast_zero, zero_mul]
    exact hb₀.le
  have hprev : (b : ℝ) ^ (j - 1) * x < (b : ℝ)⁻¹ := by
    apply lt_of_not_ge
    intro h
    have := hmin (j - 1) h
    have hj₀ : j ≠ 0 := by omega
    omega
  have hunit : (b : ℝ) ^ j * x < 1 := by
    rw [← one_div] at hprev
    have hh := (lt_div_iff₀ hb₀).mp hprev
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)] at hh
    exact hh
  have hdr : ((j - m : ℕ) : ℝ) ≤ (b : ℝ) ^ (j - m) := by
    exact_mod_cast (Nat.lt_pow_self (by omega : 1 < b) (n := j - m)).le
  have hRx0 : 0 ≤ R * x := mul_nonneg ((pow_nonneg hb₀.le _).trans hR.1) hx.le
  calc
    _ ≤ (b : ℝ) ^ (j - m) * (R * x) := mul_le_mul_of_nonneg_right hdr hRx0
    _ ≤ (b : ℝ) ^ (j - m) * ((b : ℝ) ^ (m + 1) * x) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR.2 hx.le) (by positivity)
    _ = (b : ℝ) * ((b : ℝ) ^ j * x) := by
      rw [← mul_assoc, ← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel hmj, pow_succ]
      ring
    _ ≤ b := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit.le hb₀.le

/-- The upper and lower bounds on the flow give positivity and comparison
with any later coupling. -/
public theorem positive_compare {g c C : ℝ} {a : ℕ → ℝ}
    (hg : 0 < g) (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, c / (g⁻¹ + n) ≤ a n ∧ a n ≤ C / (g⁻¹ + n)) :
    (∀ n, 0 < a n) ∧ (∀ m n, m ≤ n → a n ≤ C / c * a m) := by
  have hp (n : ℕ) : 0 < g⁻¹ + n := by positivity
  refine ⟨fun n => (div_pos hc (hp n)).trans_le (h n).1, fun m n hmn => ?_⟩
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  calc
    a n ≤ C / (g⁻¹ + n) := (h n).2
    _ ≤ C / (g⁻¹ + m) := div_le_div_of_nonneg_left hC (hp m) (by linarith)
    _ = (C / c) * (c / (g⁻¹ + m)) := by field_simp
    _ ≤ (C / c) * a m := mul_le_mul_of_nonneg_left (h m).1 (by positivity)

/-- The upper flow bound tends to zero as the level grows. -/
public theorem critical_coupling_tendsto_zero {g C : ℝ} {a : ℕ → ℝ}
    (hpos : ∀ n, 0 < a n) (hup : ∀ n : ℕ, a n ≤ C / (g⁻¹ + n)) :
    Tendsto a atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => g⁻¹ + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have ht := (tendsto_inv_atTop_zero.comp hh).const_mul C
  have ht' : Tendsto (fun n : ℕ => C / (g⁻¹ + n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun n => (hpos n).le) hup

/-- Telescoping the step bounds on an interval of levels. -/
public theorem stiffness_gap {ν : ℕ → ℝ} {m j : ℕ} {B : ℝ} (hmj : m ≤ j)
    (hstep : ∀ n ≥ m, |ν (n + 1) - ν n| ≤ B) :
    |ν j - ν m| ≤ ((j - m : ℕ) : ℝ) * B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  simp only [Nat.add_sub_cancel_left]
  clear hmj
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Nat.cast_succ, add_mul]
    rw [show ν (m + d + 1) - ν m = (ν (m + d + 1) - ν (m + d)) + (ν (m + d) - ν m) by ring]
    exact (abs_add_le ..).trans (by linarith only [hstep (m + d) (by omega), ih])

/-- The stiffness step in Proposition 9.5 is quadratic in the coupling. -/
public theorem stiffness_step {v v' a β C e : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 2) (_ha : 0 ≤ a) (ha' : a ≤ 1) (hβ : 0 ≤ β)
    (he : e ≤ 1) (hC : 0 ≤ C)
    (h : |v' - v * (1 + β * a ^ 2 / (48 * Real.pi ^ 2))| ≤ C * (a ^ 3 + e * a ^ 2)) :
    |v' - v| ≤ (2 * C + 2 * β / (48 * Real.pi ^ 2)) * a ^ 2 := by
  have hπ : 0 < 48 * Real.pi ^ 2 := by positivity
  have he' : e * a ^ 2 ≤ a ^ 2 := mul_le_of_le_one_left (sq_nonneg a) he
  have ha'' : a ^ 3 ≤ a ^ 2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg a) ha'
  have hv'' : v * (β * a ^ 2 / (48 * Real.pi ^ 2)) ≤ 2 * (β * a ^ 2 / (48 * Real.pi ^ 2)) :=
    mul_le_mul_of_nonneg_right hv' (by positivity)
  rw [show v' - v = (v' - v * (1 + β * a ^ 2 / (48 * Real.pi ^ 2))) +
    v * (β * a ^ 2 / (48 * Real.pi ^ 2)) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ v * (β * a ^ 2 / (48 * Real.pi ^ 2)))]
  calc
    _ ≤ C * (a ^ 3 + e * a ^ 2) + 2 * (β * a ^ 2 / (48 * Real.pi ^ 2)) := add_le_add h hv''
    _ ≤ C * (a ^ 2 + a ^ 2) + 2 * (β * a ^ 2 / (48 * Real.pi ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha'' he') hC) le_rfl
    _ = _ := by ring

end Phi44.Proofs.Ratio
