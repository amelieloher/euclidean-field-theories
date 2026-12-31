module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth facts at a new maximum of `Â(j)/j^δ`

Auxiliary file of Lemma 9.9, on an abstract function
`f : ℝ → ℝ` standing for `Â` (`hatGrowthSize`). If `s` is a new maximum of `f(j)/j^δ` over the
integers `4 ≤ j ≤ s`, and `f ≥ 1` on integers `≥ 4`, then:

* `f(j) ≤ f(s) (j/s)^δ` for `4 ≤ j ≤ s`, and `f(s) ≥ (s/4)^δ`;
* if `f(a+b) ≤ C (f(a) + f(b))` for `a, b ≥ 2`, then `f(j) ≤ (2C² + C + 1) f(s)` for the integers
  `4 ≤ j ≤ 3s` (`s ≥ 12`), by splitting `j` into three integers in `[4, s]`.

Also the elementary facts `log s = o(s^δ)` and `(s/4)^δ → ∞`, used to choose `s₀`.
-/

open Filter Topology

namespace KPZ.NewMax

/-- `f(j) ≤ f(s) (j/s)^δ` for `4 ≤ j ≤ s` at a new maximum. -/
public theorem le_mul_rpow_of_ratioMax {f : ℝ → ℝ} {δ : ℝ} {s : ℕ}
    (hmax : ∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ s → f j / (j : ℝ) ^ δ ≤ f s / (s : ℝ) ^ δ)
    {j : ℕ} (hj : 4 ≤ j) (hjs : j ≤ s) : f j ≤ f s * ((j : ℝ) / s) ^ δ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h := hmax j hj (by exact_mod_cast hjs)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hj0 δ)] at h
  rw [Real.div_rpow hj0.le hs0.le]
  calc f j ≤ f s / (s : ℝ) ^ δ * (j : ℝ) ^ δ := h
    _ = f s * ((j : ℝ) ^ δ / (s : ℝ) ^ δ) := by ring

/-- `f(j) ≤ f(s)` for `4 ≤ j ≤ s` at a new maximum, when `f(s) ≥ 0`. -/
public theorem le_of_ratioMax {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) {s : ℕ}
    (hmax : ∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ s → f j / (j : ℝ) ^ δ ≤ f s / (s : ℝ) ^ δ)
    (hfs : 0 ≤ f s) {j : ℕ} (hj : 4 ≤ j) (hjs : j ≤ s) : f j ≤ f s := by
  have h := le_mul_rpow_of_ratioMax hmax hj hjs
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h1 : ((j : ℝ) / s) ^ δ ≤ 1 :=
    Real.rpow_le_one (div_nonneg hj0.le hs0.le)
      ((div_le_one hs0).mpr (by exact_mod_cast hjs)) hδ.le
  calc f j ≤ f s * ((j : ℝ) / s) ^ δ := h
    _ ≤ f s * 1 := mul_le_mul_of_nonneg_left h1 hfs
    _ = f s := mul_one _

/-- `f(s) ≥ (s/4)^δ` at a new maximum when `f(4) ≥ 1` and `4 ≤ s`. -/
public theorem rpow_le_of_ratioMax {f : ℝ → ℝ} {δ : ℝ} {s : ℕ}
    (hmax : ∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ s → f j / (j : ℝ) ^ δ ≤ f s / (s : ℝ) ^ δ)
    (h4 : 1 ≤ f 4) (hs : 4 ≤ s) : ((s : ℝ) / 4) ^ δ ≤ f s := by
  have h := le_mul_rpow_of_ratioMax hmax (j := 4) le_rfl hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h' : 1 ≤ f s * ((4 : ℝ) / s) ^ δ := by
    have : f ((4 : ℕ) : ℝ) = f 4 := by norm_num
    rw [Nat.cast_ofNat] at h
    linarith
  have hp : 0 < ((4 : ℝ) / s) ^ δ := Real.rpow_pos_of_pos (by positivity) δ
  have hinv : ((s : ℝ) / 4) ^ δ = (((4 : ℝ) / s) ^ δ)⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hinv, inv_le_iff_one_le_mul₀ hp]
  linarith

/-- The three-term splitting of the integers in `[4, 3s]`: with `f(a+b) ≤ C (f a + f b)` and
`f ≤ h` on the integers of `[4, s]`, `f(j) ≤ (2C² + C) h` for `s < j ≤ 3s`, `12 ≤ s`. -/
public theorem le_of_split {f : ℝ → ℝ} {C h : ℝ} (hC : 0 < C)
    (hadd : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b → f (a + b) ≤ C * (f a + f b)) {s : ℕ} (hs : 12 ≤ s)
    (hle : ∀ j : ℕ, 4 ≤ j → j ≤ s → f j ≤ h) {j : ℕ} (hjs : s < j) (hj3 : j ≤ 3 * s) :
    f j ≤ (2 * C ^ 2 + C) * h := by
  have e : j = j / 3 + (j + 1) / 3 + (j + 2) / 3 := by omega
  have h1 := hle (j / 3) (by omega) (by omega)
  have h2 := hle ((j + 1) / 3) (by omega) (by omega)
  have h3 := hle ((j + 2) / 3) (by omega) (by omega)
  have hcast : (j : ℝ) = (((j / 3 : ℕ) : ℝ) + ((j + 1) / 3 : ℕ)) + ((j + 2) / 3 : ℕ) := by
    exact_mod_cast e
  have a1 : (2 : ℝ) ≤ ((j / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j / 3)
  have a2 : (2 : ℝ) ≤ (((j + 1) / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (j + 1) / 3)
  have a3 : (2 : ℝ) ≤ (((j + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (j + 2) / 3)
  have s1 := hadd _ _ a1 a2
  have s2 := hadd _ _ (by linarith : (2 : ℝ) ≤ ((j / 3 : ℕ) : ℝ) + (((j + 1) / 3 : ℕ) : ℝ)) a3
  rw [← hcast] at s2
  calc f j ≤ C * (f (((j / 3 : ℕ) : ℝ) + (((j + 1) / 3 : ℕ) : ℝ)) + f (((j + 2) / 3 : ℕ) : ℝ)) := s2
    _ ≤ C * (C * (h + h) + h) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      have : f (((j / 3 : ℕ) : ℝ) + (((j + 1) / 3 : ℕ) : ℝ)) ≤ C * (h + h) :=
        s1.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le)
      linarith
    _ = (2 * C ^ 2 + C) * h := by ring

/-- `log s ≤ ε (s/4)^δ` for large `s`. -/
public theorem eventually_log_le {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁ : ℝ, ∀ s : ℝ, s₁ ≤ s → Real.log s ≤ ε * (s / 4) ^ δ := by
  have h4 : (0 : ℝ) < (4 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
  have hb := (isLittleO_log_rpow_atTop hδ).def (c := ε / (4 : ℝ) ^ δ) (by positivity)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp (hb.and (eventually_ge_atTop 1))
  refine ⟨s₁, fun s hs => ?_⟩
  obtain ⟨hb', h1⟩ := hs₁ s hs
  have hs0 : 0 ≤ s := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb'
  rw [Real.div_rpow hs0 (by norm_num)]
  calc Real.log s ≤ |Real.log s| := le_abs_self _
    _ ≤ ε / (4 : ℝ) ^ δ * |s ^ δ| := hb'
    _ = ε * (s ^ δ / (4 : ℝ) ^ δ) := by
      rw [abs_of_nonneg (Real.rpow_nonneg hs0 δ)]; ring

/-- `T ≤ (s/4)^δ` for `s ≥ 4 T^{1/δ}`, `T ≥ 0`. -/
public theorem le_rpow_of_ge {δ : ℝ} (hδ : 0 < δ) {T : ℝ} (hT : 0 ≤ T) {s : ℝ}
    (hs : 4 * T ^ (1 / δ) ≤ s) : T ≤ (s / 4) ^ δ := by
  have h1 : T ^ (1 / δ) ≤ s / 4 := by linarith
  calc T = (T ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul hT, one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
    _ ≤ (s / 4) ^ δ := Real.rpow_le_rpow (Real.rpow_nonneg hT _) h1 hδ.le

end KPZ.NewMax
