module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Phi44.Proofs.S1314.MobilityExp.Sum
import Phi44.Proofs.S1314.MobilityExp.Late
import Phi44.Proofs.S1314.MobilityExp.Calculus

/-!
# The expansion from the late bands (paper lines 4907–4924), in real numbers

`crit_facts`: from `c/(g⁻¹ + i) ≤ g_i ≤ C/(g⁻¹ + i)` and (e.limitflow) of Proposition 9.5: `g_i > 0`, `g_i ≤ Cg`,
`g_{m+i} ≤ (C/c) g_m`, `|g_{i+1}/g_i − 1| ≤ (β_* + 2C)Cg`.
`expansion_final`: with the late bands of `z4_band` and the bound `‖W_r‖ ≤ Cg_nr`, the defect is
`2I₀ log b/β_* · g_m + O(ε g_m)`.
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.MobilityExpAux

/-- Consequences of Proposition 9.5 for the critical couplings. -/
public theorem crit_facts {gs e : ℕ → ℝ} {g c₇ C₇ β A : ℝ} (hg0 : 0 < g) (hc₇ : 0 < c₇) (hC₇ : 0 < C₇)
    (hβ : 0 ≤ β) (hA : A = β + 2 * C₇) (hg1 : C₇ * g < 1)
    (hbd : ∀ i : ℕ, c₇ / (g⁻¹ + i) ≤ gs i ∧ gs i ≤ C₇ / (g⁻¹ + i)) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1)
    (hrec : ∀ i, |gs (i + 1) - (gs i - β * gs i ^ 2)| ≤ C₇ * (gs i ^ 3 + e i * gs i ^ 2)) :
    (∀ i, 0 < gs i) ∧ (∀ i, gs i ≤ C₇ * g) ∧ (∀ m i, gs (m + i) ≤ C₇ / c₇ * gs m) ∧
      (∀ i, |gs (i + 1) / gs i - 1| ≤ A * C₇ * g) := by
  have hgpos : ∀ i, 0 < gs i := fun i => by
    refine lt_of_lt_of_le ?_ (hbd i).1
    have : 0 < g⁻¹ + i := by positivity
    positivity
  have hgle : ∀ i, gs i ≤ C₇ * g := fun i => by
    refine (hbd i).2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : g⁻¹ ≤ g⁻¹ + i := by have := Nat.cast_nonneg (α := ℝ) i; linarith
    calc C₇ = C₇ * g * g⁻¹ := by field_simp
      _ ≤ C₇ * g * (g⁻¹ + i) := mul_le_mul_of_nonneg_left this (by positivity)
  have hgle1 : ∀ i, gs i ≤ 1 := fun i => (hgle i).trans hg1.le
  refine ⟨hgpos, hgle, fun m i => ?_, fun i => ?_⟩
  · have h1 := (hbd (m + i)).2
    have h2 := (hbd m).1
    have hp : 0 < g⁻¹ + m := by positivity
    have hp' : g⁻¹ + m ≤ g⁻¹ + ((m + i : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    calc gs (m + i) ≤ C₇ / (g⁻¹ + ((m + i : ℕ) : ℝ)) := h1
      _ ≤ C₇ / (g⁻¹ + m) := div_le_div_of_nonneg_left hC₇.le hp hp'
      _ = C₇ / c₇ * (c₇ / (g⁻¹ + m)) := by field_simp
      _ ≤ C₇ / c₇ * gs m := mul_le_mul_of_nonneg_left h2 (by positivity)
  · have hx := hgpos i
    have hx1 := hgle1 i
    have hr := hrec i
    rw [div_sub_one hx.ne', abs_div, abs_of_pos hx, div_le_iff₀ hx]
    have h1 : |gs (i + 1) - gs i| ≤ |gs (i + 1) - (gs i - β * gs i ^ 2)| + β * gs i ^ 2 := by
      have e1 : gs (i + 1) - gs i = (gs (i + 1) - (gs i - β * gs i ^ 2)) + (-(β * gs i ^ 2)) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (a := β * gs i ^ 2) (by positivity)]
    have h2 : gs i ^ 3 ≤ gs i ^ 2 := by
      have := mul_le_mul_of_nonneg_left hx1 (sq_nonneg (gs i))
      nlinarith
    have h3 : e i * gs i ^ 2 ≤ gs i ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (he i).2
    have h4 : A * gs i * gs i ≤ A * C₇ * g * gs i := by
      have hA0 : 0 ≤ A := by rw [hA]; positivity
      have := mul_le_mul_of_nonneg_left (hgle i) (mul_nonneg hA0 hx.le)
      nlinarith
    have h5 : C₇ * (gs i ^ 3 + e i * gs i ^ 2) ≤ C₇ * (2 * gs i ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₇.le
    have e1 : A * gs i * gs i = β * gs i ^ 2 + C₇ * (2 * gs i ^ 2) := by rw [hA]; ring
    linarith

/-- **The expansion**, from the bands. -/
public theorem expansion_final {a W : ℝ → ℝ} {L b g c₇ C₇ C₂ β I η ζ εt Kf A Dk δ R : ℝ} {gs : ℕ → ℝ}
    {k m : ℕ} (hb : 1 < b) (hWdef : ∀ r, W r = r ^ 3 / 2 * deriv a r)
    (hmono : MonotoneOn a (Ioi 0)) (hlim : Tendsto a atTop (𝓝 L)) (hd : ∀ r, 0 < r → DifferentiableAt ℝ a r)
    (hWup : ∀ n : ℕ, ∀ r ∈ Icc (b ^ n) (b ^ (n + 1)), W r ≤ (C₂ * gs n * r) ^ 2)
    (hz : ∀ n : ℕ, 2 * k ≤ n → gs (n - k) < δ → ∀ r ∈ Icc (b ^ n) (b ^ (n + 1)),
      0 ≤ W r ∧ gs (n - k) * Real.sqrt (I - ζ) - Dk * gs n ≤ Real.sqrt (W r) / r ∧
        Real.sqrt (W r) / r ≤ gs (n - k) * Real.sqrt (I + ζ) + Dk * gs n)
    (hgpos : ∀ i, 0 < gs i) (hgle : ∀ i, gs i ≤ C₇ * g) (hcomp : ∀ i, gs (m + i) ≤ C₇ / c₇ * gs m)
    (hstep : ∀ i, |gs (i + 1) / gs i - 1| ≤ A * C₇ * g)
    (hsumm : Summable fun i => gs i ^ 2) (htsum : |∑' i, gs (m + i) ^ 2 - gs m / β| ≤ C₇ * gs m ^ 2)
    (hg0 : 0 < g) (hC₇ : 0 < C₇) (hA0 : 0 < A) (hI : 0 < I) (hη0 : 0 < η)
    (hηt : 2 * Real.log b * η / β = εt / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hζI : ζ ≤ I)
    (hζs : (Real.sqrt I + 2 / Real.sqrt I + 1) * ζ ≤ Real.sqrt I)
    (hζη : 2 * Real.sqrt I * ((Real.sqrt I + 2 / Real.sqrt I + 1) * ζ) +
      ((Real.sqrt I + 2 / Real.sqrt I + 1) * ζ) ^ 2 ≤ η)
    (hkD : Dk ≤ ζ)
    (hKf : Kf = 2 * C₂ ^ 2 * Real.log b * (2 * k + 1) * (C₇ / c₇) ^ 2 + 2 * Real.log b * η * C₇ +
      2 * I * Real.log b * (C₇ + (2 * k + 1) * (C₇ / c₇) ^ 2)) (hKf0 : 0 ≤ Kf)
    (hgδ : C₇ * g < δ) (hgka : k * (A * C₇) * g < 1 / 2) (hgτ : 2 * k * (A * C₇) * g < ζ)
    (hgf : Kf * C₇ * g < εt / 2) (hR : R ∈ Icc (b ^ m) (b ^ (m + 1))) :
    |L - a R - 2 * I * Real.log b / β * gs m| ≤ εt * gs m := by
  have hb0 : 0 < b := by linarith
  have hderiv : ∀ r : ℝ, 0 < r → deriv a r = 2 * W r / r ^ 3 := by
    intro r hr
    rw [hWdef r]
    field_simp
  have hup : ∀ n : ℕ, ∀ r ∈ Icc (b ^ n) (b ^ (n + 1)), deriv a r ≤ 2 * C₂ ^ 2 * gs n ^ 2 / r := by
    intro n r hr
    have hr0 : 0 < r := lt_of_lt_of_le (pow_pos hb0 n) hr.1
    rw [hderiv r hr0]
    have hW := hWup n r hr
    calc 2 * W r / r ^ 3 ≤ 2 * (C₂ * gs n * r) ^ 2 / r ^ 3 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * C₂ ^ 2 * gs n ^ 2 / r := by field_simp
  have hband : ∀ n : ℕ, 2 * k ≤ n → ∀ r ∈ Icc (b ^ n) (b ^ (n + 1)),
      2 * (I - η) * gs n ^ 2 / r ≤ deriv a r ∧ deriv a r ≤ 2 * (I + η) * gs n ^ 2 / r := by
    intro n hn r hr
    have hr0 : 0 < r := lt_of_lt_of_le (pow_pos hb0 n) hr.1
    obtain ⟨hW0, hlo, hhi⟩ := hz n hn ((hgle _).trans_lt hgδ) r hr
    have hka : (k : ℝ) * (A * C₇ * g) ≤ 1 / 2 := by
      have := hgka; rw [show (k : ℝ) * (A * C₇) * g = k * (A * C₇ * g) by ring] at this; linarith
    obtain ⟨hj1, hj2⟩ := ratio_two_sided hgpos (by positivity) hstep (n - k) k hka
    rw [Nat.sub_add_cancel (by omega : k ≤ n)] at hj1 hj2
    have hτ : 2 * k * (A * C₇ * g) ≤ ζ := by
      have := hgτ; rw [show 2 * (k : ℝ) * (A * C₇) * g = 2 * k * (A * C₇ * g) by ring] at this; linarith
    rw [hderiv r hr0]
    exact late_band_real hW0 hr0 (hgpos n) hI hζ0.le hζ1 hζI hζs hζη hτ hkD (by linarith) (by linarith) hlo hhi
  have key := expansion_sum (a := a) (L := L) (b := b) (I := I) (η := η) (β := β) (C₂ := C₂) (C₇ := C₇)
    (ρ := C₇ / c₇) (gs := gs) (m := m) (k := k)
    hb hmono hlim hd hup hband hsumm htsum hcomp hgpos hR hη0.le hI.le hC₇.le
  rw [← hKf, hηt] at key
  have hgm := hgpos m
  have hlast : Kf * gs m ^ 2 ≤ εt / 2 * gs m := by
    have h1 := mul_le_mul_of_nonneg_left (hgle m) (mul_nonneg hKf0 hgm.le)
    have h2 := mul_le_mul_of_nonneg_left hgf.le hgm.le
    have e1 : Kf * gs m * (C₇ * g) = gs m * (Kf * C₇ * g) := by ring
    have e2 : Kf * gs m ^ 2 = Kf * gs m * gs m := by ring
    linarith
  linarith

end Phi44.Proofs.MobilityExpAux
