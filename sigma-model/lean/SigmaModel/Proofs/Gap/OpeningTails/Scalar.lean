module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# The constants of one trial (towards `GapOpeningTails`)

P2:L5922–5945. The width `b` of the cut is fixed first, then the factor `C₂` of the length of a
trial, then the smallest radius.
-/

public section

namespace SigmaModel.GapOpeningTails

/-- The choice of `b`, `C₂`, `r₀`: the two interaction bounds, where `N` bounds the number of
sites of the box around the core, `Λ` and `G` are the constants of the lattice sums. -/
theorem choose_sizes (Λ G ρ A α M A₁ : ℝ) (hΛ : 0 < Λ) (hG : 0 < G) (hρ : 0 < ρ) (hA : 1 ≤ A)
    (hα : 1 ≤ α) (hM : 1 ≤ M) (hA₁ : 0 < A₁) :
    ∃ b C₂ r₀ : ℕ, 1 ≤ b ∧ 1 ≤ C₂ ∧ 4 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      let g := ⌈A₁ * Real.log r⌉₊
      let step := C₂ * ⌈Real.log r⌉₊
      b ≤ g ∧ g ≤ 3 * r / 4 - r / 4 ∧ 3 * g ≤ step ∧
        ∀ N : ℝ, 0 ≤ N → N ≤ ((A + 2) * (r : ℝ) ^ α) ^ 2 →
          Λ * (N * Real.exp (-ρ * (step - 2 * g : ℕ)) + 4 * g * Real.exp (-ρ * b) * G)
              ≤ Real.log r / 4 ∧
            Λ * (N * Real.exp (-ρ * (step - 2 * g : ℕ))
                + 4 * g * Real.exp (-ρ * (step - 2 * g : ℕ)) * G) ≤ (r : ℝ) ^ (-M) := by
  set b : ℕ := ⌈32 * Λ * G * (A₁ + 1) / ρ⌉₊ + 1 with hb
  set a : ℕ := ⌈A₁⌉₊ with ha
  set E : ℕ := ⌈(2 * α + M + 2) / ρ⌉₊ with hE
  have ha1 : 1 ≤ a := Nat.one_le_ceil_iff.mpr hA₁
  have hlog : Filter.Tendsto (fun r : ℕ => Real.log r) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ r : ℕ in Filter.atTop, 8 * (A₁ + 1) * Real.log r ≤ r := by
    have h := Real.isLittleO_log_id_atTop.bound (c := (8 * (A₁ + 1))⁻¹) (by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
      Filter.eventually_ge_atTop 1] with r hr h1
    have h0 : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast h1)
    rw [id_eq, Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg r),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at hr
    linarith
  have hev : ∀ᶠ r : ℕ in Filter.atTop, 4 ≤ r ∧ 1 ≤ Real.log r ∧ (b : ℝ) / A₁ ≤ Real.log r ∧
      8 * (A₁ + 1) * Real.log r ≤ r ∧ Λ * ((A + 2) ^ 2 + 4 * (A₁ + 1) * G) ≤ (r : ℝ) ∧
      8 * Λ * (A + 2) ^ 2 ≤ (r : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 4, hlog.eventually_ge_atTop 1,
      hlog.eventually_ge_atTop ((b : ℝ) / A₁), hsmall,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (Λ * ((A + 2) ^ 2 + 4 * (A₁ + 1) * G)),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * Λ * (A + 2) ^ 2)]
      with r h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨b, 3 * a + E, max r₀ 4, by omega, by omega, le_max_right _ _, fun r hr => ?_⟩
  obtain ⟨hr4, hl1, hlb, hls, hr1, hr2⟩ := hr₀ r ((le_max_left _ _).trans hr)
  intro g step
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrpos : (0 : ℝ) < r := by linarith
  have hl0 : 0 ≤ Real.log r := by linarith
  have hgl : A₁ * Real.log r ≤ g := Nat.le_ceil _
  have hgu : (g : ℝ) ≤ (A₁ + 1) * Real.log r := by
    have h : (g : ℝ) < A₁ * Real.log r + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hbg : b ≤ g := by
    rw [div_le_iff₀ hA₁] at hlb
    have h : (b : ℝ) ≤ g := by linarith
    exact_mod_cast h
  have h8g : 8 * g ≤ r := by
    have h : (8 : ℝ) * g ≤ r := by linarith
    exact_mod_cast h
  set m : ℕ := ⌈Real.log r⌉₊ with hm
  have hgm : g ≤ a * m := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) hl0 (Nat.cast_nonneg _)
  have hstep : step = 3 * (a * m) + E * m := by simp only [step]; ring
  refine ⟨hbg, by omega, by omega, fun N hN0 hN => ?_⟩
  set L : ℕ := step - 2 * g with hL
  have hEL : E * m ≤ L := by omega
  have hexpL : Real.exp (-ρ * L) ≤ (r : ℝ) ^ (-(2 * α + M + 2)) := by
    rw [Real.rpow_def_of_pos hrpos]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (2 * α + M + 2) / ρ ≤ (E : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hρ] at h1
    have h2 : (E : ℝ) * m ≤ L := by exact_mod_cast hEL
    have h3 : Real.log r ≤ (m : ℝ) := Nat.le_ceil _
    have h4 : (2 * α + M + 2) * Real.log r ≤ ρ * L :=
      calc (2 * α + M + 2) * Real.log r ≤ ((E : ℝ) * ρ) * m :=
            mul_le_mul h1 h3 hl0 (by positivity)
        _ = ρ * ((E : ℝ) * m) := by ring
        _ ≤ ρ * L := mul_le_mul_of_nonneg_left h2 hρ.le
    linarith
  have hNL : N * Real.exp (-ρ * L) ≤ (A + 2) ^ 2 * (r : ℝ) ^ (-M - 2) := by
    refine (mul_le_mul hN hexpL (Real.exp_pos _).le (by positivity)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hrpos.le, mul_assoc, ← Real.rpow_add hrpos]
    congr 2
    push_cast
    ring
  have hrM : (r : ℝ) ^ (-M - 1) * r = (r : ℝ) ^ (-M) := by
    rw [← Real.rpow_add_one hrpos.ne']
    congr 1
    ring
  have hrM2 : (r : ℝ) ^ (-M - 2) ≤ (r : ℝ) ^ (-M - 1) :=
    Real.rpow_le_rpow_of_exponent_le hrr (by linarith)
  constructor
  · have hfar : Λ * (N * Real.exp (-ρ * L)) ≤ Real.log r / 8 := by
      have h1 : (r : ℝ) ^ (-M - 2) ≤ (r : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hrr (by linarith)
      have h2 : Λ * (A + 2) ^ 2 * (r : ℝ)⁻¹ ≤ 1 / 8 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hrpos]
        linarith
      calc Λ * (N * Real.exp (-ρ * L)) ≤ Λ * ((A + 2) ^ 2 * (r : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (hNL.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)))
              hΛ.le
        _ = Λ * (A + 2) ^ 2 * (r : ℝ)⁻¹ := by ring
        _ ≤ Real.log r / 8 := by linarith
    have hnear : Λ * (4 * g * Real.exp (-ρ * b) * G) ≤ Real.log r / 8 := by
      have hρb : 32 * Λ * G * (A₁ + 1) ≤ ρ * b := by
        have h1 : 32 * Λ * G * (A₁ + 1) / ρ ≤ (b : ℝ) := by
          rw [hb, Nat.cast_add_one]
          exact (Nat.le_ceil _).trans (by linarith)
        rwa [div_le_iff₀ hρ, mul_comm (b : ℝ)] at h1
      have he : 32 * Λ * G * (A₁ + 1) * Real.exp (-ρ * b) ≤ 1 := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        have := Real.add_one_le_exp (ρ * b)
        linarith
      calc Λ * (4 * g * Real.exp (-ρ * b) * G)
          ≤ Λ * (4 * ((A₁ + 1) * Real.log r) * Real.exp (-ρ * b) * G) := by gcongr
        _ = (32 * Λ * G * (A₁ + 1) * Real.exp (-ρ * b)) * (Real.log r / 8) := by ring
        _ ≤ 1 * (Real.log r / 8) := mul_le_mul_of_nonneg_right he (by linarith)
        _ = Real.log r / 8 := one_mul _
    rw [mul_add]
    linarith
  · have hgexp : (g : ℝ) * Real.exp (-ρ * L) ≤ (A₁ + 1) * (r : ℝ) ^ (-M - 1) := by
      have h1 : (g : ℝ) ≤ (A₁ + 1) * r :=
        hgu.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hrpos.le) (by linarith))
      have h2 : Real.exp (-ρ * L) ≤ (r : ℝ) ^ (-M - 2) :=
        hexpL.trans (Real.rpow_le_rpow_of_exponent_le hrr (by linarith))
      refine (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans_eq ?_
      rw [mul_assoc, mul_comm (r : ℝ), ← Real.rpow_add_one hrpos.ne']
      congr 2
      ring
    have hsum : N * Real.exp (-ρ * L) + 4 * g * Real.exp (-ρ * L) * G ≤
        ((A + 2) ^ 2 + 4 * (A₁ + 1) * G) * (r : ℝ) ^ (-M - 1) := by
      have h1 := hNL.trans (mul_le_mul_of_nonneg_left hrM2 (sq_nonneg (A + 2)))
      have h2 := mul_le_mul_of_nonneg_left hgexp (show 0 ≤ 4 * G by positivity)
      linear_combination h1 + h2
    refine (mul_le_mul_of_nonneg_left hsum hΛ.le).trans ?_
    rw [← hrM, ← mul_assoc, mul_comm ((r : ℝ) ^ (-M - 1))]
    exact mul_le_mul_of_nonneg_right hr1 (by positivity)

end SigmaModel.GapOpeningTails
