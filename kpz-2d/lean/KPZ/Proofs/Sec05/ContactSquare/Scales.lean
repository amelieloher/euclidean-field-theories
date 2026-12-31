module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scale choices for the contact square

The exponents in Step 2 of the proof of Proposition 5.13 leave room for the power of the
logarithm and for the volume of the localized box.
-/

namespace KPZ.ContactSquare

private theorem log_power_le (p : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : ℝ}, 0 < D → D ≤ 1 →
      (1 + |Real.log (Real.sqrt D)|) ^ p ≤ C * D ^ (-b) := by
  let C := (b⁻¹) ^ p * (p.factorial : ℝ) * Real.exp b
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro D hD hD₁
  have hdlog := Real.log_nonpos hD.le hD₁
  have hnorm : |Real.log (Real.sqrt D)| ≤ -Real.log D := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hD, abs_of_nonpos (by linarith)]
    linarith
  let x := b * (1 - Real.log D)
  have hx : 0 ≤ x := mul_nonneg hb.le (by linarith)
  have hxp := (div_le_iff₀ (by exact_mod_cast p.factorial_pos)).1
    (Real.pow_div_factorial_le_exp x hx p)
  have he : Real.exp x = Real.exp b * D ^ (-b) := by
    unfold x
    rw [mul_sub, mul_one, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hD]
    congr 2
    ring
  calc
    _ ≤ (1 - Real.log D) ^ p :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = b⁻¹ ^ p * x ^ p := by
      rw [← mul_pow]
      unfold x
      rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
    _ ≤ b⁻¹ ^ p * (Real.exp x * (p.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hxp (by positivity)
    _ = _ := by rw [he]; unfold C; ring

/-- Choose the mesh exponent and the cutoff threshold. The same choice bounds the
exceptional region and the separated-region errors after absorbing logarithms. -/
public theorem exists_contact_scales (k K p : ℕ) (hk : 2 ≤ k) (hK : K ≤ k + k)
    {ω G₀ : ℝ} (hω : 0 < ω) :
    ∃ a κ D₀ C : ℝ, 0 < a ∧ 24 * (k : ℝ) * a ≤ κ ∧ 0 < D₀ ∧ 0 ≤ C ∧
    ∀ D, 0 < D → D ≤ D₀ →
    let T := D ^ a
    let r := Real.sqrt D
    let R := 3 * D ^ (-a)
    let ρ := 2 * D
    0 < T ∧ T ≤ 1 ∧ r ^ 2 ≤ T / 2 ∧ 0 < ρ ∧ ρ ≤ r ∧ r ≤ 1 / 16 ∧
      1 ≤ R ∧ r * R ≤ 1 ∧ D ≤ 1 / 8 ∧ 2 * (9 / 8 * D) < 1 ∧
      2 * D ^ (-a) + ρ / 2 ≤ R ∧
      T⁻¹ ^ (k + k) * R ^ (2 * K) *
        (r + (1 + |Real.log r|) ^ p * ((ρ / r) ^ ω +
          (2 * max G₀ 0 * D ^ (-(2 * a)) + 1 + R) * ρ)) ≤ C * D ^ κ := by
  let θ := min ω 1
  have hθ : 0 < θ := lt_min hω zero_lt_one
  have hθ₁ : θ ≤ 1 := min_le_right _ _
  have hθω : θ ≤ ω := min_le_left _ _
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let a := θ / (96 * (k : ℝ))
  have ha : 0 < a := by dsimp only [a]; positivity
  have haeq : (k : ℝ) * a = θ / 96 := by dsimp only [a]; field_simp
  have ha₁ : a ≤ 1 / 192 := by
    exact (div_le_iff₀ (by positivity : 0 < 96 * (k : ℝ))).mpr
      (by linarith [hθ₁, hkR])
  let D₀ := min (1 / 256 : ℝ)
    (min ((1 / 2 : ℝ) ^ (1 - a)⁻¹) ((1 / 3 : ℝ) ^ (1 / 2 - a)⁻¹))
  have hD₀ : 0 < D₀ := by dsimp only [D₀]; positivity
  obtain ⟨C₁, hC₁, hlog⟩ := log_power_le p (b := θ / 8) (by positivity)
  let A := 2 ^ θ + 4 * max G₀ 0 + 8
  let C := 3 ^ (2 * K) * (1 + C₁ * A)
  refine ⟨a, θ / 4, D₀, C, ha, ?_, hD₀, by dsimp only [C, A]; positivity, ?_⟩
  · rw [mul_assoc, haeq]
    linarith
  intro D hD hDcut T r R ρ
  have hDsmall := hDcut.trans (min_le_left _ _)
  have hD₁ : D ≤ 1 := by linarith
  have hT : 0 < T := Real.rpow_pos_of_pos hD _
  have hT₁ : T ≤ 1 := Real.rpow_le_one hD.le hD₁ ha.le
  have hr : 0 < r := Real.sqrt_pos.mpr hD
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hr₂ : r ^ 2 = D := Real.sq_sqrt hD.le
  have hρr : ρ ≤ r := by
    apply (sq_le_sq₀ hρ.le hr.le).mp
    rw [hr₂]
    dsimp only [ρ]
    nlinarith [mul_nonneg hD.le (show 1 / 256 - D ≥ 0 by linarith)]
  have hr₁ : r ≤ 1 / 16 := by
    apply (sq_le_sq₀ hr.le (by norm_num)).mp
    rw [hr₂]
    linarith
  have hDneg : 1 ≤ D ^ (-a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hD hD₁ (neg_nonpos.mpr ha.le)
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hq₁ : 0 < 1 - a := by linarith
  have hq₂ : 0 < 1 / 2 - a := by linarith
  have hsmall₁ : D ^ (1 - a) ≤ 1 / 2 := by
    have hh := Real.rpow_le_rpow hD.le (hDcut.trans ((min_le_right _ _).trans (min_le_left _ _))) hq₁.le
    rwa [Real.rpow_inv_rpow (by norm_num) hq₁.ne'] at hh
  have hsmall₂ : D ^ (1 / 2 - a) ≤ 1 / 3 := by
    have hh := Real.rpow_le_rpow hD.le (hDcut.trans ((min_le_right _ _).trans (min_le_right _ _))) hq₂.le
    rwa [Real.rpow_inv_rpow (by norm_num) hq₂.ne'] at hh
  have hrT : r ^ 2 ≤ T / 2 := by
    rw [hr₂]
    have he : D ^ (1 - a) = D / T := by
      rw [Real.rpow_sub hD, Real.rpow_one]
    rw [he] at hsmall₁
    exact (div_le_iff₀ hT).mp hsmall₁ |>.trans_eq (by ring)
  have hrR : r * R ≤ 1 := by
    dsimp only [r, R]
    rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hD, ← sub_eq_add_neg]
    linarith
  refine ⟨hT, hT₁, hrT, hρ, hρr, hr₁, hR, hrR, by linarith, by linarith,
    by dsimp only [R, ρ]; linarith, ?_⟩
  have hrr : r ≤ D ^ (θ / 2) := by
    rw [show r = D ^ (1 / 2 : ℝ) by exact Real.sqrt_eq_rpow D]
    exact Real.rpow_le_rpow_of_exponent_ge hD hD₁ (by linarith)
  have hρratio : ρ / r = 2 * D ^ (1 / 2 : ℝ) := by
    have hh : D / r = r := (div_eq_iff hr.ne').mpr (by rw [← sq, hr₂])
    dsimp only [ρ]
    rw [mul_div_assoc, hh]
    exact congrArg (fun x : ℝ => 2 * x) (Real.sqrt_eq_rpow D)
  have hosc : (ρ / r) ^ ω ≤ 2 ^ θ * D ^ (θ / 2) := by
    have hh := Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hr)
      ((div_le_one₀ hr).2 hρr) hθω
    apply hh.trans_eq
    rw [hρratio, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD.le _),
      ← Real.rpow_mul hD.le]
    congr 2
    ring
  have hL : (2 * max G₀ 0 * D ^ (-(2 * a)) + 1 + R) * ρ ≤
      (4 * max G₀ 0 + 8) * D ^ (θ / 2) := by
    have hcomp (b c : ℝ) (hb : 0 ≤ b) (hbc : c ≤ 2 * a) :
        b * D ^ (-c) * ρ ≤ 2 * b * D ^ (θ / 2) := by
      dsimp only [ρ]
      rw [show b * D ^ (-c) * (2 * D) = (2 * b) * (D ^ (-c) * D) by ring,
        show D ^ (-c) * D = D ^ (-c + 1) by rw [Real.rpow_add hD, Real.rpow_one]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hD hD₁
        (by linarith)) (by positivity)
    have h₁ := hcomp (2 * max G₀ 0) (2 * a) (by positivity) le_rfl
    have h₂ := hcomp 1 0 zero_le_one (by linarith)
    have h₃ := hcomp 3 a (by norm_num) (by linarith)
    simp only [neg_zero, Real.rpow_zero, mul_one] at h₂
    dsimp only [R]
    nlinarith only [h₁, h₂, h₃]
  have hV : T⁻¹ ^ (k + k) * R ^ (2 * K) ≤ 3 ^ (2 * K) * D ^ (-(θ / 16)) := by
    have he : T⁻¹ ^ (k + k) * R ^ (2 * K) =
        3 ^ (2 * K) * D ^ ((-a) * ((k + k : ℕ) + (2 * K : ℕ))) := by
      dsimp only [T, R]
      rw [← Real.rpow_neg hD.le, mul_pow, ← Real.rpow_mul_natCast hD.le, ← Real.rpow_mul_natCast hD.le]
      rw [mul_left_comm, ← Real.rpow_add hD]
      congr 2
      push_cast
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hD hD₁ _) (by positivity)
    have hK' : (K : ℝ) ≤ (k : ℝ) + k := by exact_mod_cast hK
    have h := mul_le_mul_of_nonneg_right hK' ha.le
    push_cast
    nlinarith only [h, haeq]
  have hlog' := hlog hD hD₁
  have hW : r + (1 + |Real.log r|) ^ p * ((ρ / r) ^ ω +
      (2 * max G₀ 0 * D ^ (-(2 * a)) + 1 + R) * ρ) ≤
      (1 + C₁ * A) * D ^ (θ / 2 - θ / 8) := by
    have hsum : (ρ / r) ^ ω +
        (2 * max G₀ 0 * D ^ (-(2 * a)) + 1 + R) * ρ ≤ A * D ^ (θ / 2) := by
      dsimp only [A]
      linarith only [hosc, hL]
    calc
      _ ≤ D ^ (θ / 2) + (C₁ * D ^ (-(θ / 8))) * (A * D ^ (θ / 2)) := by
        exact add_le_add hrr (mul_le_mul hlog' hsum (by positivity) (by positivity))
      _ = D ^ (θ / 2) + C₁ * A * D ^ (θ / 2 - θ / 8) := by
        rw [show θ / 2 - θ / 8 = -(θ / 8) + θ / 2 by ring, Real.rpow_add hD]
        ring
      _ ≤ _ := by
        rw [add_mul, one_mul]
        have hh : D ^ (θ / 2) ≤ D ^ (θ / 2 - θ / 8) :=
          Real.rpow_le_rpow_of_exponent_ge hD hD₁ (by linarith)
        linarith only [hh]
  calc
    _ ≤ (3 ^ (2 * K) * D ^ (-(θ / 16))) * ((1 + C₁ * A) * D ^ (θ / 2 - θ / 8)) :=
      mul_le_mul hV hW (by positivity) (by positivity)
    _ = C * D ^ (-(θ / 16) + (θ / 2 - θ / 8)) := by
      rw [Real.rpow_add hD]
      unfold C
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hD hD₁ (by linarith))
      (by dsimp only [C, A]; positivity)

end KPZ.ContactSquare
