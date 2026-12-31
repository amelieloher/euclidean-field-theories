module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.Momentum

/-!
# The two prediction inductions

The early and late ranges in Proposition 8.22, paper lines 2684–2690.
-/

namespace Phi44.Proofs

/-- Iterate the prediction bound before and after the wavelength reaches
the scale of the blocks. -/
public theorem exports_prediction_iterate {b : ℕ} (hb : 2 ≤ b) {K A B D : ℝ}
    (hK : 1 ≤ K) (hKb : 3 * K ≤ (b : ℝ) ^ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) {p X : ℝ} (_hp : 0 ≤ p) (_hX : 0 ≤ X)
      (u g : ℕ → ℝ),
      (∀ j ≤ n, 0 ≤ g j) → (u 0 ≤ D * g 0) →
      (∀ j < n, g j / 2 ≤ g (j + 1)) →
      (∀ i ≤ n, ∀ j ≤ n, i ≤ j → g j ≤ B * g i) →
      (∀ j < n, (b : ℝ) ^ j * p ≤ 2 →
        u (j + 1) ≤ (3 * K / (4 * b)) * u j + A * (b : ℝ) ^ j * g j) →
      (∀ j < n, 0 < p → u (j + 1) ≤ (3 * K / (4 * b)) * u j +
        A * g j * X * (((b : ℝ) ^ j * p)⁻¹) ^ 2) →
      (0 < p → momentumLevel b p ≤ n → (b : ℝ) ^ momentumLevel b p ≤ D * X) →
      (∀ m ≤ n, (b : ℝ) ^ m * p ≤ 2 → u m ≤ C * (b : ℝ) ^ m * g m) ∧
        ∀ m ≤ n, 0 < p → momentumLevel b p ≤ m →
          u m ≤ C * g (momentumLevel b p) * (K / b) ^ (m - momentumLevel b p) * X := by
  let a := 3 * K / (4 * b)
  let d := 1 + D + 4 * A / b
  let C := d * D + d + (4 * b / K) * (A * B * (b : ℝ) ^ 2)
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hk₀ : 0 < K := (by norm_num : (0 : ℝ) < 1).trans_le hK
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : d ≤ C := by
    dsimp only [C]
    have h₁ := mul_nonneg hd.le hD
    have h₂ : 0 ≤ (4 * (b : ℝ) / K) * (A * B * (b : ℝ) ^ 2) := by positivity
    linarith only [h₁, h₂]
  refine ⟨C, hd.trans_le hC, ?_⟩
  intro n p X hp hX u g hg h₀ hgStep hgMono hEarly hLate hSize
  have ha₁ : a ≤ (b : ℝ) / 4 := by
    dsimp only [a]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * b)).mpr
    convert hKb using 1
    ring
  have ha₂ : a * d + A ≤ d * ((b : ℝ) / 2) := by
    have hh := mul_le_mul_of_nonneg_right ha₁ hd.le
    have hA' : A ≤ ((b : ℝ) / 4) * d := by
      have hh' : A = ((b : ℝ) / 4) * (4 * A / b) := by field_simp [hb₀.ne']
      rw [hh']
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + D)) (by positivity)
    linarith only [hh, hA']
  have hE (m : ℕ) (hm : m ≤ n) (hsmall : (b : ℝ) ^ m * p ≤ 2) :
      u m ≤ d * (b : ℝ) ^ m * g m := by
    induction m with
    | zero =>
      rw [pow_zero, mul_one]
      have hDd : D ≤ d := by dsimp only [d]; linarith only [show 0 ≤ 4 * A / b by positivity]
      exact h₀.trans (mul_le_mul_of_nonneg_right hDd (hg 0 (Nat.zero_le n)))
    | succ m ih =>
      have hm' : m < n := by omega
      have hsm := (exports_wavelength_mono (by omega : 1 ≤ b) hp (Nat.le_succ m)).trans hsmall
      specialize ih (by omega) hsm
      calc
        _ ≤ a * u m + A * (b : ℝ) ^ m * g m := hEarly m hm' hsm
        _ ≤ a * (d * (b : ℝ) ^ m * g m) + A * (b : ℝ) ^ m * g m :=
          add_le_add (mul_le_mul_of_nonneg_left ih ha) le_rfl
        _ = (a * d + A) * ((b : ℝ) ^ m * g m) := by ring
        _ ≤ (d * ((b : ℝ) / 2)) * ((b : ℝ) ^ m * g m) :=
          mul_le_mul_of_nonneg_right ha₂ (mul_nonneg (pow_nonneg hb₀.le _) (hg m (by omega)))
        _ = d * (b : ℝ) ^ (m + 1) * (g m / 2) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hgStep m hm') (by positivity)
  refine ⟨fun m hm hsm => (hE m hm hsm).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (hg m hm)), ?_⟩
  intro m hm hp₀ hi
  let i := momentumLevel b p
  let H := A * B * (b : ℝ) ^ 2
  have hiN : i ≤ n := hi.trans hm
  have hbase : u i ≤ d * (b : ℝ) ^ i * g i := by
    by_cases h : p < (b : ℝ)⁻¹
    · exact hE i hiN ((momentumLevel_mul_lt_one hb hp₀ h).le.trans (by norm_num))
    · have hzero : i = 0 := momentumLevel_eq_zero b (le_of_not_gt h)
      rw [hzero, pow_zero, mul_one]
      have hD' : D ≤ d := by dsimp only [d]; linarith only [show 0 ≤ 4 * A / b by positivity]
      exact h₀.trans (mul_le_mul_of_nonneg_right hD' (hg 0 (Nat.zero_le n)))
  have hStart : u i ≤ C * g i * X := by
    have hh : d * D ≤ C := le_add_of_nonneg_right (by positivity) |>.trans' (le_add_of_nonneg_right hd.le)
    exact hbase.trans (calc
      d * (b : ℝ) ^ i * g i ≤ d * (D * X) * g i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSize hp₀ hiN) hd.le) (hg i hiN)
      _ = (d * D) * g i * X := by ring
      _ ≤ C * g i * X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (hg i hiN)) hX)
  have hCoeff : H ≤ (K / (4 * b)) * C := by
    have hh : (4 * (b : ℝ) / K) * H ≤ C := le_add_of_nonneg_left (by positivity)
    have he : (K / (4 * b)) * ((4 * (b : ℝ) / K) * H) = H := by field_simp [hb₀.ne', hk₀.ne']
    rw [← he]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hrate : (b : ℝ)⁻¹ ^ 2 ≤ K / b := by
    have hbb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hInv : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbb
    calc
      _ ≤ (b : ℝ)⁻¹ := by rw [pow_two]; exact mul_le_of_le_one_left (by positivity) hInv
      _ ≤ _ := by rw [← one_div]; exact div_le_div_of_nonneg_right hK hb₀.le
  have hLate' (j : ℕ) (hj : i ≤ j) (hjn : j < n) :
      u (j + 1) ≤ a * u j + H * g i * X * ((b : ℝ)⁻¹ ^ 2) ^ (j - i) := by
    have hw := exports_momentumLevel_lower hb hp₀ hj
    have hpw : 0 < (b : ℝ) ^ (j - i) / b := by positivity
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (((b : ℝ) ^ j * p)⁻¹))
      (inv_anti₀ hpw hw) 2
    have hform : ((b : ℝ) ^ (j - i) / b)⁻¹ ^ 2 =
        (b : ℝ) ^ 2 * ((b : ℝ)⁻¹ ^ 2) ^ (j - i) := by
      rw [inv_div, div_pow, div_eq_mul_inv, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm 2]
    have hg' := hgMono i hiN j hjn.le hj
    refine (hLate j hjn hp₀).trans (add_le_add_right ?_ _)
    rw [hform] at hsq
    calc
      _ ≤ A * (B * g i) * X * ((b : ℝ) ^ 2 * ((b : ℝ)⁻¹ ^ 2) ^ (j - i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' hA) hX) hsq
          (by positivity) (by positivity [hg i hiN])
      _ = _ := by dsimp only [H]; ring
  have hI (l : ℕ) (hl : i + l ≤ n) : u (i + l) ≤ C * g i * (K / b) ^ l * X := by
    induction l with
    | zero => simpa only [Nat.add_zero, pow_zero, mul_one] using hStart
    | succ l ih =>
      have hl' : i + l < n := by omega
      have hie : i + l - i = l := by omega
      have hstep := hLate' (i + l) (by omega) hl'
      rw [hie] at hstep
      calc
        _ ≤ a * u (i + l) + H * g i * X * ((b : ℝ)⁻¹ ^ 2) ^ l := hstep
        _ ≤ a * (C * g i * (K / b) ^ l * X) +
            (K / (4 * b) * C) * g i * X * (K / b) ^ l :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hl'.le) ha)
            (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (hg i hiN)) hX)
              (pow_le_pow_left₀ (by positivity) hrate l) (by positivity) (by positivity [hg i hiN]))
        _ = _ := by rw [pow_succ]; dsimp only [a]; field_simp [hb₀.ne']; ring
  have hh := hI (m - i) (by omega)
  rwa [Nat.add_sub_of_le hi] at hh

end Phi44.Proofs
