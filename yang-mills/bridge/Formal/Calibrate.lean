import Native

/-!
Scalar inversion in the variance scheme. The error starts with the
normalized variance through second order in the inverse represented beta.
None of the calibration constants depend on the measured variance.
-/
set_option autoImplicit false
noncomputable section

namespace YM.HS

/-- The order P and Q entries are respectively the first and second
correction divided by the Gaussian leading variance M. The entries C
and E are the two finite parts in the inverse squared coupling. -/
structure Calibration where
  M : ℕ → ℝ
  P : ℕ → ℝ
  Q : ℕ → ℝ
  C : ℕ → ℝ
  E : ℕ → ℝ
  positive (r : ℕ) : 0 < M r

namespace Calibration

variable (a : Calibration)

def raw (r : ℕ) (B : ℝ) : ℝ := Real.sqrt (a.M r/B)
def h (r : ℕ) := a.E r - 3*a.P r^2/8 + a.Q r/2
def read (r : ℕ) (B : ℝ) : ℝ := a.raw r B + (a.C r + a.P r/2) + a.h r/a.raw r B
def aux (r : ℕ) (γ : ℝ) : ℝ := γ + a.C r + a.E r/γ

structure Bounded (K : ℝ) : Prop where
  one : 1 ≤ K
  P (r : ℕ) : |a.P r| ≤ K
  Q (r : ℕ) : |a.Q r| ≤ K
  C (r : ℕ) : |a.C r| ≤ K
  E (r : ℕ) : |a.E r| ≤ K

def Accurate (r : ℕ) (K γ B : ℝ) : Prop :=
  |γ^2*B/a.M r - 1 - a.P r/γ - a.Q r/γ^2| ≤ K/γ^3

variable {a} {K γ B P Q t u x : ℝ}

private lemma small_terms (hk : 0 ≤ K) (hp : |P| ≤ K) (hq : |Q| ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1) (he : |x - P*t - Q*t^2| ≤ K*t^3) :
    |x - P*t| ≤ 2*K*t^2 ∧ |x| ≤ 3*K*t := by
  have P₁ : |P*t| ≤ K*t := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right hp ht.le
  have Q₁ : |Q*t^2| ≤ K*t^2 := by
    rw [abs_mul,abs_of_pos (sq_pos_of_pos ht)]
    exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
  have he' : K*t^3 ≤ K*t^2 := mul_le_mul_of_nonneg_left
    (by nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg t)]) hk
  have hx : |x-P*t| ≤ 2*K*t^2 := by
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he,abs_le.mp Q₁])
  refine ⟨hx,abs_le.mpr ?_⟩
  have h : K*t^2 ≤ K*t := mul_le_mul_of_nonneg_left (by nlinarith) hk
  constructor <;> linarith [abs_le.mp P₁,abs_le.mp hx]

private lemma radical {p : ℝ} (pos : 0 < p) (e : p^2 = 1+x) (hx : |x| ≤ 1/2) :
    |p-1| ≤ |x| ∧ |p⁻¹-1+x/2-3*x^2/8| ≤ 10*|x|^3 := by
  have h : |p-1| ≤ |x| := by
    conv_rhs => rw [show x = (p-1)*(p+1) by nlinarith,abs_mul,abs_of_pos (by linarith : 0 < p+1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have lo : 1/2 ≤ p := by linarith [abs_le.mp (h.trans hx)]
  have hi : p ≤ 2 := by linarith [abs_le.mp (h.trans hx)]
  have f : (3*p^2+9*p+8)/(8*p) ≤ 10 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have id : p⁻¹-1+x/2-3*x^2/8 = ((3*p^2+9*p+8)/(8*p))*(1-p)^3 := by
    rw [show x = p^2-1 by linarith]
    field_simp
    ring
  refine ⟨h,?_⟩
  rw [id,abs_mul,abs_of_pos (by positivity : 0 < (3*p^2+9*p+8)/(8*p)),abs_pow,abs_sub_comm]
  exact mul_le_mul f (pow_le_pow_left₀ (abs_nonneg _) h 3) (by positivity) (by norm_num)

def invCost (K : ℝ) := 10*(3*K)^3+K/2+3*K^2

private lemma inversion {p : ℝ} (pos : 0 < p) (e : p^2 = 1+x)
    (hk : 0 ≤ K) (hp : |P| ≤ K) (hq : |Q| ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1) (high : 6*K*t ≤ 1)
    (he : |x - P*t - Q*t^2| ≤ K*t^3) :
    |p-1| ≤ 3*K*t ∧
    |p⁻¹-1+P*t/2-(3*P^2/8-Q/2)*t^2| ≤ invCost K*t^3 := by
  obtain ⟨diff,b⟩ := small_terms hk hp hq ht ht' he
  obtain ⟨h,f⟩ := radical pos e (by linarith)
  have sq : |x^2-P^2*t^2| ≤ 8*K^2*t^3 := by
    have H : |x+P*t| ≤ 4*K*t := by
      have u := abs_add_le x (P*t)
      rw [abs_mul,abs_of_pos ht] at u
      linarith [mul_le_mul_of_nonneg_right hp ht.le]
    rw [← mul_pow, sq_sub_sq, abs_mul]
    exact (mul_le_mul H diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have c : |p⁻¹-1+x/2-3*x^2/8| ≤ 10*(3*K)^3*t^3 := by
    rw [mul_assoc, ← mul_pow]
    exact f.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b 3) (by norm_num))
  obtain ⟨s₁,s₂⟩ := abs_le.mp sq
  obtain ⟨e₁,e₂⟩ := abs_le.mp he
  obtain ⟨c₁,c₂⟩ := abs_le.mp c
  refine ⟨h.trans b,abs_le.mpr ?_⟩
  unfold invCost
  constructor
  · linear_combination c₁ + e₂/2 + 3*s₁/8
  · linear_combination c₂ + e₁/2 + 3*s₂/8

def cost (K : ℝ) := invCost K + (2*K+K^2)*(3*K)

lemma cost_nn (hk : 0 ≤ K) : 0 ≤ cost K := by
  unfold cost invCost
  positivity

lemma h_bound (u : a.Bounded K) (r : ℕ) : |a.h r| ≤ 2*K+K^2 := by
  have hh : a.P r ^2 ≤ K^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (u.P r) 2
  unfold h
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg (a.P r),sq_nonneg K,u.one,
    abs_le.mp (u.Q r),abs_le.mp (u.E r)]

/-- Quantitative calibration at a single level. -/
theorem calibrated (u : a.Bounded K) (r : ℕ) (large : 6*K ≤ γ)
    (positive : 0 < B) (e : a.Accurate r K γ B) :
    |a.read r B-a.aux r γ| ≤ cost K/γ^2 := by
  let p := γ/a.raw r B
  let x := γ^2*B/a.M r - 1
  have hk := u.one
  have hg : 0 < γ := by linarith
  have hm := a.positive r
  have h₀ : 0 < a.raw r B := Real.sqrt_pos.mpr (div_pos hm positive)
  have hp : 0 < p := div_pos hg h₀
  have h₁ : p^2 = 1+x := by
    unfold p raw x
    rw [div_pow, Real.sq_sqrt (div_pos hm positive).le]
    field_simp
    ring
  have he : |x - a.P r*γ⁻¹ - a.Q r*(γ⁻¹)^2| ≤ K*(γ⁻¹)^3 := by
    unfold Accurate at e
    simpa only [x,div_eq_mul_inv,inv_pow] using e
  have high : 6*K*γ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one hg]; exact large
  obtain ⟨h,l⟩ := inversion hp h₁ (by linarith : 0 ≤ K) (u.P r) (u.Q r)
    (inv_pos.mpr hg) (inv_le_one_of_one_le₀ (by linarith)) high he
  have f : |γ*(p⁻¹-1+a.P r*γ⁻¹/2-(3*a.P r^2/8-a.Q r/2)*(γ⁻¹)^2)| ≤ invCost K/γ^2 := by
    rw [abs_mul,abs_of_pos hg]
    exact (mul_le_mul_of_nonneg_left l hg.le).trans_eq (by field_simp)
  have j : |a.h r*(p-1)*γ⁻¹| ≤ (2*K+K^2)*(3*K)/γ^2 := by
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hg)]
    have hc : 0 ≤ 2*K+K^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (h_bound u r) h (abs_nonneg _) hc) (inv_pos.mpr hg).le).trans_eq (by ring)
  have id : a.read r B-a.aux r γ =
      γ*(p⁻¹-1+a.P r*γ⁻¹/2-(3*a.P r^2/8-a.Q r/2)*(γ⁻¹)^2) + a.h r*(p-1)*γ⁻¹ := by
    unfold read aux Calibration.h p
    field_simp
    ring
  rw [id,cost,add_div]
  exact (abs_add_le ..).trans (add_le_add f j)

#print axioms calibrated

end Calibration
end YM.HS
