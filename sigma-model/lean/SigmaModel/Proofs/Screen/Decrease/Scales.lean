module
public import SigmaModel.Defs.Cluster.Screening
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The scalar comparisons in L6024 and L6070–L6077. -/

public section

namespace SigmaModel.ScreenDecrease

noncomputable section

/-- Large ratios admit the annular profile and give its logarithm the desired size. -/
theorem large_ratio :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ z ≥ Z,
      Real.exp 1 * 10000 ≤ z ∧
      1 ≤ Real.log (z / 10000) ∧
      1 + Real.log (z ^ 4) ≤ 9 * Real.log (z / 10000) ∧
      Real.log (z / 10000) ≤ z ∧
      16 ≤ z ∧ 4 * Real.exp 2 ≤ z := by
  let Z := (10000 : ℝ) ^ 2 * Real.exp 2
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hZ : (10000 : ℝ) ^ 2 ≤ Z := by
    dsimp [Z]
    nlinarith
  refine ⟨Z, by linarith, fun z hz => ?_⟩
  have hz' : 0 < z := by linarith
  have hzlog : 2 * Real.log 10000 + 2 ≤ Real.log z := by
    have h := Real.log_le_log (by dsimp [Z]; positivity) hz
    rw [Real.log_mul (by norm_num : (10000 : ℝ) ^ 2 ≠ 0) (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp] at h
    simpa using h
  have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10000)
  have ha : 1 ≤ Real.log (z / 10000) := by
    rw [Real.log_div hz'.ne' (by norm_num : (10000 : ℝ) ≠ 0)]
    linarith
  refine ⟨?_, ha, ?_, ?_, by linarith, ?_⟩
  · have h : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    calc
      _ ≤ Z := by dsimp [Z]; nlinarith
      _ ≤ _ := hz
  · rw [Real.log_pow, Real.log_div hz'.ne' (by norm_num : (10000 : ℝ) ≠ 0)]
    norm_num
    linarith
  · rw [Real.log_div hz'.ne' (by norm_num : (10000 : ℝ) ≠ 0)]
    linarith [Real.log_le_sub_one_of_pos hz']
  · exact (by dsimp [Z]; nlinarith : 4 * Real.exp 2 ≤ Z).trans hz

/-- A factorial wave tail absorbs any fixed polynomial loss in the radius. -/
theorem factorial_tail {r : ℝ} {j : ℕ} (hr : 0 ≤ r)
    (hj : 0 < j) (hjr : Real.exp 2 * r ≤ j) :
    (4 * r ^ 2) ^ j / (Nat.factorial (2*j) : ℝ) ≤ Real.exp (-(2*j : ℝ)) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have ha : 2*r ≤ (2*(j : ℝ)) / Real.exp 2 := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    nlinarith
  have h := Real.pow_div_factorial_le_exp (x := 2*(j : ℝ)) (by positivity)
    (2*j)
  have hfac : 0 < (Nat.factorial (2*j) : ℝ) := by positivity
  calc
    _ = (2*r) ^ (2*j) / (Nat.factorial (2*j) : ℝ) := by
      congr 1
      rw [pow_mul]
      norm_num [mul_pow]
    _ ≤ (((2*(j : ℝ)) / Real.exp 2) ^ (2*j)) / (Nat.factorial (2*j) : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) hfac.le
    _ = ((2*(j : ℝ)) ^ (2*j) / (Nat.factorial (2*j) : ℝ)) *
        Real.exp (-(4*j : ℝ)) := by
      rw [div_pow, ← Real.exp_nat_mul]
      rw [Real.exp_neg]
      push_cast
      ring_nf
    _ ≤ Real.exp (2*(j : ℝ)) * Real.exp (-(4*j : ℝ)) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


/-- The factorial remainder times the polynomial bound for the score is uniformly small. -/
theorem tail_budget (K β r h v a : ℝ) (hK : 0 < K) (hβ : 0 ≤ β)
    (hr : 0 ≤ r) (hh : 1 ≤ h) (hv : 0 ≤ v) (hvh : v ≤ h)
    (ha : 0 ≤ a) (hah : a ≤ h) (hβh : β ≤ K*h)
    (hj : Real.exp 2 * r ≤ (⌊h⌋₊ : ℝ))
    (hjh : h ≤ 2*(⌊h⌋₊ : ℝ)) :
    ((4*r^2)^⌊h⌋₊ / (Nat.factorial (2*⌊h⌋₊) : ℝ))^2 * β^3 * v^4 * a ≤
      (K^3 * (2:ℝ)^8 * (Nat.factorial 8 : ℝ)) := by
  let j := ⌊h⌋₊
  have hj' : 0 < j := by
    have h : (0 : ℝ) < j := by linarith
    exact_mod_cast h
  have hj₀ : (0 : ℝ) ≤ j := by positivity
  have ht := factorial_tail hr hj' hj
  have hpow : (j : ℝ)^8 ≤ (Nat.factorial 8 : ℝ)*Real.exp j := by
    have h := Real.pow_div_factorial_le_exp (x := (j : ℝ)) hj₀ 8
    exact (div_le_iff₀ (by positivity)).mp h |>.trans_eq (mul_comm _ _)
  have hdec : Real.exp (-(2*(j : ℝ)))^2 * Real.exp j ≤ 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by push_cast; linarith)
  calc
    _ ≤ Real.exp (-(2*(j : ℝ)))^2 * (K*h)^3 * h^4 * h := by
      gcongr
    _ = K^3 * Real.exp (-(2*(j : ℝ)))^2 * h^8 := by ring
    _ ≤ K^3 * Real.exp (-(2*(j : ℝ)))^2 * (2*(j : ℝ))^8 := by gcongr
    _ = K^3 * 2^8 * Real.exp (-(2*(j : ℝ)))^2 * (j : ℝ)^8 := by ring
    _ ≤ K^3 * 2^8 * Real.exp (-(2*(j : ℝ)))^2 *
        ((Nat.factorial 8 : ℝ)*Real.exp j) := by gcongr
    _ = (K^3*2^8*(Nat.factorial 8 : ℝ)) *
        (Real.exp (-(2*(j : ℝ)))^2 * Real.exp j) := by ring
    _ ≤ _ := by exact mul_le_of_le_one_right (by positivity) hdec


/-- All scale inequalities needed to use the annular profile and the wave estimate. -/
theorem radii_comparison {r z : ℝ} (hr : 1 ≤ r) (hz : 16 ≤ z)
    (he : 4*Real.exp 2 ≤ z) {a : ℝ} (ha : 1 ≤ a) (haz : a ≤ z) :
    let h := r*z^2
    let v := r*z
    let S := r*z^4
    1 ≤ h ∧ 1 ≤ v ∧ v ≤ h ∧ a ≤ h ∧
      4*v+10+2*r ≤ h ∧ r/h ≤ 1/a ∧ v/h ≤ 1/a ∧ h/S ≤ 1/a ∧
      Real.exp 2*r ≤ (⌊h⌋₊ : ℝ) ∧ h ≤ 2*(⌊h⌋₊ : ℝ) := by
  intro h v S
  have hz0 : 0 < z := by linarith
  have hr0 : 0 < r := by linarith
  have hz2 : z ≤ z^2 := by nlinarith
  have hh : 2 ≤ h := by
    dsimp [h]
    calc
      2 ≤ z^2 := by nlinarith
      _ ≤ r*z^2 := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg z)]
  have hv : 1 ≤ v := by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_right hr hz0.le]
  have hvh : v ≤ h := mul_le_mul_of_nonneg_left hz2 hr0.le
  have hzh : z^2 ≤ h := by
    dsimp [h]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (sq_nonneg z)
  have hah : a ≤ h := haz.trans (hz2.trans hzh)
  have hstrip : 4*v+10+2*r ≤ h := by
    have hs : 4*z+12 ≤ z^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hs hr0.le
    dsimp [v,h]
    nlinarith
  have hjh : h ≤ 2*(⌊h⌋₊ : ℝ) := by
    have hfloor := Nat.lt_floor_add_one h
    linarith
  have hj : Real.exp 2*r ≤ (⌊h⌋₊ : ℝ) := by
    have he' : 2*Real.exp 2 ≤ z^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left he' hr0.le
    change h ≤ _ at hjh
    dsimp [h] at hjh
    linarith
  refine ⟨by linarith,hv,hvh,hah,hstrip,?_,?_,?_,hj,hjh⟩
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    exact (mul_le_mul_of_nonneg_left (haz.trans hz2) hr0.le).trans_eq (by dsimp [h]; ring)
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    dsimp [v,h]
    nlinarith [mul_le_mul_of_nonneg_left haz (mul_nonneg hr0.le hz0.le)]
  · apply (div_le_div_iff₀ (by dsimp [S]; positivity) (by linarith)).mpr
    dsimp [S,h]
    exact (mul_le_mul_of_nonneg_left (haz.trans hz2)
      (mul_nonneg hr0.le (sq_nonneg z))).trans_eq (by ring)


/-- The square of the wave-tail coefficient in the averaged budget. -/
theorem discarded_tail_sq {K D β r h v a N M O : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hβ : 0 < β) (hr : 0 ≤ r) (hh : 1 ≤ h)
    (hv : 0 ≤ v) (hvh : v ≤ h) (ha : 0 < a) (hah : a ≤ h)
    (hβh : β ≤ K*h) (hj : Real.exp 2*r ≤ (⌊h⌋₊ : ℝ))
    (hjh : h ≤ 2*(⌊h⌋₊ : ℝ)) (hN : 0 ≤ N) (hM : 1 ≤ M)
    (hO₀ : 0 ≤ O) (hO : O ≤ D*β*v^2*√N) :
    ((4*r^2)^⌊h⌋₊/(Nat.factorial (2*⌊h⌋₊) : ℝ)*O)^2 ≤
      D^2*(K^3*2^8*(Nat.factorial 8 : ℝ))*(M*N/β)/a := by
  let tail := (4*r^2)^⌊h⌋₊/(Nat.factorial (2*⌊h⌋₊) : ℝ)
  have htail : 0 ≤ tail := by dsimp [tail]; positivity
  have hb := tail_budget K β r h v a hK hβ.le hr hh hv hvh ha.le hah hβh hj hjh
  change tail^2*β^3*v^4*a ≤ _ at hb
  calc
    _ ≤ (tail*(D*β*v^2*√N))^2 := by
      change (tail*O)^2 ≤ _
      exact pow_le_pow_left₀ (mul_nonneg htail hO₀)
        (mul_le_mul_of_nonneg_left hO htail) 2
    _ = D^2*(tail^2*β^3*v^4*a)*(N/β/a) := by
      simp only [mul_pow, Real.sq_sqrt hN]
      field_simp [hβ.ne',ha.ne']
    _ ≤ D^2*(K^3*2^8*(Nat.factorial 8 : ℝ))*(N/β/a) := by
      gcongr
    _ ≤ _ := by
      rw [show D^2*(K^3*2^8*(Nat.factorial 8 : ℝ))*(M*N/β)/a =
          D^2*(K^3*2^8*(Nat.factorial 8 : ℝ))*(M*N/β/a) by ring]
      gcongr
      simpa using mul_le_mul_of_nonneg_right hM hN


/-- Scale comparisons in the notation of the annular profile. -/
theorem annulus_geometry {r S h z : ℝ} (hr : 1 ≤ r) (hhEq : h = r*z^2)
    (hSEq : S = r*z^4)
    (hzu : Real.exp 1*10000 ≤ z) (haz : 1 ≤ Real.log (z/10000))
    (hdlog : 1+Real.log (z^4) ≤ 9*Real.log (z/10000))
    (haz' : Real.log (z/10000) ≤ z) (hz16 : 16 ≤ z) (hze : 4*Real.exp 2 ≤ z) :
    let u := screenProfileInner r (1/100)
    let v := r*z
    let a := screenProfileLog u v
    0 < u ∧ Real.exp 1*u ≤ v ∧ 1 ≤ a ∧
      1+Real.log (S/r) ≤ 9*a ∧ 1 ≤ h ∧ 1 ≤ v ∧ v ≤ h ∧ a ≤ h ∧
      4*v+10+2*r ≤ h ∧ r/h ≤ 1/a ∧ v/h ≤ 1/a ∧ h/S ≤ 1/a ∧
      Real.exp 2*r ≤ (⌊h⌋₊ : ℝ) ∧ h ≤ 2*(⌊h⌋₊ : ℝ) := by
  intro u v a
  have hr' : 0 < r := by linarith
  have huEq : u = 10000*r := by dsimp [u,screenProfileInner]; ring
  have haEq : a = Real.log (z/10000) := by
    dsimp [a,screenProfileLog,v]
    rw [huEq]
    congr 1
    field_simp [hr'.ne']
  have ha : 1 ≤ a := by rw [haEq]; exact haz
  have hu : 0 < u := by rw [huEq]; positivity
  have hv : Real.exp 1*u ≤ v := by
    rw [huEq]
    calc
      _ = (Real.exp 1*10000)*r := by ring
      _ ≤ z*r := mul_le_mul_of_nonneg_right hzu hr'.le
      _ = v := mul_comm _ _
  have hd : 1+Real.log (S/r) ≤ 9*a := by
    rw [haEq,hSEq,mul_div_cancel_left₀ _ hr'.ne']
    exact hdlog
  have h := radii_comparison hr hz16 hze ha (by rw [haEq]; exact haz')
  dsimp only at h
  rw [← hhEq, ← hSEq] at h
  exact ⟨hu,hv,ha,hd,h⟩

end

end SigmaModel.ScreenDecrease
