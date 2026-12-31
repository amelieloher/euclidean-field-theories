module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Scalar geometric iteration for the spread estimate, P2:L1370–1379. -/

public section

namespace SigmaModel.Replace

/-- If a bound holds on the last geometric interval and propagates inward by a factor
m, it holds down to the initial radius. -/
theorem geometric_inward_bound {A G : ℝ → ℝ} {a L m : ℝ}
    (ha : 0 < a) (hm : 1 < m)
    (hend : ∀ l, a ≤ l → l ≤ L → L < m * l → A l ≤ G l)
    (hstep : ∀ l, a ≤ l → m * l ≤ L → A (m * l) ≤ G (m * l) → A l ≤ G l) :
    ∀ l, a ≤ l → l ≤ L → A l ≤ G l := by
  have aux : ∀ n : ℕ, ∀ l, a ≤ l → l ≤ L → L < m ^ n * l → A l ≤ G l := by
    intro n
    induction n with
    | zero =>
      intro l _ hl hn
      simp at hn
      linarith
    | succ n ih =>
      intro l hal hl hn
      by_cases h : L < m * l
      · exact hend l hal hl h
      · have hlpos : 0 < l := ha.trans_le hal
        have hml : l ≤ m * l := by nlinarith
        apply hstep l hal (le_of_not_gt h)
        apply ih (m * l) (hal.trans hml) (le_of_not_gt h)
        simpa only [pow_succ, mul_assoc] using hn
  intro l hal hl
  have hlpos : 0 < l := ha.trans_le hal
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L / l) hm
  exact aux n l hal hl ((div_lt_iff₀ hlpos).mp hn)


/-- A fixed exponential rate admits an inverse-cubic majorant on positive radii. -/
theorem exp_neg_mul_le_inv_cube {η l : ℝ} (hη : 0 < η) (hl : 0 < l) :
    Real.exp (-η * l) ≤ (6 / η ^ 3) / l ^ 3 := by
  have h := Real.pow_div_factorial_le_exp (η*l) (by positivity) 3
  norm_num [Nat.factorial] at h
  have hprod : (η*l)^3 * Real.exp (-(η*l)) ≤ 6 := by
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(η*l))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    linarith
  rw [neg_mul]
  apply (le_div_iff₀ (by positivity : 0 < l^3)).2
  apply (le_div_iff₀ (by positivity : 0 < η^3)).2
  calc
    _ = (η*l)^3 * Real.exp (-(η*l)) := by ring
    _ ≤ _ := hprod


/-- Each term of the inward barrier decays at least as fast as the power rho. -/
private theorem budget_scale {u l m ρ e D : ℝ} (hu : 0 ≤ u) (hl : 0 < l)
    (hm : 1 ≤ m) (hρ₁ : ρ ≤ 1) (he : 0 ≤ e) (hD : 0 ≤ D) :
    m ^ ρ * ((u / (m*l)) ^ ρ + e / (m*l) + D / (m*l)^3) ≤
      (u/l)^ρ + e/l + D/l^3 := by
  have hmpos : 0 < m := by linarith
  have hp : m ^ ρ ≤ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le hm hρ₁
  have hp3 : m ^ ρ ≤ m^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num; linarith)
  have h₁ : m ^ ρ * (u / (m*l)) ^ ρ = (u/l)^ρ := by
    rw [show u / (m*l) = (u/l)/m by ring, Real.div_rpow (by positivity) hmpos.le]
    field_simp
  have h₂ : m ^ ρ * (e / (m*l)) ≤ e/l := calc
    _ ≤ m * (e / (m*l)) := by gcongr
    _ = _ := by field_simp
  have h₃ : m ^ ρ * (D / (m*l)^3) ≤ D/l^3 := calc
    _ ≤ m^3 * (D / (m*l)^3) := by gcongr
    _ = _ := by field_simp
  calc
    _ = m ^ ρ * (u / (m*l)) ^ ρ + m ^ ρ * (e / (m*l)) +
        m ^ ρ * (D / (m*l)^3) := by ring
    _ ≤ _ := by linarith


private theorem power_error_le {u ρ l r : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hρ : 0 < ρ) (hl : 0 < l) (hlr : l ≤ r) (hcut : r*u ≤ u^(2*ρ)) :
    (r*u)^(5/3:ℝ) ≤ (u/l)^ρ := by
  have hr : 0 < r := hl.trans_le hlr
  have hpow : u^(2*ρ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu hu1 (show 0 ≤ 2*ρ by positivity)
  have hlu : l*u ≤ 1 := (mul_le_mul_of_nonneg_right hlr hu.le).trans (hcut.trans hpow)
  have hsq : u^2 ≤ u/l := (le_div_iff₀ hl).2 (by nlinarith [mul_le_mul_of_nonneg_left hlu hu.le])
  calc
    _ ≤ (u^(2*ρ))^(5/3:ℝ) := Real.rpow_le_rpow (by positivity) hcut (by norm_num)
    _ ≤ u^(2*ρ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge
        (Real.rpow_pos_of_pos hu _) hpow (show (1:ℝ) ≤ 5/3 by norm_num)
    _ = (u^2)^ρ := by rw [Real.rpow_mul hu.le, Real.rpow_two]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hsq hρ.le


/-- The power barrier for a recursion with an inverse-radius, small power and exponential
error. The recursion coefficient is at most half the power rescaling factor. -/
theorem inward_power_bound {A : ℝ → ℝ} {a L u m ρ ε η H : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hm : 1 < m)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 < η) (hH : 0 ≤ H)
    (hL : L*u ≤ u^(2*ρ))
    (hend : ∀ l, a ≤ l → l ≤ L → L < m*l → A l ≤ H * (u/l)^ρ)
    (hstep : ∀ l, a ≤ l → m*l ≤ L →
      A l ≤ m^ρ/2 * A (m*l) +
        H/2 * (ε^2/(m*l) + (m*l*u)^(5/3:ℝ) + Real.exp (-η*(m*l)))) :
    ∀ l, a ≤ l → l ≤ L →
      A l ≤ H * ((u/l)^ρ + ε^2/l + (6/η^3)/l^3) := by
  let D := 6/η^3
  let G := fun l : ℝ => H * ((u/l)^ρ + ε^2/l + D/l^3)
  apply geometric_inward_bound (G := G) ha hm
  · intro l hal hl hml
    have hlpos := ha.trans_le hal
    have hD : 0 ≤ D := by dsimp [D]; positivity
    unfold G
    apply (hend l hal hl hml).trans
    apply mul_le_mul_of_nonneg_left _ hH
    linarith [show 0 ≤ ε^2/l by positivity, show 0 ≤ D/l^3 by positivity]
  · intro l hal hml hind
    have hl := ha.trans_le hal
    have hmlpos : 0 < m*l := by positivity
    have hle : l ≤ m*l := by nlinarith
    have hcut := (mul_le_mul_of_nonneg_right hml hu.le).trans hL
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hdec := budget_scale hu.le hl hm.le hρ1 (sq_nonneg ε) hD
    have hmain : m^ρ/2 * A (m*l) ≤ G l / 2 := calc
      _ ≤ m^ρ/2 * G (m*l) := by gcongr
      _ = H/2 * (m^ρ * ((u/(m*l))^ρ + ε^2/(m*l) + D/(m*l)^3)) := by
        dsimp [G]; ring
      _ ≤ G l / 2 := by
        convert mul_le_mul_of_nonneg_left hdec (show 0 ≤ H/2 by positivity) using 1
        dsimp [G]
        ring
    have herr₁ := power_error_le hu hu1 hρ hl hle hcut
    have herr₂ : ε^2/(m*l) ≤ ε^2/l := div_le_div_of_nonneg_left (sq_nonneg ε) hl hle
    have herr₃ : Real.exp (-η*(m*l)) ≤ D/l^3 :=
      (exp_neg_mul_le_inv_cube hη hmlpos).trans (by
        apply div_le_div_of_nonneg_left hD (by positivity)
        gcongr)
    have herr : H/2 * (ε^2/(m*l) + (m*l*u)^(5/3:ℝ) + Real.exp (-η*(m*l))) ≤
        G l / 2 := by
      dsimp [G]
      calc
        _ ≤ H/2 * ((u/l)^ρ + ε^2/l + D/l^3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        _ = _ := by ring
    linarith [hstep l hal hml]


private theorem terminal_bound {F : ℝ → ℝ} {u ρ m l H : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (hρ : 0 < ρ) (hl : 0 < l)
    (hH : m^2 ≤ H) (hcut : l*u ≤ u^(2*ρ)) (hterminal : u^(2*ρ) ≤ m*(l*u))
    (hF : F l ≤ u^(8*ρ)) :
    F l / (l*u)^2 ≤ H * (u/l)^ρ := by
  have hlu : l*u ≤ 1 := hcut.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu hu1 (show 0 ≤ 2*ρ by positivity))
  have hp : u^(2*ρ) ≤ (u/l)^ρ := by
    rw [Real.rpow_mul hu.le, Real.rpow_two]
    apply Real.rpow_le_rpow (by positivity) _ hρ.le
    exact (le_div_iff₀ hl).2 (by nlinarith [mul_le_mul_of_nonneg_left hlu hu.le])
  have hsq : (u^(2*ρ))^2 ≤ m^2*(l*u)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hterminal 2
  apply (div_le_iff₀ (by positivity : 0 < (l*u)^2)).2
  calc
    _ ≤ u^(8*ρ) := hF
    _ ≤ u^(6*ρ) := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)
    _ = u^(2*ρ) * (u^(2*ρ))^2 := by
      rw [show 6*ρ = 2*ρ + (2*ρ + 2*ρ) by ring,
        Real.rpow_add hu, Real.rpow_add hu]
      ring
    _ ≤ (u/l)^ρ * (m^2*(l*u)^2) := by gcongr
    _ ≤ _ := by
      calc
        _ = m^2 * (u/l)^ρ * (l*u)^2 := by ring
        _ ≤ _ := by gcongr


/-- A nondecreasing energy with a central contribution u² cannot obey the normalized
recursion and remain at most u^(8 rho) on radius 8/u. All iteration constants precede u. -/
theorem spread_from_recursion {m ρ b η : ℝ}
    (hm : 1 < m) (hρ : 0 < ρ) (hρ1 : ρ < 1/8) (hη : 0 < η) :
    ∃ (l₀ : ℕ) (ε u₀ : ℝ), 64 ≤ l₀ ∧ 0 < ε ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ (u : ℝ) (F : ℝ → ℝ), 0 < u → u ≤ u₀ → Monotone F →
        u^2 ≤ F l₀ →
        (∀ r : ℝ, 64 ≤ r → r ≤ 1/u → m ≤ r →
          F (r/m)/(r/m*u)^2 ≤ m^ρ/2 * (F r/(r*u)^2) +
            b*(ε^2/r + (r*u)^(5/3:ℝ) + Real.exp (-η*r))) →
        u^(8*ρ) < F (8/u) := by
  let H := max (2*b) (m^2)
  let D := 6/η^3
  have hH : 0 < H := (by positivity : 0 < m^2).trans_le (le_max_right _ _)
  have hH1 : 1 ≤ H := (by nlinarith : 1 ≤ m^2).trans (le_max_right _ _)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt (max 64 (4*H*D))
  have hl64 : (64:ℝ) ≤ l₀ := (le_max_left _ _).trans hl₀.le
  have hlD : 4*H*D < l₀ := (le_max_right _ _).trans_lt hl₀
  have hl : 0 < (l₀:ℝ) := by linarith
  let ε := Real.sqrt (1/(4*H*l₀))
  let t := 1/(4*H*(l₀:ℝ)^2)
  have ht : 0 < t := by dsimp [t]; positivity
  let u₀ := min 1 (t^(1/ρ))
  have hu₀ : 0 < u₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos ht _)
  refine ⟨l₀, ε, u₀, by exact_mod_cast hl64, by dsimp [ε]; positivity,
    hu₀, min_le_left _ _, ?_⟩
  intro u F hu huu hmono hcentral hrec
  have hu1 := huu.trans (min_le_left (1:ℝ) (t^(1/ρ)))
  have hut : u^ρ ≤ t := calc
    _ ≤ (t^(1/ρ))^ρ := Real.rpow_le_rpow hu.le (huu.trans (min_le_right _ _)) hρ.le
    _ = t := by rw [← Real.rpow_mul ht.le, one_div_mul_cancel hρ.ne', Real.rpow_one]
  have htL : t ≤ 1/(l₀:ℝ) := by
    dsimp [t]
    apply div_le_div_of_nonneg_left (by norm_num) hl
    nlinarith [mul_le_mul_of_nonneg_right hH1 (sq_nonneg (l₀:ℝ))]
  let L := u^(2*ρ)/u
  have hL : L*u = u^(2*ρ) := by dsimp [L]; field_simp
  have hlu : (l₀:ℝ) ≤ L := by
    have hsmall : u^(1-2*ρ) ≤ 1/(l₀:ℝ) :=
      (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)).trans (hut.trans htL)
    rw [Real.rpow_sub hu, Real.rpow_one] at hsmall
    apply (le_div_iff₀ hu).2
    have := (div_le_iff₀ (Real.rpow_pos_of_pos hu _)).1 hsmall
    rw [mul_comm, ← div_eq_mul_one_div] at this
    have hh := (le_div_iff₀ hl).1 this
    simpa [mul_comm] using hh
  have hLupper : L ≤ 1/u := by
    apply div_le_div_of_nonneg_right _ hu.le
    simpa using Real.rpow_le_rpow_of_exponent_ge hu hu1 (show 0 ≤ 2*ρ by positivity)
  by_contra! hF
  let A := fun l : ℝ => F l/(l*u)^2
  have hbound : A l₀ ≤ H * ((u/l₀)^ρ + ε^2/l₀ + D/l₀^3) := by
    apply inward_power_bound hl hu hu1 hm hρ (by linarith) hη hH.le hL.le
      (A := A) (ε := ε)
    · intro l hal hlL hlast
      have hlpos : 0 < l := hl.trans_le hal
      apply terminal_bound hu hu1 hρ hlpos (le_max_right _ _)
      · rw [← hL]; gcongr
      · rw [← hL]; nlinarith [mul_lt_mul_of_pos_right hlast hu]
      · exact (hmono (hlL.trans (hLupper.trans (by gcongr; norm_num)))).trans hF
    · intro l hal hml
      have hlpos := hl.trans_le hal
      have hmpos : 0 < m := by linarith
      have hlm : l ≤ m*l := by nlinarith
      have hm64 : 64 ≤ m*l := hl64.trans (hal.trans hlm)
      have hmm : m ≤ m*l := by nlinarith
      have hc := hrec (m*l) hm64 (hml.trans hLupper) hmm
      have hEq : m*l/m = l := by field_simp
      rw [hEq] at hc
      calc
        A l ≤ m^ρ/2 * A (m*l) +
            b*(ε^2/(m*l) + (m*l*u)^(5/3:ℝ) + Real.exp (-η*(m*l))) := hc
        _ ≤ _ := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
            (by rw [mul_comm]; exact le_max_left (2*b) (m^2))
    · exact le_rfl
    · exact hlu
  have hlo : (1:ℝ)/(l₀:ℝ)^2 ≤ A l₀ := by
    dsimp [A]
    apply (le_div_iff₀ (by positivity : 0 < ((l₀:ℝ)*u)^2)).2
    calc
      _ = u^2 := by field_simp
      _ ≤ _ := hcentral
  have hterm₁ : (u/l₀)^ρ ≤ t :=
    (Real.rpow_le_rpow (by positivity) (by
      apply (div_le_iff₀ hl).2; nlinarith) hρ.le).trans hut
  have hterm₂ : ε^2/l₀ = t := by
    dsimp [ε, t]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hterm₃ : D/l₀^3 ≤ t := by
    dsimp [t]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hlD.le (sq_nonneg (l₀:ℝ))]
  have htop : A l₀ ≤ H*(3*t) := hbound.trans (by
    apply mul_le_mul_of_nonneg_left _ hH.le
    linarith)
  have hcancel : H*(3*t) = 3/(4*(l₀:ℝ)^2) := by dsimp [t]; field_simp
  rw [hcancel] at htop
  have := hlo.trans htop
  have hh := (div_le_div_iff_of_pos_right (show 0 < (l₀:ℝ)^2 by positivity)).1
    (show 1/(l₀:ℝ)^2 ≤ (3/4)/(l₀:ℝ)^2 by convert this using 1; ring)
  norm_num at hh

end SigmaModel.Replace
