module

public import YMFlow.M2.Proofs.Comparison.Assembly
public import YMFlow.M2.Proofs.Comparison.Thresholds

/-!
# p.comparison: the bound at a field and a direction, `β` large

`large_bound`: for `β = β_m` with the conditions `GoodBeta`, the radii `r = ⌊(log β)⁴⌋`, `R = ⌈(log β)⁶⌉` and
`δ = β^{-(D₀-1)}` satisfy the conditions of `large_as`, and its bound is at most `(C_v' + 2) β^{-v+ε₁}`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem log_half_le {β β' : ℝ} (h4 : 4 ≤ β) (h : β / 2 ≤ β') : Real.log β / 2 ≤ Real.log β' := by
  have h1 : Real.log (β / 2) ≤ Real.log β' := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) (by norm_num)] at h1
  have h2 : Real.log 4 ≤ Real.log β := Real.log_le_log (by norm_num) h4
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

theorem decay_anti {κ ρ ρ' : ℝ} (β : ℝ) (hκ : 0 ≤ κ) (h : ρ' ≤ ρ) : decay κ ρ β ≤ decay κ ρ' β := by
  rw [decay_eq, decay_eq]
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hκ) (by positivity)

/-- `(L^D + 1)^{n+3} ≤ 2^{n+3} L^{D(n+3)}`. -/
theorem pow_add_one_le {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D) (n : ℕ) :
    (L ^ D + 1) ^ (n + 3) ≤ (2 : ℝ) ^ (n + 3) * L ^ (D * ((n : ℝ) + 3)) := by
  have h1 : 1 ≤ L ^ D := Real.one_le_rpow hL hD
  have : L ^ (D * ((n : ℝ) + 3)) = (L ^ D) ^ (n + 3) := by
    rw [← Real.rpow_mul_natCast (by linarith)]; push_cast; ring_nf
  rw [this, ← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- The number of the near tuples times their weight. -/
theorem count_le {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D) {r j' : ℕ} (hr : (r : ℝ) ≤ L ^ 4) (hj : j' < 3) :
    ((((2 * r + 1) ^ 4 * 4) ^ j' : ℕ) : ℝ) * (1 + (r : ℝ)) ^ D ≤
      (3 ^ 4 * 4 : ℝ) ^ 2 * (2 : ℝ) ^ D * L ^ (32 + 4 * D) := by
  have h4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hb : (1 : ℝ) ≤ (2 * r + 1) ^ 4 * 4 := by
    have : (1 : ℝ) ≤ (2 * r + 1) ^ 4 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    linarith
  have hb2 : ((2 * (r : ℝ) + 1) ^ 4 * 4) ≤ (3 ^ 4 * 4) * L ^ 16 := by
    have : (2 * (r : ℝ) + 1) ^ 4 ≤ (3 * L ^ 4) ^ 4 :=
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * r + 1) (by linarith) 4
    rw [mul_pow, ← pow_mul] at this
    norm_num at this
    linarith
  have hc : ((((2 * r + 1) ^ 4 * 4) ^ j' : ℕ) : ℝ) ≤ (3 ^ 4 * 4 : ℝ) ^ 2 * L ^ 32 := by
    push_cast
    calc ((2 * (r : ℝ) + 1) ^ 4 * 4) ^ j' ≤ ((2 * (r : ℝ) + 1) ^ 4 * 4) ^ 2 :=
          pow_le_pow_right₀ hb (by omega)
      _ ≤ ((3 ^ 4 * 4) * L ^ 16) ^ 2 := pow_le_pow_left₀ (by positivity) hb2 2
      _ = (3 ^ 4 * 4 : ℝ) ^ 2 * L ^ 32 := by ring
  have hw : (1 + (r : ℝ)) ^ D ≤ (2 : ℝ) ^ D * L ^ (4 * D) := by
    rw [show (4 : ℝ) * D = ((4 : ℕ) : ℝ) * D by norm_num, Real.rpow_natCast_mul (by linarith),
      ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hD
  have hL32 : L ^ (32 + 4 * D) = L ^ 32 * L ^ (4 * D) := by
    rw [Real.rpow_add (by linarith), show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL32]
  calc ((((2 * r + 1) ^ 4 * 4) ^ j' : ℕ) : ℝ) * (1 + (r : ℝ)) ^ D
      ≤ ((3 ^ 4 * 4 : ℝ) ^ 2 * L ^ 32) * ((2 : ℝ) ^ D * L ^ (4 * D)) :=
        mul_le_mul hc hw (by positivity) (by positivity)
    _ = _ := by ring

section Radii

variable {D D₀ DE K₁ K₂ κN C₀ Cbar TA TP κT KA KP κ v ε₁ : ℝ} {n : ℕ} {β β' : ℝ}

theorem good_L (g : GoodBeta D D₀ DE K₁ K₂ κN C₀ Cbar TA TP κT KA KP κ v ε₁ n β)
    (hβK : β ≤ β' + K₁) : 33 ≤ β ∧ β / 2 ≤ β' ∧ Real.log β / 2 ≤ Real.log β' := by
  have hβ0 : 0 < β := by linarith [g.g3]
  have h1 := Real.log_le_sub_one_of_pos hβ0
  have h33 : 33 ≤ β := by linarith [g.gL]
  have h2 : β / 2 ≤ β' := by linarith [g.gHalf]
  exact ⟨h33, h2, log_half_le (by linarith) h2⟩

/-- The radii `r = ⌊L⁴⌋`, `R = ⌈L⁶⌉`. -/
theorem radii_facts (g : GoodBeta D D₀ DE K₁ K₂ κN C₀ Cbar TA TP κT KA KP κ v ε₁ n β)
    (hD₀ : 10 ≤ D₀) (hDE : DE = 6 * D₀ + 9) (hκN : 0 < κN)
    (hβK : β ≤ β' + K₁) {sd : ℕ} (hside : Real.exp ((β' / 2 - K₂) / κN) ≤ sd) :
    (⌊Real.log β ^ 4⌋₊ : ℝ) ≤ Real.log β ^ 4 ∧ ⌊Real.log β ^ 4⌋₊ + 1 ≤ ⌈Real.log β ^ 6⌉₊ ∧
      0 < ⌈Real.log β ^ 6⌉₊ ∧ Real.log β ^ 6 ≤ 2 * (⌈Real.log β ^ 6⌉₊ : ℝ) + 1 ∧
      2 * (⌈Real.log β ^ 6⌉₊ : ℝ) + 1 ≤ Real.log β ^ DE ∧ 2 * ⌈Real.log β ^ 6⌉₊ + 1 < sd ∧
      ((2 * ⌈Real.log β ^ 6⌉₊ : ℕ) : ℝ) ≤ Real.log β' ^ D₀ ∧
      Real.log β ^ 4 ≤ (⌈Real.log β ^ 6⌉₊ : ℝ) - 1 ∧ Real.log β ^ 4 ≤ (⌊Real.log β ^ 4⌋₊ : ℝ) + 1 := by
  obtain ⟨-, -, hLL⟩ := good_L g hβK
  set L := Real.log β with hL
  have hL32 := g.gL
  have hL1 : 1 ≤ L := by linarith
  have h4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have h32 : (32 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL32 4
  have h6 : L ^ 6 = L ^ 4 * L ^ 2 := by ring
  have h2 : 4 ≤ L ^ 2 := by nlinarith
  have hL46 : L ^ 4 + 1 ≤ L ^ 6 := by nlinarith
  have hr := Nat.floor_le (show 0 ≤ L ^ 4 by positivity)
  have hr' := Nat.lt_floor_add_one (L ^ 4)
  have hR := Nat.le_ceil (L ^ 6)
  have hR' := Nat.ceil_lt_add_one (show 0 ≤ L ^ 6 by positivity)
  set r := ⌊L ^ 4⌋₊
  set R := ⌈L ^ 6⌉₊
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hL7 : L ^ 7 ≤ L ^ DE := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show ((7 : ℕ) : ℝ) ≤ DE by rw [hDE]; push_cast; linarith)
    rwa [Real.rpow_natCast] at this
  have h7 : 2 * L ^ 6 + 3 ≤ L ^ 7 := by
    have : L ^ 7 = L * L ^ 6 := by ring
    nlinarith
  have hB := g.gB
  have hside' : 2 * L ^ 6 + 3 < (sd : ℝ) := by
    refine lt_of_lt_of_le hB (le_trans (Real.exp_le_exp.2 ?_) hside)
    exact div_le_div_of_nonneg_right (by linarith) hκN.le
  have hL' : 16 ≤ Real.log β' := by linarith
  have h10 : (L / 2) ^ 10 ≤ Real.log β' ^ D₀ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log β')
      (show ((10 : ℕ) : ℝ) ≤ D₀ by push_cast; linarith)
    rw [Real.rpow_natCast] at this
    exact (pow_le_pow_left₀ (by linarith) hLL 10).trans this
  have h10' : 2 * L ^ 6 + 2 ≤ (L / 2) ^ 10 := by
    have : (L / 2) ^ 10 = L ^ 4 * L ^ 6 / 1024 := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith
  refine ⟨hr, ?_, Nat.ceil_pos.2 (by positivity), by linarith, by linarith, ?_, ?_, by linarith,
    by linarith⟩
  · have : (r : ℝ) + 1 ≤ R := by linarith
    exact_mod_cast this
  · have : (2 * R + 1 : ℝ) < sd := by linarith
    exact_mod_cast this
  · push_cast; linarith

/-- `δ = β^{-(D₀-1)}`. -/
theorem delta_facts (g : GoodBeta D D₀ DE K₁ K₂ κN C₀ Cbar TA TP κT KA KP κ v ε₁ n β) (hD : 1 ≤ D)
    (hD₀ : 2 * D + 10 ≤ D₀) (hDE : DE = 6 * D₀ + 9) (hβK : β ≤ β' + K₁) :
    Real.log β ^ D ≤ Real.log β' ^ D₀ ∧ 0 < β ^ (-(D₀ - 1)) ∧ β ^ (-(D₀ - 1)) ≤ 1 ∧
      (β / β') ^ ((1 : ℝ) / 2) * β' ^ (-D₀) < β ^ (-(D₀ - 1)) ∧
      Real.log β ^ D + β ^ (-(D₀ - 1)) ≤ Real.log β ^ DE := by
  obtain ⟨h33, hβ2, hLL⟩ := good_L g hβK
  set L := Real.log β with hL
  have hL32 := g.gL
  have hL1 : 1 ≤ L := by linarith
  have hβ0 : 0 < β := by linarith
  have hβ'0 : 0 < β' := by linarith
  have hLD : 1 ≤ L ^ D := Real.one_le_rpow hL1 (by linarith)
  have hδ1 : β ^ (-(D₀ - 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  refine ⟨?_, Real.rpow_pos_of_pos hβ0 _, hδ1, ?_, ?_⟩
  · have e1 : (L / 2) ^ (2 * D) = ((L / 2) ^ 2) ^ D := by
      rw [show 2 * D = ((2 : ℕ) : ℝ) * D by norm_num, Real.rpow_natCast_mul (by linarith)]
    have h1 : L ^ D ≤ ((L / 2) ^ 2) ^ D :=
      Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
    have h2 : (L / 2) ^ (2 * D) ≤ (L / 2) ^ D₀ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : (L / 2) ^ D₀ ≤ Real.log β' ^ D₀ := Real.rpow_le_rpow (by linarith) hLL (by linarith)
    rw [← e1] at h1
    linarith
  · have hq : (β / β') ^ ((1 : ℝ) / 2) ≤ 2 := by
      have h1 : β / β' ≤ 2 := by rw [div_le_iff₀ hβ'0]; linarith
      calc (β / β') ^ ((1 : ℝ) / 2) ≤ 2 ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hp : β' ^ (-D₀) ≤ (β / 2) ^ (-D₀) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hβ2 (by linarith)
    have e2 : (β / 2) ^ (-D₀) = 2 ^ D₀ * β ^ (-D₀) := by
      rw [Real.div_rpow hβ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) D₀]
      field_simp
    have e3 : β ^ (-(D₀ - 1)) = β * β ^ (-D₀) := by
      rw [show -(D₀ - 1) = 1 + -D₀ by ring, Real.rpow_add hβ0, Real.rpow_one]
    have e4 : (2 : ℝ) ^ (D₀ + 1) = 2 ^ D₀ * 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have hH := g.gH
    have hb0 : 0 < β ^ (-D₀) := Real.rpow_pos_of_pos hβ0 _
    have hq0 : 0 ≤ (β / β') ^ ((1 : ℝ) / 2) := by positivity
    rw [e3]
    calc (β / β') ^ ((1 : ℝ) / 2) * β' ^ (-D₀) ≤ 2 * (2 ^ D₀ * β ^ (-D₀)) := by
          rw [← e2]; exact mul_le_mul hq hp (by positivity) (by norm_num)
      _ = 2 ^ (D₀ + 1) * β ^ (-D₀) := by rw [e4]; ring
      _ < β * β ^ (-D₀) := mul_lt_mul_of_pos_right hH hb0
  · have h1 : L ^ (D + 1) ≤ L ^ DE :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hDE]; linarith)
    rw [Real.rpow_add_one (by linarith)] at h1
    nlinarith

end Radii

section Large

variable (k : Cst) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
  {W : Fin (q + 1) → LocalAction N c Cj} {H : HaarChart N} {n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]
  {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}

/-- The far part, `β` large. -/
theorem far_real {D D₀ DE K₁ K₂ κN C₀ Cbar v ε₁ : ℝ} (hD : 0 ≤ D)
    (g : GoodBeta D D₀ DE K₁ K₂ κN C₀ Cbar (max (k.TA N n D K.params.b) 0) (k.TP D) k.κT
      (max (k.KA N n K.params.b) 0) k.KP k.κ v ε₁ n (F.βs m)) {ρ : ℝ}
    (hρ : Real.log (F.βs m) ^ 4 ≤ ρ) :
    k.TA N n D K.params.b * F.βs m ^ k.TP D * (Real.log (F.βs m) ^ D + 1) ^ (n + 3) *
      decay k.κT ρ (F.βs m) ≤ F.βs m ^ (-v) := by
  have hβ0 : 0 < F.βs m := by linarith [g.g3]
  have hL1 : 1 ≤ Real.log (F.βs m) := by linarith [g.gL]
  have hd := (decay_anti (F.βs m) k.κT_pos.le hρ).trans g.gM2
  have hP := pow_add_one_le hL1 hD n
  have h1 : max (k.TA N n D K.params.b) 0 * (Real.log (F.βs m) ^ D + 1) ^ (n + 3) ≤ F.βs m := by
    refine le_trans ?_ g.gM1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (le_max_right _ _)
  have hb : 0 ≤ F.βs m ^ k.TP D := Real.rpow_nonneg hβ0.le _
  have hX : 0 ≤ (Real.log (F.βs m) ^ D + 1) ^ (n + 3) := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (F.βs m)) D
    positivity
  calc k.TA N n D K.params.b * F.βs m ^ k.TP D * (Real.log (F.βs m) ^ D + 1) ^ (n + 3) *
        decay k.κT ρ (F.βs m)
      ≤ F.βs m ^ k.TP D * (max (k.TA N n D K.params.b) 0 * (Real.log (F.βs m) ^ D + 1) ^ (n + 3)) *
          decay k.κT ρ (F.βs m) := by
        have := mul_le_mul_of_nonneg_right (le_max_left (k.TA N n D K.params.b) 0) hX
        have := mul_le_mul_of_nonneg_left this hb
        have := mul_le_mul_of_nonneg_right this (decay_pos k.κT ρ (F.βs m)).le
        linarith
    _ ≤ F.βs m ^ k.TP D * F.βs m * F.βs m ^ (-(k.TP D + 1 + v)) := by
        have := (decay_pos k.κT ρ (F.βs m)).le
        gcongr
    _ = F.βs m ^ (-v) := by
        rw [← Real.rpow_add_one hβ0.ne', ← Real.rpow_add hβ0]; congr 1; ring

/-- The variation part, `β` large. -/
theorem lip_real {D D₀ DE K₁ K₂ κN C₀ Cbar v ε₁ : ℝ} (hD : 0 ≤ D)
    (g : GoodBeta D D₀ DE K₁ K₂ κN C₀ Cbar (max (k.TA N n D K.params.b) 0) (k.TP D) k.κT
      (max (k.KA N n K.params.b) 0) k.KP k.κ v ε₁ n (F.βs m)) (hv : k.KP + 1 + v ≤ D₀ - 1) {ρ : ℝ}
    (hρ : Real.log (F.βs m) ^ 4 ≤ ρ) :
    k.KA N n K.params.b * F.βs m ^ k.KP * (Real.log (F.βs m) ^ D + 1) ^ (n + 3) *
      (F.βs m ^ (-(D₀ - 1)) + decay k.κ ρ (F.βs m)) ≤ F.βs m ^ (-v) := by
  have hβ0 : 0 < F.βs m := by linarith [g.g3]
  have hβ1 : 1 ≤ F.βs m := by linarith [g.g3]
  have hL1 : 1 ≤ Real.log (F.βs m) := by linarith [g.gL]
  have hd := (decay_anti (F.βs m) k.κ_pos.le hρ).trans g.gO2
  have hδ : F.βs m ^ (-(D₀ - 1)) ≤ F.βs m ^ (-(k.KP + 1 + v)) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have hP := pow_add_one_le hL1 hD n
  have h1 : max (k.KA N n K.params.b) 0 * (Real.log (F.βs m) ^ D + 1) ^ (n + 3) ≤ F.βs m / 2 := by
    have := g.gO1
    have h2 := mul_le_mul_of_nonneg_left hP (le_max_right (k.KA N n K.params.b) 0)
    linarith
  have hb : 0 ≤ F.βs m ^ k.KP := Real.rpow_nonneg hβ0.le _
  have hX : 0 ≤ (Real.log (F.βs m) ^ D + 1) ^ (n + 3) := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (F.βs m)) D
    positivity
  have hS : 0 ≤ F.βs m ^ (-(D₀ - 1)) + decay k.κ ρ (F.βs m) :=
    add_nonneg (Real.rpow_nonneg hβ0.le _) (decay_pos _ _ _).le
  calc k.KA N n K.params.b * F.βs m ^ k.KP * (Real.log (F.βs m) ^ D + 1) ^ (n + 3) *
        (F.βs m ^ (-(D₀ - 1)) + decay k.κ ρ (F.βs m))
      ≤ F.βs m ^ k.KP * (max (k.KA N n K.params.b) 0 * (Real.log (F.βs m) ^ D + 1) ^ (n + 3)) *
          (F.βs m ^ (-(D₀ - 1)) + decay k.κ ρ (F.βs m)) := by
        have := mul_le_mul_of_nonneg_right (le_max_left (k.KA N n K.params.b) 0) hX
        have := mul_le_mul_of_nonneg_left this hb
        have := mul_le_mul_of_nonneg_right this hS
        linarith
    _ ≤ F.βs m ^ k.KP * (F.βs m / 2) *
          (F.βs m ^ (-(k.KP + 1 + v)) + F.βs m ^ (-(k.KP + 1 + v))) := by gcongr
    _ = F.βs m ^ k.KP * F.βs m * F.βs m ^ (-(k.KP + 1 + v)) := by ring
    _ = F.βs m ^ (-v) := by
        rw [← Real.rpow_add_one hβ0.ne', ← Real.rpow_add hβ0]; congr 1; ring

/-- The real form of the bound, `β` large. -/
theorem sum_real {β ε₁ v COE T1 Y X Wt : ℝ} (hβ : 1 ≤ β) (hX : 0 ≤ X) (hWt : 0 ≤ Wt)
    (hXW : X * Wt ≤ β ^ (ε₁ / 2)) (hε₁ : 0 < ε₁) (hT1 : T1 ≤ β ^ (-v)) (hY : Y ≤ β ^ (-v)) :
    T1 + X * (Wt * (max COE 0 * β ^ (-v + ε₁ / 2) + Y)) ≤ (max COE 0 + 2) * β ^ (-v + ε₁) := by
  have hβ0 : 0 < β := by linarith
  have hC : 0 ≤ max COE 0 := le_max_right _ _
  have e1 : β ^ (ε₁ / 2) * β ^ (-v + ε₁ / 2) = β ^ (-v + ε₁) := by
    rw [← Real.rpow_add hβ0]; congr 1; ring
  have e2 : β ^ (ε₁ / 2) * β ^ (-v) = β ^ (-v + ε₁ / 2) := by
    rw [← Real.rpow_add hβ0]; congr 1; ring
  have h1 : β ^ (-v) ≤ β ^ (-v + ε₁) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have h2 : β ^ (-v + ε₁ / 2) ≤ β ^ (-v + ε₁) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hS : 0 ≤ max COE 0 * β ^ (-v + ε₁ / 2) + β ^ (-v) := by positivity
  have h3 : X * (Wt * (max COE 0 * β ^ (-v + ε₁ / 2) + Y)) ≤
      β ^ (ε₁ / 2) * (max COE 0 * β ^ (-v + ε₁ / 2) + β ^ (-v)) := by
    rw [← mul_assoc]
    calc X * Wt * (max COE 0 * β ^ (-v + ε₁ / 2) + Y)
        ≤ X * Wt * (max COE 0 * β ^ (-v + ε₁ / 2) + β ^ (-v)) := by gcongr
      _ ≤ β ^ (ε₁ / 2) * (max COE 0 * β ^ (-v + ε₁ / 2) + β ^ (-v)) := by gcongr
  have h4 : β ^ (ε₁ / 2) * (max COE 0 * β ^ (-v + ε₁ / 2) + β ^ (-v)) =
      max COE 0 * β ^ (-v + ε₁) + β ^ (-v + ε₁ / 2) := by
    rw [mul_add, ← e1, ← e2]; ring
  nlinarith

/-- **The bound at a field and a direction, `β` large.** -/
theorem large_bound (hy : Hyp k F m hm1 W H n P) {c₁ : ℝ} (hc₁ : LogRadius N c₁) (χ₀ : ℝ → ℝ)
    {D D₀ DE K₁ K₂ κN C₀ Cbar v ε₁ COE : ℝ} (hD : 1 ≤ D) (hD₀ : D₀ = 2 * D + k.KP + n + 10)
    (hDE : DE = 6 * D₀ + 9) (hκN : 0 < κN) (hv : v ≤ ((n : ℝ) + 1) / 2) (hε₁ : 0 < ε₁)
    (X₀ : Lie N) (hX₀ : ‖X₀‖ = 1)
    (hAvg : ∀ B : Field ℤ (Lie N), (∀ e, ‖B e‖ ≤ Real.log (F.βs m) ^ D + 1) →
      AvgAt F m hm1 W P Z B)
    (hSB : ∀ (o : Pt (Torus (F.side (m + 1)))) (d : ℕ), (d : ℝ) ≤ Real.log (F.βs (m + 1)) ^ D₀ →
      ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
      (∀ e, LinkOfCubeSideT o d e → ‖B e‖ ≤ Real.log (F.βs (m + 1)) ^ D₀) →
      ENNReal.ofReal (Real.exp (-(Real.log (F.βs (m + 1)) ^ DE))) ≤ F.law (m + 1) hm1
        {U | ∃ g : Gauge (Torus (F.side (m + 1))) N, ∀ e, LinkOfCubeSideT o d e →
          absSU (gaugeAct g U e) < c₁ ∧
            ‖F.βs (m + 1) ^ ((1 : ℝ) / 2) • logSU (gaugeAct g U e) - B e‖ ≤ F.βs (m + 1) ^ (-D₀)})
    {j' : ℕ} (hj : j' < 3) (as : Fin (j' + 1) → LieIdx N)
    (hOE : ∀ (S : EventSetting F m hm1 c₁ χ₀ DE) (o' : Pt ℤ), proj (F.side (m + 1)) o' = S.o →
      ∀ es : Fin (j' + 1) → Link ℤ,
      (∀ i, InCube o' S.RY (es i).1 ∧ InCube o' S.RY (es i).tgt ∧
        (pdist (es i).1 o' : ℝ) ≤ Real.log (F.βs m) ^ 4) →
      AEMeasurable (fun V => PsiDerivZ F m hm1 W H n P Z (cubeLift o' S.RY (S.Bfld V)) es
          (fun i => lieBasis N (as i))) ((F.law (m + 1) hm1).restrict S.𝒰) ∧
      normPU (F.law (m + 1) hm1) S.𝒰 1 (fun V =>
          PsiDerivZ F m hm1 W H n P Z (cubeLift o' S.RY (S.Bfld V)) es (fun i => lieBasis N (as i))) ≤
        ENNReal.ofReal (max COE 0 * F.βs m ^ (-v + ε₁ / 2)))
    (g : GoodBeta D D₀ DE K₁ K₂ κN C₀ Cbar (max (k.TA N n D K.params.b) 0) (k.TP D) k.κT
      (max (k.KA N n K.params.b) 0) k.KP k.κ v ε₁ n (F.βs m))
    (hβK : F.βs m ≤ F.βs (m + 1) + K₁)
    (hside : Real.exp ((F.βs (m + 1) / 2 - K₂) / κN) ≤ ((F.side (m + 1) : ℕ) : ℝ))
    {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) (e₁ : Link ℤ) :
    ∑' es : Fin j' → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j' + 1) → Link ℤ) : ℝ)) ^ D) *
          ‖PsiDerivZ F m hm1 W H n P Z A (Fin.cons e₁ es) (fun i => lieBasis N (as i))‖ₑ ≤
      ENNReal.ofReal ((max COE 0 + 2) * F.βs m ^ (-v + ε₁)) := by
  have hKP : 1 ≤ k.KP := one_le_KP k
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨t1, t2, hR, t3, t4, t5, t6, hR4, hr4⟩ :=
    radii_facts g (by rw [hD₀]; linarith) hDE hκN hβK hside
  obtain ⟨t7, hδ0, hδ1, t8, t9⟩ := delta_facts g hD (by rw [hD₀]; linarith) hDE hβK
  refine (large_as k hy hc₁ χ₀ (by rw [hDE, hD₀]; linarith) (by linarith) X₀ hX₀ hAvg hSB hj as hOE
    hA e₁ t1 t2 hR t3 t4 t5 t6 t7 hδ0 hδ1 t8 t9).trans ?_
  have hβ1 : 1 ≤ F.βs m := by linarith [g.g3]
  have hL1 : 1 ≤ Real.log (F.βs m) := by linarith [g.gL]
  have hT1 := far_real k (by linarith) g hr4
  have hY := lip_real k (by linarith) g (by rw [hD₀]; linarith) hR4
  have hcnt := (count_le hL1 (by linarith) t1 hj).trans g.gN
  set β := F.βs m
  set X : ℝ := ((((2 * ⌊Real.log β ^ 4⌋₊ + 1) ^ 4 * 4) ^ j' : ℕ) : ℝ)
  set Wt : ℝ := (1 + (⌊Real.log β ^ 4⌋₊ : ℝ)) ^ D
  have hWt : 0 ≤ Wt := by positivity
  have hX : 0 ≤ X := Nat.cast_nonneg _
  have hCv : 0 ≤ max COE 0 * β ^ (-v + ε₁ / 2) := by positivity
  calc _ ≤ ENNReal.ofReal (β ^ (-v)) + ENNReal.ofReal X * (ENNReal.ofReal Wt *
        (ENNReal.ofReal (max COE 0 * β ^ (-v + ε₁ / 2)) + ENNReal.ofReal (β ^ (-v)))) := by
        rw [show ENNReal.ofReal X = ((((2 * ⌊Real.log β ^ 4⌋₊ + 1) ^ 4 * 4) ^ j' : ℕ) : ℝ≥0∞) from
          ENNReal.ofReal_natCast _]
        gcongr
    _ = ENNReal.ofReal (β ^ (-v) + X * (Wt * (max COE 0 * β ^ (-v + ε₁ / 2) + β ^ (-v)))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hX,
          ENNReal.ofReal_mul hWt, ENNReal.ofReal_add hCv (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sum_real hβ1 hX hWt hcnt hε₁ le_rfl le_rfl)

end Large

end YMFlow.M2.Proofs.Comparison
