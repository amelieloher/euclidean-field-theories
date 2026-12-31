module

public import YMFlow.M2.Proofs.GaugeStep.Claim2a
import YMFlow.Lib.SUChart.SUChart04

/-!
# Step 4 of l.gauge, part two: `‖D³𝓡(A) - D³𝓡(Ψ_1(A))‖_{e,D}`

`row_diff_le`: if `|DΨ - 1|, |D²Ψ|, |D³Ψ| ≤ ε ≤ 1` at single links (`K1`, `K2`, `K3`), then
`‖D³𝓡(A) - D³𝓡(Ψ(A))‖_{e,D} ≤ 8(dim+1)³ε (‖D³𝓡(Ψ)‖ + 3‖D²𝓡(Ψ)‖ + ‖D𝓡(Ψ)‖)_{e,D}`.
-/

public section

noncomputable section

open Filter Topology Set
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

/-! ## Elementary bounds -/

theorem ofReal_mul_le' {a b C : ℝ} (ha : 0 ≤ a) (h : a * b ≤ C) (c : ℝ≥0∞) :
    ENNReal.ofReal a * c * ENNReal.ofReal b ≤ ENNReal.ofReal C * c := by
  rw [mul_comm (ENNReal.ofReal a) c, mul_assoc, ← ENNReal.ofReal_mul ha, mul_comm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) c

theorem dim_pow_le {k : ℕ} (hk : k ≤ 3) : dimL N ^ k ≤ (dimL N + 1) ^ 3 := by
  have h0 : (0 : ℝ) ≤ dimL N := Nat.cast_nonneg _
  calc dimL N ^ k ≤ (dimL N + 1) ^ k := pow_le_pow_left₀ h0 (by linarith) k
    _ ≤ (dimL N + 1) ^ 3 := pow_le_pow_right₀ (by linarith) hk

theorem coef2_zero_left {d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ} (hd : IsCml d)
    (es : Fin 2 → Link ℤ) (b : Lie N) : d es ![0, b] = 0 := by
  obtain ⟨M, hM⟩ := hd es
  rw [hM]
  exact M.map_coord_zero (0 : Fin 2) rfl

theorem coef2_zero_right {d : (Fin 2 → Link ℤ) → (Fin 2 → Lie N) → ℝ} (hd : IsCml d)
    (es : Fin 2 → Link ℤ) (a : Lie N) : d es ![a, 0] = 0 := by
  obtain ⟨M, hM⟩ := hd es
  rw [hM]
  exact M.map_coord_zero (1 : Fin 2) rfl

theorem coef1_zero {d : (Fin 1 → Link ℤ) → (Fin 1 → Lie N) → ℝ} (hd : IsCml d)
    (es : Fin 1 → Link ℤ) : d es ![0] = 0 := by
  obtain ⟨M, hM⟩ := hd es
  rw [hM]
  exact M.map_coord_zero (0 : Fin 1) rfl

/-! ## Sums with indicators -/

/-- The weight `(1 + diam)^D`. -/
abbrev wt {k : ℕ} (es : Fin k → Link ℤ) (D : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + (tupleDiam es : ℝ)) ^ D)

theorem rowsum_i1 (c : (Fin 2 → Link ℤ) → ℝ≥0∞) (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * (if p.1 = e then c ![e, p.2] else 0) ≤
      ∑' b, wt ![e, b] D * c ![e, b] := by
  calc ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * (if p.1 = e then c ![e, p.2] else 0)
      ≤ ∑' p : Link ℤ × Link ℤ, (if p.1 = e then wt ![e, p.2] D * c ![e, p.2] else 0) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs with hp
        · refine mul_le_mul_left (weight_le_of _ _ (fun i => ?_) hD) _
          fin_cases i
          exacts [⟨0, rfl⟩, ⟨0, hp⟩, ⟨1, rfl⟩]
        · rw [mul_zero]
    _ = ∑' b, wt ![e, b] D * c ![e, b] := by
        rw [ENNReal.tsum_prod', tsum_eq_single e]
        · simp
        · intro a ha
          simp [ha]

theorem rowsum_i2 (c : (Fin 2 → Link ℤ) → ℝ≥0∞) (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * (if p.2 = e then c ![e, p.1] else 0) ≤
      ∑' b, wt ![e, b] D * c ![e, b] := by
  calc ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * (if p.2 = e then c ![e, p.1] else 0)
      ≤ ∑' p : Link ℤ × Link ℤ, (if p.2 = e then wt ![e, p.1] D * c ![e, p.1] else 0) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs with hp
        · refine mul_le_mul_left (weight_le_of _ _ (fun i => ?_) hD) _
          fin_cases i
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, hp⟩]
        · rw [mul_zero]
    _ = ∑' b, wt ![e, b] D * c ![e, b] := by
        rw [ENNReal.tsum_prod']
        simp

theorem rowsum_i3 (c : (Fin 2 → Link ℤ) → ℝ≥0∞) (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * (if p.2 = p.1 then c ![e, p.1] else 0) ≤
      ∑' b, wt ![e, b] D * c ![e, b] := by
  calc ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * (if p.2 = p.1 then c ![e, p.1] else 0)
      ≤ ∑' p : Link ℤ × Link ℤ, (if p.2 = p.1 then wt ![e, p.1] D * c ![e, p.1] else 0) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs with hp
        · refine mul_le_mul_left (weight_le_of _ _ (fun i => ?_) hD) _
          fin_cases i
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, hp⟩]
        · rw [mul_zero]
    _ = ∑' b, wt ![e, b] D * c ![e, b] := by
        rw [ENNReal.tsum_prod']
        simp

theorem rowsum_i4 (c : ℝ≥0∞) (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * (if p.1 = e ∧ p.2 = e then c else 0) ≤
      wt ![e] D * c := by
  calc ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * (if p.1 = e ∧ p.2 = e then c else 0)
      ≤ ∑' p : Link ℤ × Link ℤ, (if p.1 = e ∧ p.2 = e then wt ![e] D * c else 0) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        split_ifs with hp
        · refine mul_le_mul_left (weight_le_of _ _ (fun i => ?_) hD) _
          fin_cases i
          exacts [⟨0, rfl⟩, ⟨0, hp.1⟩, ⟨0, hp.2⟩]
        · rw [mul_zero]
    _ = wt ![e] D * c := by
        rw [ENNReal.tsum_prod', tsum_eq_single e]
        · simp
        · intro a ha
          simp [ha]

theorem bnd_dim {k : ℕ} (hk : k ≤ 3) {b x : ℝ} (hb : 0 ≤ b) (hbx : b ≤ x) (c : ℝ≥0∞) :
    ENNReal.ofReal (dimL N ^ k) * c * ENNReal.ofReal b ≤ ENNReal.ofReal ((dimL N + 1) ^ 3 * x) * c :=
  ofReal_mul_le' (by positivity)
    (mul_le_mul (dim_pow_le hk) hbx hb (by positivity)) c

theorem enorm_add3 (a b c : ℝ) : ‖a + b + c‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ + ‖c‖ₑ := by
  calc ‖a + b + c‖ₑ ≤ ‖a + b‖ₑ + ‖c‖ₑ := enorm_add_le _ _
    _ ≤ _ := by gcongr; exact enorm_add_le _ _

theorem enorm_add5 (a b c d x : ℝ) : ‖a + b + c + d + x‖ₑ ≤ ‖a‖ₑ + ‖b‖ₑ + ‖c‖ₑ + ‖d‖ₑ + ‖x‖ₑ := by
  calc ‖a + b + c + d + x‖ₑ ≤ ‖a + b + c + d‖ₑ + ‖x‖ₑ := enorm_add_le _ _
    _ ≤ ‖a + b + c‖ₑ + ‖d‖ₑ + ‖x‖ₑ := by gcongr; exact enorm_add_le _ _
    _ ≤ ‖a + b‖ₑ + ‖c‖ₑ + ‖d‖ₑ + ‖x‖ₑ := by gcongr; exact enorm_add_le _ _
    _ ≤ _ := by gcongr; exact enorm_add_le _ _

/-! ## The coefficients -/

section Coef

variable {c₁ : ℝ} (h : SUF N c₁) (R : WeaklyLocal N β) {t σ ε : ℝ} {A : Field ℤ (Lie N)}
  {φ : Pt ℤ → Lie N} (ht : t = β ^ (-(1 : ℝ) / 2)) (htp : 0 < t)
  (hz : ∀ f, ‖zs t σ A φ f‖ ≤ c₁ / 6) (hA : FinT R A) (hP : FinT R (Psi t σ A φ))
  (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
  (hK1 : ∀ f X, ‖K1 t σ A φ f (mid t X) - X‖ ≤ ε * ‖X‖)
  (hK2 : ∀ f X Y, ‖K2 t σ A φ f (mid t X) (mid t Y)‖ ≤ ε * (‖X‖ * ‖Y‖))
  (hK3 : ∀ f X Y Z, ‖K3 t σ A φ f (mid t X) (mid t Y) (mid t Z)‖ ≤ ε * (‖X‖ * ‖Y‖ * ‖Z‖))
include h ht htp hz hA hP hε0 hε1 hK1 hK2 hK3

theorem coef_diff_le (e f g : Link ℤ) (X₁ X₂ X₃ : Lie N) (h₁ : ‖X₁‖ ≤ 1) (h₂ : ‖X₂‖ ≤ 1)
    (h₃ : ‖X₃‖ ≤ 1) :
    ‖R.deriv A ![e, f, g] ![X₁, X₂, X₃] - R.deriv (Psi t σ A φ) ![e, f, g] ![X₁, X₂, X₃]‖ₑ ≤
      ENNReal.ofReal (8 * (dimL N + 1) ^ 3 * ε) *
        (coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e, f, g] Xs) +
          (if f = e then coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e, g] Xs) else 0) +
          (if g = e then coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e, f] Xs) else 0) +
          (if g = f then coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e, f] Xs) else 0) +
          (if f = e ∧ g = e then coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e] Xs) else 0)) := by
  have d3 := hP.isCml h.log h.pos R (l' := 2) (by norm_num)
  have d2 := hP.isCml h.log h.pos R (l' := 1) (by norm_num)
  have d1 := hP.isCml h.log h.pos R (l' := 0) (by norm_num)
  set P := Psi t σ A φ
  set Cd := (dimL N + 1) ^ 3 with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  set Y₁ := K1 t σ A φ e (mid t X₁)
  set Y₂ := K1 t σ A φ f (mid t X₂)
  set Y₃ := K1 t σ A φ g (mid t X₃)
  have g₁ : ‖Y₁ - X₁‖ ≤ ε := (hK1 e X₁).trans (by nlinarith [norm_nonneg X₁])
  have g₂ : ‖Y₂ - X₂‖ ≤ ε := (hK1 f X₂).trans (by nlinarith [norm_nonneg X₂])
  have g₃ : ‖Y₃ - X₃‖ ≤ ε := (hK1 g X₃).trans (by nlinarith [norm_nonneg X₃])
  have n₂ : ‖Y₂‖ ≤ 2 := by
    have := norm_le_insert' Y₂ X₂
    linarith [norm_sub_rev Y₂ X₂]
  have n₃ : ‖Y₃‖ ≤ 2 := by
    have := norm_le_insert' Y₃ X₃
    linarith [norm_sub_rev Y₃ X₃]
  have n₁ : ‖Y₁‖ ≤ 2 := by
    have := norm_le_insert' Y₁ X₁
    linarith [norm_sub_rev Y₁ X₁]
  rw [deriv_id2 h R t σ A φ ht htp hz hA hP e f g X₁ X₂ X₃]
  have e1 := coef3_sub d3 ![e, f, g] Y₁ Y₂ Y₃ X₁ X₂ X₃
  have hsplit : ∀ a b c d x y : ℝ, a + b + c + d + x - y = (a - y) + b + c + d + x := fun _ _ _ _ _ _ => by
    ring
  rw [hsplit, e1]
  -- the third derivative
  have hA3 : ‖R.deriv P ![e, f, g] ![Y₁ - X₁, Y₂, Y₃] + R.deriv P ![e, f, g] ![X₁, Y₂ - X₂, Y₃] +
      R.deriv P ![e, f, g] ![X₁, X₂, Y₃ - X₃]‖ₑ ≤
      ENNReal.ofReal (Cd * (7 * ε)) * coordDerivMax (fun Xs => R.deriv P ![e, f, g] Xs) := by
    have b1 := (enorm_coef3 d3 ![e, f, g] (Y₁ - X₁) Y₂ Y₃).trans (bnd_dim (x := 4 * ε) le_rfl
      (by positivity) (by
        calc ‖Y₁ - X₁‖ * ‖Y₂‖ * ‖Y₃‖ ≤ ε * 2 * 2 := by gcongr
          _ = 4 * ε := by ring) _)
    have b2 := (enorm_coef3 d3 ![e, f, g] X₁ (Y₂ - X₂) Y₃).trans (bnd_dim (x := 2 * ε) le_rfl
      (by positivity) (by
        calc ‖X₁‖ * ‖Y₂ - X₂‖ * ‖Y₃‖ ≤ 1 * ε * 2 := by gcongr
          _ = 2 * ε := by ring) _)
    have b3 := (enorm_coef3 d3 ![e, f, g] X₁ X₂ (Y₃ - X₃)).trans (bnd_dim (x := ε) le_rfl
      (by positivity) (by
        calc ‖X₁‖ * ‖X₂‖ * ‖Y₃ - X₃‖ ≤ 1 * 1 * ε := by gcongr
          _ = ε := by ring) _)
    calc _ ≤ _ := enorm_add3 _ _ _
      _ ≤ ENNReal.ofReal (Cd * (4 * ε)) * coordDerivMax (fun Xs => R.deriv P ![e, f, g] Xs) +
          ENNReal.ofReal (Cd * (2 * ε)) * coordDerivMax (fun Xs => R.deriv P ![e, f, g] Xs) +
          ENNReal.ofReal (Cd * ε) * coordDerivMax (fun Xs => R.deriv P ![e, f, g] Xs) := by
        gcongr
      _ = _ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring
  have hT2 : ‖R.deriv P ![e, g] ![if f = e then K2 t σ A φ e (mid t X₁) (mid t X₂) else 0, Y₃]‖ₑ ≤
      ENNReal.ofReal (Cd * (2 * ε)) *
        (if f = e then coordDerivMax (fun Xs => R.deriv P ![e, g] Xs) else 0) := by
    split_ifs with hfe
    · have hk := hK2 e X₁ X₂
      refine (enorm_coef2 d2 ![e, g] _ Y₃).trans (bnd_dim (by norm_num) (by positivity) ?_ _)
      calc ‖K2 t σ A φ e (mid t X₁) (mid t X₂)‖ * ‖Y₃‖ ≤ (ε * (‖X₁‖ * ‖X₂‖)) * 2 := by gcongr
        _ ≤ (ε * (1 * 1)) * 2 := by gcongr
        _ = 2 * ε := by ring
    · rw [show R.deriv P ![e, g] ![0, Y₃] = 0 from coef2_zero_left d2 _ _, enorm_zero, mul_zero]
  have hT3 : ‖R.deriv P ![e, f] ![if g = e then K2 t σ A φ e (mid t X₁) (mid t X₃) else 0, Y₂]‖ₑ ≤
      ENNReal.ofReal (Cd * (2 * ε)) *
        (if g = e then coordDerivMax (fun Xs => R.deriv P ![e, f] Xs) else 0) := by
    split_ifs with hge
    · have hk := hK2 e X₁ X₃
      refine (enorm_coef2 d2 ![e, f] _ Y₂).trans (bnd_dim (by norm_num) (by positivity) ?_ _)
      calc ‖K2 t σ A φ e (mid t X₁) (mid t X₃)‖ * ‖Y₂‖ ≤ (ε * (‖X₁‖ * ‖X₃‖)) * 2 := by gcongr
        _ ≤ (ε * (1 * 1)) * 2 := by gcongr
        _ = 2 * ε := by ring
    · rw [show R.deriv P ![e, f] ![0, Y₂] = 0 from coef2_zero_left d2 _ _, enorm_zero, mul_zero]
  have hT4 : ‖R.deriv P ![e, f] ![Y₁, if g = f then K2 t σ A φ f (mid t X₂) (mid t X₃) else 0]‖ₑ ≤
      ENNReal.ofReal (Cd * (2 * ε)) *
        (if g = f then coordDerivMax (fun Xs => R.deriv P ![e, f] Xs) else 0) := by
    split_ifs with hgf
    · have hk := hK2 f X₂ X₃
      refine (enorm_coef2 d2 ![e, f] Y₁ _).trans (bnd_dim (by norm_num) (by positivity) ?_ _)
      calc ‖Y₁‖ * ‖K2 t σ A φ f (mid t X₂) (mid t X₃)‖ ≤ 2 * (ε * (‖X₂‖ * ‖X₃‖)) := by gcongr
        _ ≤ 2 * (ε * (1 * 1)) := by gcongr
        _ = 2 * ε := by ring
    · rw [show R.deriv P ![e, f] ![Y₁, 0] = 0 from coef2_zero_right d2 _ _, enorm_zero, mul_zero]
  have hT5 : ‖R.deriv P ![e] ![if f = e ∧ g = e then
      K3 t σ A φ e (mid t X₁) (mid t X₂) (mid t X₃) else 0]‖ₑ ≤
      ENNReal.ofReal (Cd * ε) *
        (if f = e ∧ g = e then coordDerivMax (fun Xs => R.deriv P ![e] Xs) else 0) := by
    split_ifs with hfg
    · have hk := hK3 e X₁ X₂ X₃
      refine (enorm_coef1 d1 ![e] _).trans (bnd_dim (by norm_num) (by positivity) ?_ _)
      calc ‖K3 t σ A φ e (mid t X₁) (mid t X₂) (mid t X₃)‖ ≤ ε * (‖X₁‖ * ‖X₂‖ * ‖X₃‖) := hk
        _ ≤ ε * (1 * 1 * 1) := by gcongr
        _ = ε := by ring
    · rw [show R.deriv P ![e] ![0] = 0 from coef1_zero d1 _, enorm_zero, mul_zero]
  have k7 : ENNReal.ofReal (Cd * (7 * ε)) ≤ ENNReal.ofReal (8 * Cd * ε) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have k2 : ENNReal.ofReal (Cd * (2 * ε)) ≤ ENNReal.ofReal (8 * Cd * ε) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  have k1 : ENNReal.ofReal (Cd * ε) ≤ ENNReal.ofReal (8 * Cd * ε) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  calc _ ≤ _ := enorm_add5 _ _ _ _ _
    _ ≤ ENNReal.ofReal (Cd * (7 * ε)) * coordDerivMax (fun Xs => R.deriv P ![e, f, g] Xs) +
        ENNReal.ofReal (Cd * (2 * ε)) *
          (if f = e then coordDerivMax (fun Xs => R.deriv P ![e, g] Xs) else 0) +
        ENNReal.ofReal (Cd * (2 * ε)) *
          (if g = e then coordDerivMax (fun Xs => R.deriv P ![e, f] Xs) else 0) +
        ENNReal.ofReal (Cd * (2 * ε)) *
          (if g = f then coordDerivMax (fun Xs => R.deriv P ![e, f] Xs) else 0) +
        ENNReal.ofReal (Cd * ε) *
          (if f = e ∧ g = e then coordDerivMax (fun Xs => R.deriv P ![e] Xs) else 0) := by
      gcongr
    _ ≤ ENNReal.ofReal (8 * Cd * ε) * coordDerivMax (fun Xs => R.deriv P ![e, f, g] Xs) +
        ENNReal.ofReal (8 * Cd * ε) *
          (if f = e then coordDerivMax (fun Xs => R.deriv P ![e, g] Xs) else 0) +
        ENNReal.ofReal (8 * Cd * ε) *
          (if g = e then coordDerivMax (fun Xs => R.deriv P ![e, f] Xs) else 0) +
        ENNReal.ofReal (8 * Cd * ε) *
          (if g = f then coordDerivMax (fun Xs => R.deriv P ![e, f] Xs) else 0) +
        ENNReal.ofReal (8 * Cd * ε) *
          (if f = e ∧ g = e then coordDerivMax (fun Xs => R.deriv P ![e] Xs) else 0) := by
      gcongr
    _ = _ := by rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]

theorem cdm_diff_le (e f g : Link ℤ) :
    coordDerivMax (fun Xs => R.deriv A ![e, f, g] Xs - R.deriv (Psi t σ A φ) ![e, f, g] Xs) ≤
      ENNReal.ofReal (8 * (dimL N + 1) ^ 3 * ε) *
        (coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e, f, g] Xs) +
          (if f = e then coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e, g] Xs) else 0) +
          (if g = e then coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e, f] Xs) else 0) +
          (if g = f then coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e, f] Xs) else 0) +
          (if f = e ∧ g = e then coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) ![e] Xs) else 0)) := by
  refine iSup_le fun as => ?_
  have e' : (fun i => lieBasis N (as i)) =
      ![lieBasis N (as 0), lieBasis N (as 1), lieBasis N (as 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [← enorm_eq_nnnorm, e']
  exact coef_diff_le h R ht htp hz hA hP hε0 hε1 hK1 hK2 hK3 e f g _ _ _
    (le_of_eq (Lib.SUChart.norm_lieBasis _)) (le_of_eq (Lib.SUChart.norm_lieBasis _)) (le_of_eq (Lib.SUChart.norm_lieBasis _))

/-- **The row norm of `D³𝓡(A) - D³𝓡(Ψ(A))`.** -/
theorem row_diff_le (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    coefRowNorm (l' := 2) (fun es Xs => R.deriv A es Xs - R.deriv (Psi t σ A φ) es Xs) e D ≤
      ENNReal.ofReal (8 * (dimL N + 1) ^ 3 * ε) *
        (wlRowNorm R 2 (Psi t σ A φ) e D + wlRowNorm R 1 (Psi t σ A φ) e D +
          wlRowNorm R 1 (Psi t σ A φ) e D + wlRowNorm R 1 (Psi t σ A φ) e D +
          wlRowNorm R 0 (Psi t σ A φ) e D) := by
  set K := ENNReal.ofReal (8 * (dimL N + 1) ^ 3 * ε)
  set c : {k : ℕ} → (Fin k → Link ℤ) → ℝ≥0∞ :=
    fun es => coordDerivMax (fun Xs => R.deriv (Psi t σ A φ) es Xs)
  have r3 : wlRowNorm R 2 (Psi t σ A φ) e D =
      ∑' p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D * c ![e, p.1, p.2] := by
    unfold wlRowNorm coefRowNorm
    exact tsum_fin2 (fun es => wt es D * c es) e
  have r2 : wlRowNorm R 1 (Psi t σ A φ) e D = ∑' b, wt ![e, b] D * c ![e, b] := by
    unfold wlRowNorm coefRowNorm
    exact tsum_fin1 (fun es => wt es D * c es) e
  have r1 : wt ![e] D * c ![e] ≤ wlRowNorm R 0 (Psi t σ A φ) e D :=
    cdm_le_row0 (fun es Xs => R.deriv (Psi t σ A φ) es Xs) e hD
  refine le_trans (le_of_eq (tsum_fin2 (fun es => wt es D *
    coordDerivMax (fun Xs => R.deriv A es Xs - R.deriv (Psi t σ A φ) es Xs)) e)) ?_
  have hp : ∀ p : Link ℤ × Link ℤ, wt ![e, p.1, p.2] D *
      coordDerivMax (fun Xs => R.deriv A ![e, p.1, p.2] Xs - R.deriv (Psi t σ A φ) ![e, p.1, p.2] Xs) ≤
      K * (wt ![e, p.1, p.2] D * c ![e, p.1, p.2]) +
      K * (wt ![e, p.1, p.2] D * (if p.1 = e then c ![e, p.2] else 0)) +
      K * (wt ![e, p.1, p.2] D * (if p.2 = e then c ![e, p.1] else 0)) +
      K * (wt ![e, p.1, p.2] D * (if p.2 = p.1 then c ![e, p.1] else 0)) +
      K * (wt ![e, p.1, p.2] D * (if p.1 = e ∧ p.2 = e then c ![e] else 0)) := by
    intro p
    refine (mul_le_mul' le_rfl (cdm_diff_le h R ht htp hz hA hP hε0 hε1 hK1 hK2 hK3 e p.1 p.2)).trans
      (le_of_eq ?_)
    ring
  refine (ENNReal.tsum_le_tsum hp).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ← mul_add, ← mul_add, ← mul_add, ← mul_add, r3, r2]
  gcongr
  · exact rowsum_i1 c e hD
  · exact rowsum_i2 c e hD
  · exact rowsum_i3 c e hD
  · exact (rowsum_i4 (c ![e]) e hD).trans r1

end Coef

end YMFlow.M2.Proofs.GaugeStep
