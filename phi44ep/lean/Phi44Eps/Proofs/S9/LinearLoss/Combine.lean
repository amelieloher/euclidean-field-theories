module

public import Phi44Eps.Statements.S9.LinearEquation

/-!
# The combination of the orders

Paper `paper/phi44eps.tex`, Step 5 of the proof of Theorem 9.10 (lines 3306–3320), for general orders `ℓ₀ < ℓ₁`. The inputs are the bound e.src.gap for the orders above `ℓ₀` and the step e.src.step for the orders up to `ℓ₀`, in the two
cases `ϱ R ≥ R₀` and `ϱ R < R₀`. For a fixed `R` let `D_ℓ = sup_{R₀ ≤ r ≤ R} (r/R)^c ‖T_{ℓ,r}‖`. The step gives `D_ℓ ≤ D_ℓ/2 + …`, so the paper's iteration is not necessary. The orders are inserted into each other from above, and the terms with
a coupling are absorbed (`exists_combine`).
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearLoss

/-- The bracket in e.src.gap. -/
@[expose] noncomputable def bracket (gbar : ℝ → ℝ) (t s : ℕ → ℝ → ℝ≥0∞) (l : ℕ) (r : ℝ) : ℝ≥0∞ := ∑ j ∈ Icc 2 l, ENNReal.ofReal (gbar r ^ (j / 2)) * t (l + 1 - j) r + s l r

/-- The step e.src.step for the orders up to `ℓ₀`, and the bound for the lengths `R < R₀/ϱ`. -/
structure IsStep (l₀ : ℕ) (C ϱ R₀ : ℝ) (R₁ : ℝ≥0∞) (gbar : ℝ → ℝ) (t z s : ℕ → ℝ → ℝ≥0∞) : Prop where
  step : ∀ R : ℝ, R₀ ≤ ϱ * R → ENNReal.ofReal R < R₁ → ∀ l, 1 ≤ l → l ≤ l₀ →
    t l R ≤ t l (ϱ * R) / 4 + ENNReal.ofReal C * ⨆ r ∈ Set.Icc (ϱ * R) R, (z l r + t (l + 1) r + bracket gbar t s l r)
  start : ∀ R : ℝ, R₀ ≤ R → ϱ * R < R₀ → ENNReal.ofReal R < R₁ → ∀ l, 1 ≤ l → l ≤ l₀ →
    t l R ≤ ENNReal.ofReal C * t l R₀ + ENNReal.ofReal C * ⨆ r ∈ Set.Icc R₀ R, bracket gbar t s l r

/-- `sup_{R₀ ≤ r ≤ R} (r/R)^c f(r)`. -/
private noncomputable def wsup (c R₀ R : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) * f r

variable {c R₀ R : ℝ}

private theorem le_wsup {f : ℝ → ℝ≥0∞} {r : ℝ} (hr : r ∈ Set.Icc R₀ R) : ENNReal.ofReal ((r / R) ^ c) * f r ≤ wsup c R₀ R f :=
  le_iSup₂ (f := fun r (_ : r ∈ Set.Icc R₀ R) => ENNReal.ofReal ((r / R) ^ c) * f r) r hr

private theorem wsup_mono {f f' : ℝ → ℝ≥0∞} (h : ∀ r ∈ Set.Icc R₀ R, f r ≤ f' r) : wsup c R₀ R f ≤ wsup c R₀ R f' :=
  iSup₂_mono fun r hr => mul_le_mul_right (h r hr) _

private theorem wsup_add (f f' : ℝ → ℝ≥0∞) : wsup c R₀ R (fun r => f r + f' r) ≤ wsup c R₀ R f + wsup c R₀ R f' :=
  iSup₂_le fun r hr => by
    rw [mul_add]
    exact add_le_add (le_wsup hr) (le_wsup hr)

private theorem wsup_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ≥0∞) : wsup c R₀ R (fun r => ∑ i ∈ S, f i r) ≤ ∑ i ∈ S, wsup c R₀ R (f i) :=
  iSup₂_le fun r hr => by
    rw [mul_sum]
    exact sum_le_sum fun i _ => le_wsup hr

private theorem wsup_const_mul (a : ℝ≥0∞) (f : ℝ → ℝ≥0∞) : wsup c R₀ R (fun r => a * f r) = a * wsup c R₀ R f := by
  simp only [wsup, ENNReal.mul_iSup, mul_left_comm a]

private theorem ratio_mul (hR₀ : 0 < R₀) {u r : ℝ} (hu : R₀ ≤ u) (hr : R₀ ≤ r) (hR : R₀ ≤ R) : ENNReal.ofReal ((r / R) ^ c) * ENNReal.ofReal ((u / r) ^ c) = ENNReal.ofReal ((u / R) ^ c) := by
  have h1 := hR₀.trans_le hu
  have h2 := hR₀.trans_le hr
  have h3 := hR₀.trans_le hR
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

/-- Lengths with a ratio at least `ϱ` have comparable weights. -/
private theorem ratio_le (hc : 0 ≤ c) {ϱ : ℝ} (hϱ : 0 < ϱ) (hϱc : 1 / 2 ≤ ϱ ^ c) (hR : 0 < R) {u r : ℝ} (hr : 0 ≤ r) (h : ϱ * r ≤ u) : ENNReal.ofReal ((r / R) ^ c) ≤ 2 * ENNReal.ofReal ((u / R) ^ c) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (ϱ * (r / R)) ^ c ≤ (u / R) ^ c := Real.rpow_le_rpow (by positivity) (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h hR.le) hc
  rw [Real.mul_rpow hϱ.le (by positivity)] at h1
  have h2 : 0 ≤ (r / R) ^ c := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hϱc h2]

private theorem absorb {x a : ℝ≥0∞} (hx : x ≠ ⊤) (h : x ≤ x / 2 + a) : x ≤ 2 * a := by
  have h1 : x / 2 ≠ ⊤ := (ENNReal.div_lt_top hx (by norm_num)).ne
  have h2 : x / 2 ≤ a := by
    have h3 : x / 2 + x / 2 ≤ x / 2 + a := by rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_left h1).1 h3
  calc x = 2 * (x / 2) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
    _ ≤ _ := mul_le_mul_right h2 _

variable {l₀ l₁ : ℕ} {C ϱ gw : ℝ} {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {t z s : ℕ → ℝ → ℝ≥0∞}

private theorem bracket_le {r : ℝ} (h0 : 0 ≤ gbar r) (h1 : gbar r ≤ gw) (h2 : gw ≤ 1) {l : ℕ} (hl : l ≤ l₁) : bracket gbar t s l r ≤ ENNReal.ofReal gw * ∑ j ∈ Icc 1 l₁, t j r + s l r := by
  refine add_le_add ?_ le_rfl
  calc _ ≤ ∑ j ∈ Icc 2 l, ENNReal.ofReal gw * t (l + 1 - j) r := by
        refine sum_le_sum fun j hj => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hj2 := (mem_Icc.1 hj).1
        exact (pow_le_of_le_one h0 (h1.trans h2) (by omega)).trans h1
    _ = ENNReal.ofReal gw * ∑ j ∈ (Icc 2 l).image (fun j => l + 1 - j), t j r := by
        rw [← mul_sum, sum_image fun i hi j hj h => by
          have := mem_Icc.1 (mem_coe.1 hi)
          have := mem_Icc.1 (mem_coe.1 hj)
          omega]
    _ ≤ _ := mul_le_mul_right (sum_le_sum_of_subset fun j hj => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
        have := mem_Icc.1 hi
        exact mem_Icc.2 (by omega)) _

/-- One order below `ℓ₀`. -/
private theorem step_order (H : IsStep l₀ C ϱ R₀ R₁ gbar t z s) (hR₀ : 0 < R₀) (hc : 0 ≤ c) (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hϱc : 1 / 2 ≤ ϱ ^ c) (hR1 : ENNReal.ofReal R < R₁) {l : ℕ} (hl : 1 ≤ l) (hl₀ : l ≤ l₀)
    (hfin : wsup c R₀ R (t l) ≠ ⊤) :
    wsup c R₀ R (t l) ≤ 2 * (2 * ENNReal.ofReal C * (ENNReal.ofReal ((R₀ / R) ^ c) * t l R₀ + wsup c R₀ R fun r => z l r + t (l + 1) r + bracket gbar t s l r)) := by
  refine absorb hfin (iSup₂_le fun r hr => ?_)
  have hr0 := hR₀.trans_le hr.1
  have hRp := hr0.trans_le hr.2
  have hrR : ENNReal.ofReal r < R₁ := (ENNReal.ofReal_le_ofReal hr.2).trans_lt hR1
  set F : ℝ → ℝ≥0∞ := fun r => z l r + t (l + 1) r + bracket gbar t s l r with hF
  rcases le_or_gt R₀ (ϱ * r) with h | h
  · have h1 : ϱ * r ∈ Set.Icc R₀ R := ⟨h, (mul_le_of_le_one_left hr0.le hϱ1).trans hr.2⟩
    have h2 : ENNReal.ofReal ((r / R) ^ c) * (t l (ϱ * r) / 4) ≤ wsup c R₀ R (t l) / 2 := by
      calc _ ≤ 2 * ENNReal.ofReal ((ϱ * r / R) ^ c) * (t l (ϱ * r) / 4) := mul_le_mul_left (ratio_le hc hϱ hϱc hRp hr0.le le_rfl) _
        _ = ENNReal.ofReal ((ϱ * r / R) ^ c) * t l (ϱ * r) * (2 / 4) := by simp only [div_eq_mul_inv]; ring
        _ = ENNReal.ofReal ((ϱ * r / R) ^ c) * t l (ϱ * r) / 2 := by
          rw [div_eq_mul_inv _ (2 : ℝ≥0∞)]
          congr 1
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv, ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
        _ ≤ _ := ENNReal.div_le_div_right (le_wsup h1) _
    have h3 : ENNReal.ofReal ((r / R) ^ c) * ⨆ u ∈ Set.Icc (ϱ * r) r, F u ≤ 2 * wsup c R₀ R F := by
      simp only [ENNReal.mul_iSup]
      refine iSup₂_le fun u hu => ?_
      calc _ ≤ 2 * ENNReal.ofReal ((u / R) ^ c) * F u := mul_le_mul_left (ratio_le hc hϱ hϱc hRp hr0.le hu.1) _
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (le_wsup ⟨h.trans hu.1, hu.2.trans hr.2⟩) _
    calc _ ≤ ENNReal.ofReal ((r / R) ^ c) * (t l (ϱ * r) / 4 + ENNReal.ofReal C * ⨆ u ∈ Set.Icc (ϱ * r) r, F u) := mul_le_mul_right (H.step r h hrR l hl hl₀) _
      _ = ENNReal.ofReal ((r / R) ^ c) * (t l (ϱ * r) / 4) + ENNReal.ofReal C * (ENNReal.ofReal ((r / R) ^ c) * ⨆ u ∈ Set.Icc (ϱ * r) r, F u) := by ring
      _ ≤ wsup c R₀ R (t l) / 2 + ENNReal.ofReal C * (2 * wsup c R₀ R F) := add_le_add h2 (mul_le_mul_right h3 _)
      _ ≤ _ := add_le_add le_rfl (by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal C) 2]
        exact mul_le_mul_right le_add_self _)
  · have h3 : ENNReal.ofReal ((r / R) ^ c) * ⨆ u ∈ Set.Icc R₀ r, bracket gbar t s l u ≤ 2 * wsup c R₀ R F := by
      simp only [ENNReal.mul_iSup]
      refine iSup₂_le fun u hu => ?_
      calc _ ≤ 2 * ENNReal.ofReal ((u / R) ^ c) * F u := mul_le_mul' (ratio_le hc hϱ hϱc hRp hr0.le (h.le.trans hu.1)) le_add_self
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (le_wsup ⟨hu.1, hu.2.trans hr.2⟩) _
    calc _ ≤ ENNReal.ofReal ((r / R) ^ c) * (ENNReal.ofReal C * t l R₀ + ENNReal.ofReal C * ⨆ u ∈ Set.Icc R₀ r, bracket gbar t s l u) := mul_le_mul_right (H.start r hr.1 h hrR l hl hl₀) _
      _ = ENNReal.ofReal C * (ENNReal.ofReal ((r / R) ^ c) * t l R₀) + ENNReal.ofReal C * (ENNReal.ofReal ((r / R) ^ c) * ⨆ u ∈ Set.Icc R₀ r, bracket gbar t s l u) := by ring
      _ ≤ ENNReal.ofReal C * (2 * ENNReal.ofReal ((R₀ / R) ^ c) * t l R₀) + ENNReal.ofReal C * (2 * wsup c R₀ R F) :=
        add_le_add (mul_le_mul_right (mul_le_mul_left (ratio_le hc hϱ hϱc hRp hr0.le h.le) _) _) (mul_le_mul_right h3 _)
      _ = 2 * ENNReal.ofReal C * (ENNReal.ofReal ((R₀ / R) ^ c) * t l R₀ + wsup c R₀ R F) := by ring
      _ ≤ _ := le_add_self

/-- One order above `ℓ₀`. -/
private theorem gap_order (hR₀ : 0 < R₀) (hC : 0 ≤ C) (hR1 : ENNReal.ofReal R < R₁) {l : ℕ}
    (H : ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → t l R ≤ ENNReal.ofReal (C * (R₀ / R) ^ c) * t l R₀ + ENNReal.ofReal C * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) * bracket gbar t s l r) :
    wsup c R₀ R (t l) ≤ ENNReal.ofReal C * (ENNReal.ofReal ((R₀ / R) ^ c) * t l R₀ + wsup c R₀ R (bracket gbar t s l)) := by
  refine iSup₂_le fun r hr => ?_
  have hR : R₀ ≤ R := hr.1.trans hr.2
  have h1 : ENNReal.ofReal ((r / R) ^ c) * ⨆ u ∈ Set.Icc R₀ r, ENNReal.ofReal ((u / r) ^ c) * bracket gbar t s l u ≤ wsup c R₀ R (bracket gbar t s l) := by
    simp only [ENNReal.mul_iSup]
    refine iSup₂_le fun u hu => ?_
    rw [← mul_assoc, ratio_mul hR₀ hu.1 hr.1 hR]
    exact le_wsup ⟨hu.1, hu.2.trans hr.2⟩
  calc _ ≤ ENNReal.ofReal ((r / R) ^ c) * (ENNReal.ofReal (C * (R₀ / r) ^ c) * t l R₀ + ENNReal.ofReal C * ⨆ u ∈ Set.Icc R₀ r, ENNReal.ofReal ((u / r) ^ c) * bracket gbar t s l u) :=
        mul_le_mul_right (H r hr.1 ((ENNReal.ofReal_le_ofReal hr.2).trans_lt hR1)) _
    _ = ENNReal.ofReal C * (ENNReal.ofReal ((r / R) ^ c) * ENNReal.ofReal ((R₀ / r) ^ c) * t l R₀ + ENNReal.ofReal ((r / R) ^ c) * ⨆ u ∈ Set.Icc R₀ r, ENNReal.ofReal ((u / r) ^ c) * bracket gbar t s l u) := by
        rw [ENNReal.ofReal_mul hC]; ring
    _ ≤ _ := by
        rw [ratio_mul hR₀ le_rfl hr.1 hR]
        exact mul_le_mul_right (add_le_add le_rfl h1) _

/-- **Step 5** of the proof of Theorem 9.10, for general orders: the gap for the orders above `ℓ₀` and the step for the orders up to `ℓ₀` give both bounds, if the couplings are small. The constant `C'` and the bound of the coupling depend on `C`
and `ℓ₁` only. -/
theorem exists_combine (l₁ : ℕ) {C : ℝ} (hC : 1 ≤ C) : ∃ C' : ℝ, 0 < C' ∧ ∃ gw₀ : ℝ, 0 < gw₀ ∧ ∀ {l₀ : ℕ} {c ϱ gw R₀ : ℝ} {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {t z s : ℕ → ℝ → ℝ≥0∞}, l₀ < l₁ → 0 < R₀ → 0 ≤ c → 0 < ϱ → ϱ ≤ 1 →
    1 / 2 ≤ ϱ ^ c → gw ≤ gw₀ → (∀ r : ℝ, R₀ ≤ r → ENNReal.ofReal r < R₁ → 0 ≤ gbar r ∧ gbar r ≤ gw) →
    (∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ r ∈ Set.Icc R₀ R, ∀ l, 1 ≤ l → l ≤ l₁ → t l r ≤ M) →
    (∀ l, l₀ < l → l ≤ l₁ → ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ →
      t l R ≤ ENNReal.ofReal (C * (R₀ / R) ^ c) * t l R₀ + ENNReal.ofReal C * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) * bracket gbar t s l r) →
    IsStep l₀ C ϱ R₀ R₁ gbar t z s → LinearEquationBounds l₀ l₁ c C' R₀ R₁ gbar t z s := by
  have hC0 : 0 < C := by linarith
  set K : ℝ := (l₁ + 1) * (24 * C) ^ (l₁ + 1) with hK
  have h24 : 1 ≤ (24 * C) ^ (l₁ + 1) := one_le_pow₀ (by linarith)
  have hK1 : C ≤ K := by
    have h1 : C ≤ (24 * C) ^ (l₁ + 1) := by
      calc C ≤ 24 * C := by linarith
        _ ≤ _ := le_self_pow₀ (by linarith) (by omega)
    exact h1.trans (le_mul_of_one_le_left (by linarith) (by linarith [(Nat.cast_nonneg l₁ : (0 : ℝ) ≤ l₁)]))
  have hK0 : 0 < K := hC0.trans_le hK1
  refine ⟨2 * K, by positivity, (2 * K)⁻¹, by positivity, ?_⟩
  intro l₀ c ϱ gw R₀ R₁ gbar t z s hl hR₀ hc hϱ hϱ1 hϱc hgw hg hfin hgap hstep
  have hgw1 : gw ≤ 1 := hgw.trans (inv_le_one_of_one_le₀ (by linarith))
  constructor
  · intro R h1 h2 l h3 h4
    refine (hgap l h3 h4 R h1 h2).trans ?_
    have hr : 0 ≤ (R₀ / R) ^ c := Real.rpow_nonneg (div_nonneg hR₀.le (hR₀.le.trans h1)) _
    exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hr)) _) (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
  · intro R hR hR1
    have hRp := hR₀.trans_le hR
    let D : ℕ → ℝ≥0∞ := fun l => wsup c R₀ R (t l)
    let X : ℝ≥0∞ := ∑ j ∈ Icc 1 l₁, D j
    let Y : ℝ≥0∞ := ENNReal.ofReal ((R₀ / R) ^ c) * ∑ j ∈ Icc 1 l₁, t j R₀
    let Z : ℝ≥0∞ := wsup c R₀ R fun r => ∑ j ∈ Icc 1 l₀, z j r + ∑ j ∈ Icc 1 l₁, s j r
    let E : ℝ≥0∞ := Y + Z + ENNReal.ofReal gw * X
    obtain ⟨M, hM, hbd⟩ := hfin R hR hR1
    have hD (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ l₁) : D l ≠ ⊤ := by
      refine ne_top_of_le_ne_top hM (iSup₂_le fun r hr => ?_)
      have h3 : (r / R) ^ c ≤ 1 := Real.rpow_le_one (div_nonneg (hR₀.le.trans hr.1) hRp.le) ((div_le_one hRp).2 hr.2) hc
      calc _ ≤ 1 * t l r := mul_le_mul_left ((ENNReal.ofReal_le_ofReal h3).trans_eq ENNReal.ofReal_one) _
        _ ≤ M := by rw [one_mul]; exact hbd r hr l h1 h2
    have hY (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ l₁) : ENNReal.ofReal ((R₀ / R) ^ c) * t l R₀ ≤ Y := mul_le_mul_right (single_le_sum (f := fun j => t j R₀) (fun _ _ => zero_le) (mem_Icc.2 ⟨h1, h2⟩)) _
    have hB (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ l₁) (f : ℝ → ℝ≥0∞) (hf : ∀ r, f r + s l r ≤ ∑ j ∈ Icc 1 l₀, z j r + ∑ j ∈ Icc 1 l₁, s j r) : wsup c R₀ R (fun r => f r + bracket gbar t s l r) ≤ Z + ENNReal.ofReal gw * X := by
      calc _ ≤ wsup c R₀ R fun r => (∑ j ∈ Icc 1 l₀, z j r + ∑ j ∈ Icc 1 l₁, s j r) + ENNReal.ofReal gw * ∑ j ∈ Icc 1 l₁, t j r := wsup_mono fun r hr => by
            obtain ⟨h3, h4⟩ := hg r hr.1 ((ENNReal.ofReal_le_ofReal hr.2).trans_lt hR1)
            calc _ ≤ f r + (ENNReal.ofReal gw * ∑ j ∈ Icc 1 l₁, t j r + s l r) := add_le_add le_rfl (bracket_le h3 h4 hgw1 h2)
              _ = f r + s l r + ENNReal.ofReal gw * ∑ j ∈ Icc 1 l₁, t j r := by ring
              _ ≤ _ := add_le_add (hf r) le_rfl
        _ ≤ Z + wsup c R₀ R fun r => ENNReal.ofReal gw * ∑ j ∈ Icc 1 l₁, t j r := wsup_add _ _
        _ ≤ _ := add_le_add le_rfl (by rw [wsup_const_mul]; exact mul_le_mul_right (wsup_sum _ _) _)
    have hs (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ l₁) (r : ℝ) : s l r ≤ ∑ j ∈ Icc 1 l₁, s j r := single_le_sum (f := fun j => s j r) (fun _ _ => zero_le) (mem_Icc.2 ⟨h1, h2⟩)
    have hz (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ l₀) (r : ℝ) : z l r ≤ ∑ j ∈ Icc 1 l₀, z j r := single_le_sum (f := fun j => z j r) (fun _ _ => zero_le) (mem_Icc.2 ⟨h1, h2⟩)
    -- the orders above `ℓ₀`
    have hhigh (l : ℕ) (h1 : l₀ < l) (h2 : l ≤ l₁) : D l ≤ ENNReal.ofReal C * E := by
      refine (gap_order hR₀ hC0.le hR1 fun R h3 h4 => hgap l h1 h2 R h3 h4).trans (mul_le_mul_right ?_ _)
      have h5 := hB l (by omega) h2 (fun _ => 0) fun r => by rw [zero_add]; exact (hs l (by omega) h2 r).trans le_add_self
      simp only [zero_add] at h5
      calc _ ≤ Y + (Z + ENNReal.ofReal gw * X) := add_le_add (hY l (by omega) h2) h5
        _ = E := (add_assoc _ _ _).symm
    -- the orders up to `ℓ₀`
    have hlow (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ l₀) : D l ≤ 4 * ENNReal.ofReal C * (E + D (l + 1)) := by
      refine (step_order hstep hR₀ hc hϱ hϱ1 hϱc hR1 h1 h2 (hD l h1 (by omega))).trans ?_
      have h5 := hB l h1 (by omega) (z l) fun r => add_le_add (hz l h1 h2 r) (hs l h1 (by omega) r)
      have h6 : wsup c R₀ R (fun r => z l r + t (l + 1) r + bracket gbar t s l r) ≤ Z + ENNReal.ofReal gw * X + D (l + 1) := by
        calc _ = wsup c R₀ R fun r => (z l r + bracket gbar t s l r) + t (l + 1) r := by congr 1; funext r; ring
          _ ≤ _ := (wsup_add _ _).trans (add_le_add h5 le_rfl)
      calc _ ≤ 2 * (2 * ENNReal.ofReal C * (Y + (Z + ENNReal.ofReal gw * X + D (l + 1)))) := by gcongr; exact hY l h1 (by omega)
        _ = _ := by simp only [E]; ring
    have hC1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC
    have hq : (1 : ℝ≥0∞) ≤ 24 * ENNReal.ofReal C := hC1.trans (le_mul_of_one_le_left zero_le (by norm_num))
    have hind (k : ℕ) (hk : k < l₁) : D (l₁ - k) ≤ (24 * ENNReal.ofReal C) ^ (k + 1) * E := by
      have hhigh' (h : l₀ < l₁ - k) : D (l₁ - k) ≤ (24 * ENNReal.ofReal C) ^ (k + 1) * E :=
        (hhigh _ h (Nat.sub_le _ _)).trans (mul_le_mul_left ((le_mul_of_one_le_left zero_le (by norm_num)).trans (le_self_pow₀ hq (by omega))) _)
      induction k with
      | zero => exact hhigh' (by omega)
      | succ k ih =>
        by_cases h : l₀ < l₁ - (k + 1)
        · exact hhigh' h
        · have h1 := hlow (l₁ - (k + 1)) (by omega) (by omega)
          rw [show l₁ - (k + 1) + 1 = l₁ - k by omega] at h1
          have h2 : D (l₁ - k) ≤ (24 * ENNReal.ofReal C) ^ (k + 1) * E := by
            refine ih (by omega) fun h => ?_
            exact (hhigh _ h (Nat.sub_le _ _)).trans (mul_le_mul_left ((le_mul_of_one_le_left zero_le (by norm_num)).trans (le_self_pow₀ hq (by omega))) _)
          have h3 : E ≤ (24 * ENNReal.ofReal C) ^ (k + 1) * E := le_mul_of_one_le_left zero_le (one_le_pow₀ hq)
          calc _ ≤ 4 * ENNReal.ofReal C * ((24 * ENNReal.ofReal C) ^ (k + 1) * E + (24 * ENNReal.ofReal C) ^ (k + 1) * E) := h1.trans (mul_le_mul_right (add_le_add h3 h2) _)
            _ = 8 * ENNReal.ofReal C * ((24 * ENNReal.ofReal C) ^ (k + 1) * E) := by ring
            _ ≤ 24 * ENNReal.ofReal C * ((24 * ENNReal.ofReal C) ^ (k + 1) * E) := by gcongr; norm_num
            _ = _ := by rw [pow_succ _ (k + 1)]; ring
    have hKe : ENNReal.ofReal K = (l₁ + 1) * (24 * ENNReal.ofReal C) ^ (l₁ + 1) := by
      rw [hK, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast]
      simp
    have hXE : X ≤ ENNReal.ofReal K * E := by
      calc X ≤ ∑ _j ∈ Icc 1 l₁, (24 * ENNReal.ofReal C) ^ (l₁ + 1) * E := by
            refine sum_le_sum fun j hj => ?_
            obtain ⟨h1, h2⟩ := mem_Icc.1 hj
            have h3 := hind (l₁ - j) (by omega)
            rw [Nat.sub_sub_self h2] at h3
            exact h3.trans (mul_le_mul_left (pow_le_pow_right₀ hq (by omega)) _)
        _ = l₁ * ((24 * ENNReal.ofReal C) ^ (l₁ + 1) * E) := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ _ := by
          rw [hKe, mul_assoc]
          exact mul_le_mul_left le_self_add _
    have hXfin : X ≠ ⊤ := (ENNReal.sum_lt_top.2 fun j hj => (hD j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2).lt_top).ne
    have hsmall : ENNReal.ofReal K * (ENNReal.ofReal gw * X) ≤ X / 2 := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK0.le, ENNReal.div_eq_inv_mul]
      refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal (?_ : K * gw ≤ 2⁻¹)).trans_eq ?_) _
      · calc K * gw ≤ K * (2 * K)⁻¹ := mul_le_mul_of_nonneg_left hgw hK0.le
          _ = _ := by field_simp
      · rw [ENNReal.ofReal_inv_of_pos two_pos]
        simp
    have hX : X ≤ 2 * (ENNReal.ofReal K * (Y + Z)) := absorb hXfin (by
      calc X ≤ ENNReal.ofReal K * (ENNReal.ofReal gw * X) + ENNReal.ofReal K * (Y + Z) := hXE.trans_eq (by simp only [E]; ring)
        _ ≤ _ := add_le_add hsmall le_rfl)
    have hself (j : ℕ) : t j R ≤ D j := by
      have h1 : ENNReal.ofReal ((R / R) ^ c) * t j R ≤ D j := le_wsup ⟨hR, le_rfl⟩
      rwa [div_self hRp.ne', Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
    calc _ ≤ X := sum_le_sum fun j _ => hself j
      _ ≤ _ := hX
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K), ENNReal.ofReal_mul zero_le_two]
        simp only [Y, Z, wsup, ENNReal.ofReal_ofNat]
        ring

end Phi44Eps.Proofs.LinearLoss
