module
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Taylor.Taylor04

/-!
# l.localisation: the row sums of the terms (proof of (i), 10:94-97)

For a set `S` of terms which reach distance at least `R₀` from `e`, the termwise row sum is at most
`P β^k exp(-a R₀/4)`, `a = c/(1+(log β)²)`, with `P`, `k` depending on the constants of (e.decay) and on
`D` only. The distance lemmas are copied from M2 `Proofs/Covariant/Sum.lean` (not imported).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Localisation

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Distances -/

/-- The largest distance from `e` to a link of the support of `t`. -/
def rad (e : Link ℤ) (t : Pt ℤ × Finset (Link ℤ)) : ℕ := (Lib.Misc.supp t).sup (ldist e)

theorem ldist_le_rad {e f : Link ℤ} {t : Pt ℤ × Finset (Link ℤ)} (hf : f ∈ Lib.Misc.supp t) :
    ldist e f ≤ rad e t :=
  Finset.le_sup (f := ldist e) hf

theorem exists_rad {e : Link ℤ} {t : Pt ℤ × Finset (Link ℤ)} (he : e ∈ Lib.Misc.supp t) :
    ∃ f ∈ Lib.Misc.supp t, ldist e f = rad e t := by
  obtain ⟨f, hf, h⟩ := Finset.exists_mem_eq_sup (Lib.Misc.supp t) ⟨e, he⟩ (ldist e)
  exact ⟨f, hf, h.symm⟩

theorem tupleDiam_le_rad {l : ℕ} (e : Link ℤ) {t : Pt ℤ × Finset (Link ℤ)} (fs : Fin l → Link ℤ)
    (h : ∀ i, fs i ∈ Lib.Misc.supp t) : tupleDiam fs ≤ 2 * rad e t := by
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  calc ldist (fs st.1) (fs st.2) ≤ ldist (fs st.1) e + ldist e (fs st.2) := Lib.Misc.ldist_triangle _ _ _
    _ ≤ rad e t + rad e t := by
        rw [Lib.Series.ldist_comm (fs st.1)]
        exact Nat.add_le_add (ldist_le_rad (h _)) (ldist_le_rad (h _))
    _ = 2 * rad e t := by ring

/-! ## Elementary inequalities -/

/-! ## The row sum over a set of terms -/

variable {β : ℝ} (R : WeaklyLocal N β)

/-- The sum over `es` of the sizes of the derivatives of a term at `(e, es)`. -/
abbrev rowG (l' : ℕ) (A : Field ℤ (Lie N)) (e : Link ℤ) (t : Pt ℤ × Finset (Link ℤ)) : ℝ≥0∞ :=
  ∑' es : Fin l' → Link ℤ, dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ)

theorem rowG_eq_zero {l' : ℕ} {A : Field ℤ (Lie N)} {e : Link ℤ} {t : Pt ℤ × Finset (Link ℤ)}
    (he : e ∉ Lib.Misc.supp t) : rowG R l' A e t = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun es => ?_
  exact Lib.Taylor.dirDerivSup_term_eq_zero R t A _ 0 (by simpa using he)

/-- Step 1: the weights are bounded through the radius of the term. -/
theorem termRowSum_le_rad (S : Set (Pt ℤ × Finset (Link ℤ))) (l' : ℕ) (A : Field ℤ (Lie N))
    (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) (Q : ℕ → ℝ≥0∞)
    (hQ : ∀ r : ℕ, ENNReal.ofReal ((1 + 2 * (r : ℝ)) ^ D) ≤ Q r) :
    termRowSum R S l' A e D ≤ ∑' t : S, Q (rad e t) * rowG R l' A e t := by
  unfold termRowSum
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun es => ?_
  by_cases h : ∀ i, (Fin.cons e es : Fin (l' + 1) → Link ℤ) i ∈ Lib.Misc.supp t.1
  · gcongr
    refine le_trans ?_ (hQ (rad e t.1))
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (by positivity) _ hD
    have h1 := tupleDiam_le_rad e _ h
    have h2 : (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ) : ℝ) ≤ 2 * (rad e t.1 : ℝ) := by
      exact_mod_cast h1
    linarith
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Lib.Taylor.dirDerivSup_term_eq_zero R t.1 A _ i hi]
    simp

/-- Step 2: the terms of radius `r` are summed by (e.decay) at `r`. -/
theorem rad_sum_le {c C₀ : ℝ} (hdec : HasDecayOf R.a β c C₀) (S : Set (Pt ℤ × Finset (Link ℤ)))
    {l' : ℕ} (hl : l' < 3) (A : Field ℤ (Lie N)) (e : Link ℤ) (R₀ : ℝ)
    (hS : ∀ t ∈ S, e ∈ Lib.Misc.supp t → ∃ f ∈ Lib.Misc.supp t, R₀ ≤ (ldist e f : ℝ)) (Q : ℕ → ℝ≥0∞) :
    ∑' t : S, Q (rad e t) * rowG R l' A e t ≤
      ∑' r : ℕ, if R₀ ≤ r then Q r * ENNReal.ofReal (C₀ * β ^ C₀ *
        Real.exp (-(c * r / (1 + Real.log β ^ 2)))) else 0 := by
  have h1 : ∀ t : S, Q (rad e t) * rowG R l' A e t =
      ∑' r : ℕ, if r = rad e t then Q r * rowG R l' A e t else 0 := fun t => by
    rw [tsum_ite_eq (rad e t) (fun r => Q r * rowG R l' A e t)]
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun r => ?_
  have hsupp : ∀ t : Pt ℤ × Finset (Link ℤ), rowG R l' A e t ≠ 0 → e ∈ Lib.Misc.supp t := by
    intro t ht
    by_contra he
    exact ht (rowG_eq_zero R he)
  split_ifs with hR
  · set T : Set (Pt ℤ × Finset (Link ℤ)) :=
      {t | e ∈ shiftLinks t.1 t.2 ∧ ∃ f ∈ shiftLinks t.1 t.2, (r : ℝ) ≤ (ldist e f : ℝ)}
    have hpt : ∀ t : S, (if r = rad e t then Q r * rowG R l' A e t else 0) ≤
        T.indicator (fun t => Q r * rowG R l' A e t) t := by
      intro t
      split_ifs with hr
      · by_cases h0 : rowG R l' A e t = 0
        · simp [h0]
        · have he := hsupp t h0
          obtain ⟨f, hf, hfe⟩ := exists_rad he
          have hT : (t : Pt ℤ × Finset (Link ℤ)) ∈ T :=
            ⟨he, f, hf, by rw [hfe, hr]⟩
          rw [Set.indicator_of_mem hT]
      · exact zero_le
    calc _ ≤ ∑' t : S, T.indicator (fun t => Q r * rowG R l' A e t) t := ENNReal.tsum_le_tsum hpt
      _ ≤ ∑' t, T.indicator (fun t => Q r * rowG R l' A e t) t := Lib.Series.tsum_subtype_le' S _
      _ = ∑' t : T, Q r * rowG R l' A e t := (tsum_subtype T _).symm
      _ = Q r * ∑' t : T, rowG R l' A e t := ENNReal.tsum_mul_left
      _ ≤ _ := by
        gcongr
        exact hdec l' hl A e r (Nat.cast_nonneg r)
  · refine le_of_eq (ENNReal.tsum_eq_zero.2 fun t => ?_)
    split_ifs with hr
    · by_cases h0 : rowG R l' A e t = 0
      · simp [h0]
      · exfalso
        obtain ⟨f, hf, hfR⟩ := hS t t.2 (hsupp t h0)
        have := ldist_le_rad (e := e) hf
        have h3 : (ldist e f : ℝ) ≤ r := by rw [hr]; exact_mod_cast this
        exact hR (hfR.trans h3)
    · rfl

/-! ## The constants -/

/-- The constant `P` of the main estimate. -/
def Pc (c C₀ D : ℝ) : ℝ :=
  (⌈D⌉₊.factorial : ℝ) * 8 ^ ⌈D⌉₊ * (1 / c) ^ ⌈D⌉₊ * Real.exp (c / 4) * C₀ * (1 + 8 / c)

/-- The exponent `k` of the main estimate. -/
def kc (C₀ D : ℝ) : ℝ := C₀ + 2 * (⌈D⌉₊ : ℝ) + 2

theorem Pc_nonneg {c C₀ : ℝ} (hc : 0 < c) (hC : 0 < C₀) (D : ℝ) : 0 ≤ Pc c C₀ D := by
  unfold Pc; positivity

theorem log_le_self {β : ℝ} (hβ : 1 ≤ β) : Real.log β ≤ β := by
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < β); linarith

theorem one_add_log_sq_le {β : ℝ} (hβ : 1 ≤ β) : 1 + Real.log β ^ 2 ≤ 2 * β ^ 2 := by
  have h0 := Real.log_nonneg hβ
  have h1 := log_le_self hβ
  nlinarith

/-- Step 4: the real constants. -/
theorem stepD {c C₀ D β : ℝ} (hc : 0 < c) (hC : 0 < C₀) (hβ : 1 ≤ β) :
    (⌈D⌉₊.factorial : ℝ) * (4 / (c / (1 + Real.log β ^ 2))) ^ ⌈D⌉₊ *
          Real.exp (c / (1 + Real.log β ^ 2) / 4) * (C₀ * β ^ C₀) *
        (1 - Real.exp (-(c / (1 + Real.log β ^ 2) / 4)))⁻¹ ≤ Pc c C₀ D * β ^ kc C₀ D := by
  set Λ := 1 + Real.log β ^ 2
  set n := ⌈D⌉₊
  have hΛ1 : 1 ≤ Λ := by have := sq_nonneg (Real.log β); simp only [Λ]; linarith
  have hΛ : Λ ≤ 2 * β ^ 2 := one_add_log_sq_le hβ
  have hβ0 : 0 < β := by linarith
  have ha : 0 < c / Λ := by positivity
  have hb2 : 1 ≤ β ^ 2 := by nlinarith
  have k1 : 4 / (c / Λ) ≤ 8 * β ^ 2 / c := by
    rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hc]; linarith
  have k2 : Real.exp (c / Λ / 4) ≤ Real.exp (c / 4) := by
    gcongr; exact div_le_self hc.le hΛ1
  have k3 : (1 - Real.exp (-(c / Λ / 4)))⁻¹ ≤ (1 + 8 / c) * β ^ 2 := by
    refine (Lib.Series.inv_one_sub_exp_le ha).trans ?_
    rw [div_div_eq_mul_div]
    have : 4 * Λ / c ≤ 8 / c * β ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]; linarith
    nlinarith
  have hk : β ^ kc C₀ D = β ^ C₀ * (β ^ 2) ^ n * β ^ 2 := by
    unfold kc
    rw [Real.rpow_add hβ0, Real.rpow_add hβ0, Real.rpow_two, ← pow_mul,
      show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hk]
  have hpow : (4 / (c / Λ)) ^ n ≤ (8 * β ^ 2 / c) ^ n := pow_le_pow_left₀ (by positivity) k1 n
  have e : (8 * β ^ 2 / c) ^ n = 8 ^ n * (1 / c) ^ n * (β ^ 2) ^ n := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  calc _ ≤ (n.factorial : ℝ) * (8 * β ^ 2 / c) ^ n * Real.exp (c / 4) * (C₀ * β ^ C₀) *
        ((1 + 8 / c) * β ^ 2) := by
          have k0 : 0 ≤ (1 - Real.exp (-(c / Λ / 4)))⁻¹ := by
            have : Real.exp (-(c / Λ / 4)) < 1 := Real.exp_lt_one_iff.2 (by
              have : 0 < c / Λ / 4 := by positivity
              linarith)
            exact inv_nonneg.2 (by linarith)
          gcongr
    _ = _ := by rw [e]; unfold Pc; ring

/-- **The main estimate.** -/
theorem termRowSum_main {c C₀ : ℝ} (hc : 0 < c) (hC : 0 < C₀) (hdec : HasDecayOf R.a β c C₀)
    (hβ : 1 ≤ β) (S : Set (Pt ℤ × Finset (Link ℤ))) {l' : ℕ} (hl : l' < 3) (A : Field ℤ (Lie N))
    (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) (R₀ : ℝ)
    (hS : ∀ t ∈ S, e ∈ Lib.Misc.supp t → ∃ f ∈ Lib.Misc.supp t, R₀ ≤ (ldist e f : ℝ)) :
    termRowSum R S l' A e D ≤ ENNReal.ofReal (Pc c C₀ D * β ^ kc C₀ D *
      Real.exp (-(c / (1 + Real.log β ^ 2) * R₀ / 4))) := by
  set Λ := 1 + Real.log β ^ 2
  have hΛ : 0 < Λ := by positivity
  set a := c / Λ
  have ha : 0 < a := by positivity
  set K := (⌈D⌉₊.factorial : ℝ) * (4 / a) ^ ⌈D⌉₊ * Real.exp (a / 4)
  have hK : 0 ≤ K := by positivity
  have hB : 0 ≤ C₀ * β ^ C₀ := by have : 0 < β := by linarith
                                  positivity
  have hQ : ∀ r : ℕ, ENNReal.ofReal ((1 + 2 * (r : ℝ)) ^ D) ≤
      ENNReal.ofReal (K * Real.exp (a * r / 2)) := fun r =>
    ENNReal.ofReal_le_ofReal (Lib.Series.one_add_rpow_le_exp ha D (Nat.cast_nonneg r))
  refine (termRowSum_le_rad R S l' A e hD _ hQ).trans ((rad_sum_le R hdec S hl A e R₀ hS
    (fun r => ENNReal.ofReal (K * Real.exp (a * r / 2)))).trans ?_)
  have hex : ∀ r : ℕ, Real.exp (-(c * r / (1 + Real.log β ^ 2))) = Real.exp (-(a * r)) := fun r => by
    congr 2; exact (div_mul_eq_mul_div c Λ (r : ℝ)).symm
  simp_rw [hex]
  refine (Lib.Series.geom_sum_le hK hB ha).trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 := stepD (D := D) hc hC hβ
  have hE : 0 ≤ Real.exp (-(a * R₀ / 4)) := (Real.exp_pos _).le
  calc K * (C₀ * β ^ C₀) * Real.exp (-(a * R₀ / 4)) * (1 - Real.exp (-(a / 4)))⁻¹ =
      (K * (C₀ * β ^ C₀) * (1 - Real.exp (-(a / 4)))⁻¹) * Real.exp (-(a * R₀ / 4)) := by ring
    _ ≤ (Pc c C₀ D * β ^ kc C₀ D) * Real.exp (-(a * R₀ / 4)) := by gcongr
    _ = _ := by congr 2

end YMFlow.M2.Proofs.Localisation
