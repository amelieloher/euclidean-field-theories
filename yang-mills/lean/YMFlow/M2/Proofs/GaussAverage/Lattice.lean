module

public import YMFlow.M2.Proofs.GaussAverage.Tail
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Series.Series05

/-!
# l.gaussaverage, helper: the sums over the other links (09:38)

The tuples within distance `R` of `e₁` are at most `(4(2R+1)⁴)^j`, with weights at most `(1+2R)^D`; the far
tuples contribute `Σ (1+diam)^D C β^C e^{-aρ} ≤ C β^C e^{-aR/2} K S^j`. The sum `Σ_f e^{-ρ|e-f|}` and the
elementary inequalities are copied from M2 `Proofs/Localisation/{Gauss,Sums}.lean`, `tsum_pi_prod` from M2
`Proofs/Pullback/Sums.lean`, `pdist_triangle`, `pdist_comm` from M1 `Proofs/Scaling`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Distances -/

/-- The diameter of `(e₁, es)` is at most `2ρ(es)`. -/
theorem tupleDiam_cons_le (e₁ : Link ℤ) {j : ℕ} (es : Fin j → Link ℤ) :
    tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) ≤ 2 * rho e₁ es := by
  have hle : ∀ s : Fin (j + 1), ldist e₁ ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) s) ≤ rho e₁ es := by
    intro s
    refine Fin.cases ?_ (fun k => ?_) s
    · simp [ldist, Lib.LatticeSym.pdist_self']
    · simpa using ldist_le_rho e₁ es k
  unfold tupleDiam
  refine Finset.sup_le fun st _ => ?_
  have h1 := hle st.1
  have h2 := hle st.2
  have h3 := Lib.LatticeSym.pdist_triangle ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) st.1).1 e₁.1
    ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) st.2).1
  have h4 := Lib.LatticeSym.pdist_comm' ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) st.1).1 e₁.1
  simp only [ldist] at h1 h2 ⊢
  omega

/-! ## Elementary inequalities (copied from M2 Localisation/Sums) -/

/-- The constant of `one_add_rpow_le_exp`. -/
@[expose] def Kp (a D : ℝ) : ℝ := (⌈D⌉₊.factorial : ℝ) * (4 / a) ^ ⌈D⌉₊ * Real.exp (a / 4)

theorem Kp_nonneg {a : ℝ} (ha : 0 < a) (D : ℝ) : 0 ≤ Kp a D := by unfold Kp; positivity

/-! ## `Σ_f e^{-ρ|e - f|}` (copied from M2 Localisation/Gauss) -/

/-! ## The near tuples -/

/-- The weight `(1 + diam(e₁, es))^D`. -/
@[expose] def wt (D : ℝ) (e₁ : Link ℤ) {j : ℕ} (es : Fin j → Link ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D)

theorem wt_le {D : ℝ} (hD : 0 ≤ D) (e₁ : Link ℤ) {j : ℕ} (es : Fin j → Link ℤ) :
    wt D e₁ es ≤ ENNReal.ofReal ((1 + 2 * (rho e₁ es : ℝ)) ^ D) := by
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hD)
  have := tupleDiam_cons_le e₁ es
  have : (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ) ≤ 2 * (rho e₁ es : ℝ) := by
    exact_mod_cast this
  linarith

/-- **The near tuples**: `Σ_{ρ(es) < R} (1+diam)^D X ≤ (4(2R+1)^4)^j (1+2R)^D X`. -/
theorem near_sum_le {D : ℝ} (hD : 0 ≤ D) (e₁ : Link ℤ) {j : ℕ} (R : ℕ) (X : ℝ≥0∞) :
    ∑' es : Fin j → Link ℤ, (if rho e₁ es < R then wt D e₁ es * X else 0) ≤
      ENNReal.ofReal (((4 * (2 * R + 1) ^ 4 : ℕ) : ℝ) ^ j * (1 + 2 * (R : ℝ)) ^ D) * X := by
  classical
  set S : Finset (Fin j → Link ℤ) := Fintype.piFinset fun _ => Lib.Gaussian.box e₁ R
  have hpt : ∀ es : Fin j → Link ℤ, (if rho e₁ es < R then wt D e₁ es * X else 0) ≤
      (S : Set (Fin j → Link ℤ)).indicator (fun _ => ENNReal.ofReal ((1 + 2 * (R : ℝ)) ^ D) * X) es := by
    intro es
    split_ifs with h
    · have hmem : es ∈ S := Fintype.mem_piFinset.2 fun k =>
        Lib.Gaussian.mem_box ((ldist_le_rho e₁ es k).trans h.le)
      rw [Set.indicator_of_mem (by exact hmem)]
      refine mul_le_mul_left ((wt_le hD e₁ es).trans (ENNReal.ofReal_le_ofReal ?_)) X
      refine Real.rpow_le_rpow (by positivity) ?_ hD
      have : (rho e₁ es : ℝ) ≤ R := by exact_mod_cast h.le
      linarith
    · exact zero_le
  refine (ENNReal.tsum_le_tsum hpt).trans (le_of_eq ?_)
  rw [← tsum_subtype, Finset.tsum_subtype' S (fun _ => ENNReal.ofReal ((1 + 2 * (R : ℝ)) ^ D) * X),
    Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
  simp only [card_box, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  push_cast
  rfl

/-! ## The far tuples -/

/-- `e^{-aρ/4} ≤ Π_k e^{-(a/8)|e₁-e_k|}` for `j ≤ 2`. -/
private theorem exp_rho_le {a : ℝ} (ha : 0 ≤ a) (e₁ : Link ℤ) {j : ℕ} (hj : j ≤ 2) (es : Fin j → Link ℤ) :
    ENNReal.ofReal (Real.exp (-(a * rho e₁ es / 4))) ≤
      ∏ k, ENNReal.ofReal (Real.exp (-(a / 8 * ldist e₁ (es k)))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le), ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : ∑ k, (ldist e₁ (es k) : ℝ) ≤ j * (rho e₁ es : ℝ) := by
    calc ∑ k, (ldist e₁ (es k) : ℝ) ≤ ∑ _k : Fin j, (rho e₁ es : ℝ) :=
          Finset.sum_le_sum fun k _ => by exact_mod_cast ldist_le_rho e₁ es k
      _ = j * (rho e₁ es : ℝ) := by simp
  have h2 : (j : ℝ) * (rho e₁ es : ℝ) ≤ 2 * rho e₁ es := by
    have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have := Nat.cast_nonneg (α := ℝ) (rho e₁ es)
    nlinarith
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  nlinarith

/-- **The far tuples**: `Σ_{ρ ≥ R} (1+diam)^D C β^C e^{-aρ} ≤ C β^C e^{-aR/2} K(a/2, D) S(a/8)^j`. -/
theorem far_sum_le {D : ℝ} (hD : 0 ≤ D) (e₁ : Link ℤ) {j : ℕ} (hj : j ≤ 2) (R : ℕ) {c C β : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hβ : 0 ≤ β) :
    ∑' es : Fin j → Link ℤ,
        (if rho e₁ es < R then 0 else wt D e₁ es * ENNReal.ofReal (Eb c C β (rho e₁ es))) ≤
      ENNReal.ofReal (C * β ^ C * Real.exp (-(c / (1 + Real.log β ^ 2) * R / 2)) *
        Kp (c / (1 + Real.log β ^ 2) / 2) D) *
        ENNReal.ofReal (Lib.Series.Sρ (c / (1 + Real.log β ^ 2) / 8)) ^ j := by
  set a := c / (1 + Real.log β ^ 2)
  have ha : 0 < a := by positivity
  have hCb : 0 ≤ C * β ^ C := mul_nonneg hC (Real.rpow_nonneg hβ C)
  have hpt : ∀ es : Fin j → Link ℤ,
      (if rho e₁ es < R then 0 else wt D e₁ es * ENNReal.ofReal (Eb c C β (rho e₁ es))) ≤
        ENNReal.ofReal (C * β ^ C * Real.exp (-(a * R / 2)) * Kp (a / 2) D) *
          ∏ k, ENNReal.ofReal (Real.exp (-(a / 8 * ldist e₁ (es k)))) := by
    intro es
    split_ifs with h
    · exact zero_le
    push Not at h
    set ρ := (rho e₁ es : ℝ)
    have hρR : (R : ℝ) ≤ ρ := by simp only [ρ]; exact_mod_cast h
    have hρ0 : 0 ≤ ρ := Nat.cast_nonneg _
    refine le_trans ?_ (mul_le_mul_right (exp_rho_le ha.le e₁ hj es) _)
    refine (mul_le_mul_left (wt_le hD e₁ es) _).trans ?_
    have hEb : Eb c C β ρ = C * β ^ C * Real.exp (-(a * ρ)) := by
      unfold Eb; congr 2; simp only [a]; ring
    rw [hEb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      have := Kp_nonneg (half_pos ha) D; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Lib.Series.one_add_rpow_le_exp (half_pos ha) D hρ0
    have h2 : Real.exp (a / 2 * ρ / 2) * Real.exp (-(a * ρ)) ≤
        Real.exp (-(a * R / 2)) * Real.exp (-(a * ρ / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc (1 + 2 * ρ) ^ D * (C * β ^ C * Real.exp (-(a * ρ))) ≤
        (Kp (a / 2) D * Real.exp (a / 2 * ρ / 2)) * (C * β ^ C * Real.exp (-(a * ρ))) := by
          gcongr; exact h1
      _ = C * β ^ C * Kp (a / 2) D * (Real.exp (a / 2 * ρ / 2) * Real.exp (-(a * ρ))) := by ring
      _ ≤ C * β ^ C * Kp (a / 2) D * (Real.exp (-(a * R / 2)) * Real.exp (-(a * ρ / 4))) := by
          gcongr
          have := Kp_nonneg (half_pos ha) D
          positivity
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left, Lib.Series.tsum_pi_prod j (fun _ f => ENNReal.ofReal (Real.exp (-(a / 8 * ldist e₁ f))))]
  gcongr
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ zero_le (Lib.Series.tsum_exp_ldist_le (by positivity) e₁) j

end YMFlow.M2.Proofs.GaussAverage
