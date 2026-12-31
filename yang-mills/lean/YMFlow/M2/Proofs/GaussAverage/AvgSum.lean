module

public import YMFlow.M2.Proofs.GaussAverage.AvgJ
import YMFlow.Lib.Series.Series01

/-!
# l.gaussaverage, helper: the coarse row sums through `J` (09:34)

`Σ_{es} w(e₁, es) Σ_{e'} Π_r |J(e'_r, e_r)| X(e') ≤ M_J^{j+1} S` when every fine row sum
`Σ_{rest} w(f₀, rest) X(f₀, rest)` is at most `S`: the weight is transferred to the fine links
(`weight_coarse_le`), the coarse links `e_2, …` are summed by the rows of `J` and the first fine link by the
column of `J` at `e₁`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {b : ℕ} {cJ CJ D : ℝ} {J : Link ℤ → Link ℤ → ℝ}

/-- The weighted entry `|J(x,y)| (1 + |x - by|)^D`. -/
@[expose] def aJ (b : ℕ) (D : ℝ) (J : Link ℤ → Link ℤ → ℝ) (x y : Link ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal |J x y| * ENNReal.ofReal ((1 + (pdist x.1 (coarseZ b y.1) : ℝ)) ^ D)

theorem wt_prod_le (hb : 1 ≤ b) (hD : 0 ≤ D) (e₁ : Link ℤ) {j : ℕ} (es : Fin j → Link ℤ)
    (e' : Fin (j + 1) → Link ℤ) :
    wt D e₁ es * ∏ r, ENNReal.ofReal |J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r)| ≤
      ENNReal.ofReal ((1 + (tupleDiam e' : ℝ)) ^ D) *
        ∏ r, aJ b D J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r) := by
  set E : Fin (j + 1) → Link ℤ := Fin.cons e₁ es
  have hw : wt D e₁ es ≤ ENNReal.ofReal ((1 + (tupleDiam e' : ℝ)) ^ D) *
      ∏ r, ENNReal.ofReal ((1 + (pdist (e' r).1 (coarseZ b (E r).1) : ℝ)) ^ D) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun r _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (weight_coarse_le hb hD E e')
  calc wt D e₁ es * ∏ r, ENNReal.ofReal |J (e' r) (E r)| ≤
      (ENNReal.ofReal ((1 + (tupleDiam e' : ℝ)) ^ D) *
        ∏ r, ENNReal.ofReal ((1 + (pdist (e' r).1 (coarseZ b (E r).1) : ℝ)) ^ D)) *
          ∏ r, ENNReal.ofReal |J (e' r) (E r)| := mul_le_mul_left hw _
    _ = _ := by
        simp only [aJ]
        rw [Finset.prod_mul_distrib, mul_assoc, mul_comm (∏ r, ENNReal.ofReal _)]

theorem sum_es_prod_le (hb : 1 ≤ b) (hc : 0 < cJ) (hC : 0 ≤ CJ) (hD : 0 ≤ D)
    (hJ : ∀ e f, |J e f| ≤ CJ * Real.exp (-(cJ * pdist e.1 (coarseZ b f.1)))) (e₁ : Link ℤ) {j : ℕ}
    (e' : Fin (j + 1) → Link ℤ) :
    ∑' es : Fin j → Link ℤ, ∏ r, aJ b D J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r) ≤
      aJ b D J (e' 0) e₁ * ENNReal.ofReal (MJ cJ CJ D) ^ j := by
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [ENNReal.tsum_mul_left, Lib.Series.tsum_pi_prod j (fun r f => aJ b D J (e' r.succ) f)]
  refine mul_le_mul_right ?_ _
  calc ∏ r : Fin j, ∑' f, aJ b D J (e' r.succ) f ≤ ∏ _r : Fin j, ENNReal.ofReal (MJ cJ CJ D) :=
        Finset.prod_le_prod' fun r _ => J_row_le hb hc hC hD hJ _
    _ = _ := by simp

/-- **The coarse row sums through `J`.** -/
theorem J_tuple_sum (hb : 1 ≤ b) (hc : 0 < cJ) (hC : 0 ≤ CJ) (hD : 0 ≤ D)
    (hJ : ∀ e f, |J e f| ≤ CJ * Real.exp (-(cJ * pdist e.1 (coarseZ b f.1)))) (e₁ : Link ℤ) {j : ℕ}
    (X : (Fin (j + 1) → Link ℤ) → ℝ≥0∞) {S : ℝ≥0∞}
    (hS : ∀ f₀, ∑' rest : Fin j → Link ℤ, wt D f₀ rest * X (Fin.cons f₀ rest) ≤ S) :
    ∑' es : Fin j → Link ℤ, wt D e₁ es * ∑' e' : Fin (j + 1) → Link ℤ,
        (∏ r, ENNReal.ofReal |J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r)|) * X e' ≤
      ENNReal.ofReal (MJ cJ CJ D) ^ (j + 1) * S := by
  set M := ENNReal.ofReal (MJ cJ CJ D)
  set W' : (Fin (j + 1) → Link ℤ) → ℝ≥0∞ := fun e' => ENNReal.ofReal ((1 + (tupleDiam e' : ℝ)) ^ D)
  calc ∑' es : Fin j → Link ℤ, wt D e₁ es * ∑' e' : Fin (j + 1) → Link ℤ,
        (∏ r, ENNReal.ofReal |J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r)|) * X e'
      ≤ ∑' es : Fin j → Link ℤ, ∑' e' : Fin (j + 1) → Link ℤ,
          W' e' * X e' * ∏ r, aJ b D J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r) := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun e' => ?_
        calc wt D e₁ es * ((∏ r, ENNReal.ofReal |J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r)|) *
              X e') = (wt D e₁ es *
                ∏ r, ENNReal.ofReal |J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r)|) * X e' := by
              ring
          _ ≤ (W' e' * ∏ r, aJ b D J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r)) * X e' :=
              mul_le_mul_left (wt_prod_le hb hD e₁ es e') _
          _ = _ := by ring
    _ = ∑' e' : Fin (j + 1) → Link ℤ, W' e' * X e' *
          ∑' es : Fin j → Link ℤ, ∏ r, aJ b D J (e' r) ((Fin.cons e₁ es : Fin (j + 1) → Link ℤ) r) := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun e' => ENNReal.tsum_mul_left
    _ ≤ ∑' e' : Fin (j + 1) → Link ℤ, W' e' * X e' * (aJ b D J (e' 0) e₁ * M ^ j) :=
        ENNReal.tsum_le_tsum fun e' => mul_le_mul_right (sum_es_prod_le hb hc hC hD hJ e₁ e') _
    _ = M ^ j * ∑' f₀ : Link ℤ, aJ b D J f₀ e₁ *
          ∑' rest : Fin j → Link ℤ, wt D f₀ rest * X (Fin.cons f₀ rest) := by
        have h := (Fin.consEquiv fun _ : Fin (j + 1) => Link ℤ).tsum_eq
          (fun e' => W' e' * X e' * (aJ b D J (e' 0) e₁ * M ^ j))
        rw [← h, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
        refine tsum_congr fun f₀ => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun rest => ?_
        rw [show (Fin.consEquiv fun _ : Fin (j + 1) => Link ℤ) (f₀, rest) = Fin.cons f₀ rest from rfl]
        simp only [Fin.cons_zero, W', wt]
        ring
    _ ≤ M ^ j * ∑' f₀ : Link ℤ, aJ b D J f₀ e₁ * S :=
        mul_le_mul_right (ENNReal.tsum_le_tsum fun f₀ => mul_le_mul_right (hS f₀) _) _
    _ ≤ M ^ j * (M * S) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_right (mul_le_mul_left (J_col_le hc hC hD hJ e₁) _) _
    _ = M ^ (j + 1) * S := by ring

end YMFlow.M2.Proofs.GaussAverage
