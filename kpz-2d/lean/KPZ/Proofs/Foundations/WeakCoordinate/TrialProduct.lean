module

public import KPZ.Statements.Foundations.WeakCoordinate
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Foundations.WeakCoordinate.ChangeUnits
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Algebra.Ring.GeomSum

/-!
Uniform polynomial approximations to the trial strengths in Step 3 of the proof of Lemma 6.6
and in the proof of Lemma 6.7.

In the variable `x = (1 + B) * u`, the annular strength is a geometric series.
For the bare strength, compose its geometric input polynomial with the analytic inverse's
Taylor polynomial. Multiplication and truncation then give the bounds for every order.
-/

open Finset Filter
open scoped Topology Polynomial

namespace KPZ.Foundations
noncomputable section

private def truncation (K : ℕ) (A : ℕ → ℝ) : ℝ[X] :=
  ∑ n ∈ range (K + 1), Polynomial.monomial n (A n)

private def geometricPolynomial (K : ℕ) (a b : ℝ) : ℝ[X] :=
  truncation K fun n => if n = 0 then 0 else a * b ^ (n - 1)

private theorem truncation_eval (K : ℕ) (A : ℕ → ℝ) (x : ℝ) :
    (truncation K A).eval x = ∑ n ∈ range (K + 1), A n * x ^ n := by
  simp only [truncation, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

private theorem truncation_coeff (K : ℕ) (A : ℕ → ℝ) (n : ℕ) :
    (truncation K A).coeff n = if n ≤ K then A n else 0 := by
  classical
  simp only [truncation, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', mem_range, Nat.lt_succ_iff]

private theorem truncation_degree (K : ℕ) (A : ℕ → ℝ) :
    (truncation K A).natDegree ≤ K := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [truncation_coeff, ite_eq_right (not_le.mpr hn)]

private theorem analytic_polynomial {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hz : g 0 = 0)
    (K : ℕ) :
    ∃ G : ℝ[X], G.natDegree ≤ K ∧ G.eval 0 = 0 ∧
      ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ x : ℝ, |x| < r →
        |g x - G.eval x| ≤ M * |x| ^ (K + 1) := by
  obtain ⟨p, hp⟩ := hg
  have hc : p.coeff 0 = 0 := (hp.coeff_zero (fun _ => 1)).trans hz
  obtain ⟨M, hM, hbound⟩ := (hp.isBigO_sub_partialSum_pow (K + 1)).exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hbound.bound
  refine ⟨truncation K p.coeff, truncation_degree _ _, ?_, r, M, hr, hM, ?_⟩
  · rw [← Polynomial.coeff_zero_eq_eval_zero, truncation_coeff, ite_eq_left (Nat.zero_le _), hc]
  · intro x hx
    simpa only [zero_add, FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_prod_smul_coeff, prod_const, card_univ, Fintype.card_fin,
      smul_eq_mul, truncation_eval, mul_comm, Real.norm_eq_abs, abs_pow, abs_abs] using
      hball x (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx)

private theorem geometric_eval (K : ℕ) (a b x : ℝ) :
    (geometricPolynomial K a b).eval x = a * x * ∑ n ∈ range K, (b * x) ^ n := by
  rw [geometricPolynomial, truncation_eval, sum_range_succ', mul_sum, ite_eq_left rfl, zero_mul,
    add_zero]
  apply sum_congr rfl
  intro n _
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, mul_pow, pow_succ]
  ring

private theorem geometric_estimate (K : ℕ) {a b x : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    let t := a * x / (1 - b * x)
    |t| ≤ 2 * x ∧ |t - (geometricPolynomial K a b).eval x| ≤ 2 * x ^ (K + 1) := by
  intro t
  have hbx : |b * x| ≤ x := by rw [abs_mul, abs_of_nonneg hx]; nlinarith only [mul_le_mul_of_nonneg_right hb hx]
  have hden : 1 / 2 ≤ 1 - b * x := by linarith only [le_abs_self (b * x), hbx, hx']
  have hdp : 0 < 1 - b * x := by linarith only [hden]
  have ht : |t| ≤ 2 * x := by
    dsimp [t]
    rw [abs_div, abs_of_pos hdp, abs_mul, abs_of_nonneg hx, div_le_iff₀ hdp]
    nlinarith only [mul_le_mul_of_nonneg_right ha hx, mul_le_mul_of_nonneg_right hden hx]
  refine ⟨ht, ?_⟩
  rw [geometric_eval]
  have he := geom_sum_mul_neg (b * x) K
  have hdiff : t - a * x * ∑ n ∈ range K, (b * x) ^ n = t * (b * x) ^ K := by
    dsimp [t]
    have hh : (a * x / (1 - b * x) - a * x * ∑ n ∈ range K, (b * x) ^ n) *
        (1 - b * x) = a * x * (b * x) ^ K := by
      rw [sub_mul, div_mul_cancel₀ _ hdp.ne', mul_assoc, he]
      ring
    calc
      _ = (a * x * (b * x) ^ K) / (1 - b * x) := (eq_div_iff hdp.ne').2 hh
      _ = _ := by ring
  rw [hdiff, abs_mul, abs_pow, pow_succ]
  exact (mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hbx _) (by positivity)
    (mul_nonneg (by norm_num) hx)).trans_eq (by ring)

private theorem polynomial_lipschitz_on_unit (G : ℝ[X]) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      |G.eval x - G.eval y| ≤ L * |x - y| := by
  refine ⟨∑ n ∈ range (G.natDegree + 1), |G.coeff n| * (n : ℝ),
    sum_nonneg (fun _ _ => by positivity), ?_⟩
  intro x y hx hy
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc, mul_comm (n : ℝ)]
  refine mul_le_mul_of_nonneg_left ((abs_pow_sub_pow_le (a := x) (b := y) (n := n)).trans ?_)
    (abs_nonneg _)
  have := pow_le_one₀ (le_max_of_le_left (abs_nonneg x)) (max_le hx hy) (n := n - 1)
  nlinarith only [mul_le_mul_of_nonneg_left this (show 0 ≤ |x - y| * (n : ℝ) by positivity)]

private theorem geometric_coeff_bound (K n : ℕ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(geometricPolynomial K a b).coeff n| ≤ 1 := by
  rw [geometricPolynomial, truncation_coeff]
  split_ifs with _ hn
  · norm_num
  · rw [abs_mul, abs_pow]
    simpa only [one_mul] using mul_le_mul ha (pow_le_one₀ (abs_nonneg _) hb)
      (pow_nonneg (abs_nonneg _) _) zero_le_one
  · norm_num

private theorem coeff_mul_bound {P Q : ℝ[X]} {A B : ℝ} (hB : 0 ≤ B) (N : ℕ)
    (hP : ∀ n ≤ N, |P.coeff n| ≤ A) (hQ : ∀ n ≤ N, |Q.coeff n| ≤ B)
    {n : ℕ} (hn : n ≤ N) : |(P * Q).coeff n| ≤ (N + 1 : ℝ) * A * B := by
  have hA := (abs_nonneg _).trans (hP 0 (Nat.zero_le _))
  rw [Polynomial.coeff_mul]
  calc
    _ ≤ ∑ ij ∈ antidiagonal n, |P.coeff ij.1 * Q.coeff ij.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ij ∈ antidiagonal n, A * B := by
      apply sum_le_sum
      intro ij hij
      have hh := mem_antidiagonal.mp hij
      rw [abs_mul]
      exact mul_le_mul (hP _ (by omega)) (hQ _ (by omega)) (abs_nonneg _) hA
    _ ≤ (N + 1 : ℝ) * A * B := by
      rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hn) (mul_nonneg hA hB)

private theorem geometric_pow_coeff_bound (K N : ℕ) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (j n : ℕ) (hn : n ≤ N) :
    |((geometricPolynomial K a b) ^ j).coeff n| ≤ (N + 1 : ℝ) ^ j := by
  induction j generalizing n with
  | zero => simp only [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, pow_succ' (N + 1 : ℝ)]
    simpa only [mul_one] using coeff_mul_bound zero_le_one N ih
      (fun i _ => geometric_coeff_bound K i ha hb) hn

private theorem composition_coeff_bound (K N : ℕ) (G : ℝ[X]) (hG : G.natDegree ≤ K)
    {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) (hn : n ≤ N) :
    |(G.comp (geometricPolynomial K a b)).coeff n| ≤
      ∑ j ∈ range (K + 1), |G.coeff j| * (N + 1 : ℝ) ^ j := by
  have he : G = truncation K G.coeff := by
    ext i
    rw [truncation_coeff]
    split_ifs with hi
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  conv_lhs => rw [he]
  simp only [truncation, Polynomial.sum_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (geometric_pow_coeff_bound K N ha hb j n hn) (abs_nonneg _))

private theorem product_coeff_bound (P : ℕ → ℝ[X]) {A : ℝ} (hA : 1 ≤ A) (N q : ℕ)
    (hP : ∀ i < q, ∀ n ≤ N, |(P i).coeff n| ≤ A) (n : ℕ) (hn : n ≤ N) :
    |(∏ i ∈ range q, P i).coeff n| ≤ ((N + 1 : ℝ) * A) ^ q := by
  induction q generalizing n with
  | zero =>
    simp only [range_zero, prod_empty, Polynomial.coeff_one, pow_zero]
    split_ifs <;> norm_num
  | succ q ih =>
    rw [prod_range_succ, pow_succ]
    refine (coeff_mul_bound (zero_le_one.trans hA) N
      (ih fun i hi => hP i (Nat.lt_succ_of_lt hi)) (hP q (Nat.lt_succ_self _)) hn).trans_eq ?_
    ring

private theorem product_error (f p : ℕ → ℝ) {Z e : ℝ} (hZ : 1 ≤ Z) (he : 0 ≤ e)
    (q : ℕ) (hf : ∀ i < q, |f i| ≤ Z) (hp : ∀ i < q, |p i| ≤ Z)
    (herr : ∀ i < q, |f i - p i| ≤ e) :
    |(∏ i ∈ range q, f i) - ∏ i ∈ range q, p i| ≤ (q : ℝ) * Z ^ q * e := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hZ₀ := zero_le_one.trans hZ
    have H₁ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      (fun i hi => hp i (Nat.lt_succ_of_lt hi)) (fun i hi => herr i (Nat.lt_succ_of_lt hi))
    have H₂ : |∏ i ∈ range q, p i| ≤ Z ^ q := by
      rw [abs_prod, ← show (∏ _i ∈ range q, Z) = Z ^ q by rw [prod_const, card_range]]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi =>
        hp i (Nat.lt_succ_of_lt (mem_range.mp hi)))
    rw [prod_range_succ, prod_range_succ]
    set F := ∏ i ∈ range q, f i
    set P := ∏ i ∈ range q, p i
    rw [show F * f q - P * p q = (F - P) * f q + P * (f q - p q) by ring]
    calc
      _ ≤ |F - P| * |f q| + |P| * |f q - p q| := by
        simpa only [abs_mul] using abs_add_le ((F - P) * f q) (P * (f q - p q))
      _ ≤ ((q : ℝ) * Z ^ q * e) * Z + Z ^ q * e :=
        add_le_add (mul_le_mul H₁ (hf q (Nat.lt_succ_self _)) (abs_nonneg _) (by positivity))
          (mul_le_mul H₂ (herr q (Nat.lt_succ_self _)) (abs_nonneg _) (by positivity))
      _ ≤ _ := by
        rw [Nat.cast_succ, pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_left hZ (mul_nonneg (pow_nonneg hZ₀ q) he)]

private theorem polynomial_tail (P : ℝ[X]) {A : ℝ} (hA : 0 ≤ A) (N J : ℕ)
    (hdeg : P.natDegree ≤ N) (hJ : J ≤ N) (hP : ∀ n ≤ N, |P.coeff n| ≤ A)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |P.eval x - ∑ n ∈ range (J + 1), P.coeff n * x ^ n| ≤
      (N + 1 : ℝ) * A * x ^ (J + 1) := by
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), sum_range_sub_sum_range (Nat.succ_le_succ hJ)]
  rw [show (range (N + 1)).filter (fun n => J + 1 ≤ n) = Ico (J + 1) (N + 1) by
    ext n; simp only [mem_filter, mem_range, mem_Ico, and_comm]]
  calc
    _ ≤ ∑ n ∈ Ico (J + 1) (N + 1), |P.coeff n * x ^ n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ico (J + 1) (N + 1), A * x ^ (J + 1) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl, hh⟩ := mem_Ico.mp hn
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
      exact mul_le_mul (hP n (Nat.le_of_lt_succ hh)) (pow_le_pow_of_le_one hx hx' hl)
        (pow_nonneg hx _) hA
    _ ≤ ∑ _n ∈ range (N + 1), A * x ^ (J + 1) :=
      sum_le_sum_of_subset_of_nonneg (fun _ hn => mem_range.mpr (mem_Ico.mp hn).2)
        (fun _ _ _ => mul_nonneg hA (pow_nonneg hx _))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]

private theorem product_coeff_congr (P Q : ℕ → ℝ[X]) (q a : ℕ)
    (h : ∀ i < q, ∀ n ≤ a, (P i).coeff n = (Q i).coeff n) :
    ∀ n ≤ a, (∏ i ∈ range q, P i).coeff n = (∏ i ∈ range q, Q i).coeff n := by
  induction q with
  | zero => simp
  | succ q ih =>
    intro n hn
    rw [prod_range_succ, prod_range_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply sum_congr rfl
    intro ij hij
    have hh := mem_antidiagonal.mp hij
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) _ (by omega),
      h q (Nat.lt_succ_self _) _ (by omega)]

private theorem scaled_geometric_coeff {H : ℝ} (hH : H ≠ 0) (s : ℝ)
    (K a n : ℕ) (ha : a ≤ K) (hn : n ≤ a) :
    ((geometricPolynomial K H⁻¹ (s / H)).comp (Polynomial.C H * Polynomial.X)).coeff n =
      (∑ j ∈ Icc 1 a, Polynomial.monomial j (s ^ (j - 1))).coeff n := by
  classical
  rw [Polynomial.comp_C_mul_X_coeff, geometricPolynomial, truncation_coeff,
    ite_eq_left (hn.trans ha)]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_ite_eq', mem_Icc]
  by_cases hn₀ : n = 0
  · subst n
    simp
  · have hn₁ : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn₀
    rw [ite_eq_right hn₀, ite_eq_left ⟨hn₁, hn⟩, div_pow]
    rw [show H ^ n = H ^ (n - 1) * H by rw [← pow_succ, Nat.sub_add_cancel hn₁]]
    field_simp [hH]

private theorem product_vanishing (P : ℕ → ℝ[X]) (q n : ℕ) (hn : n < q)
    (h : ∀ i < q, (P i).eval 0 = 0) : (∏ i ∈ range q, P i).coeff n = 0 := by
  apply Polynomial.X_pow_dvd_iff.mp _ n hn
  rw [← show (∏ _i ∈ range q, (Polynomial.X : ℝ[X])) = Polynomial.X ^ q by
    rw [prod_const, card_range]]
  apply prod_dvd_prod_of_dvd
  intro i hi
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  exact h i (mem_range.mp hi)

public theorem trialStrengthProductTaylor : TrialStrengthProductTaylor.Stmt := by
  classical
  intro η K
  obtain ⟨u₁, hu₁, _, g, hg, hg₀, _, hinv, _⟩ := weakCouplingCoordinate η
  obtain ⟨u₂, hu₂, hunit⟩ := referenceCouplingChangeUnits η
  obtain ⟨G, hG, hG₀, r, M, hr, hM, happrox⟩ := analytic_polynomial hg hg₀ K
  obtain ⟨L, hL, hlip⟩ := polynomial_lipschitz_on_unit G
  let c := min (1 / 4) (r / 4)
  have hc : 0 < c := by dsimp [c]; positivity
  let T := K * K + K
  let N := K * T + K
  have hKN : K ≤ N := Nat.le_add_left _ _
  let A := 1 + ∑ j ∈ range (K + 1), |G.coeff j| * (N + 1 : ℝ) ^ j
  have hA : 1 ≤ A := le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  let Q := ((N + 1 : ℝ) * A) ^ K
  have hQ : 0 ≤ Q := by positivity
  let E := 2 + M * 2 ^ (K + 1) + 2 * L
  have hE : 0 ≤ E := by positivity
  let Z := 1 + (N + 1 : ℝ) * A + E
  have hZ : 1 ≤ Z := by
    have hh : 0 ≤ (N + 1 : ℝ) * A := by positivity
    dsimp [Z]
    linarith
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
  let C := 1 + Q + (K : ℝ) * Z ^ K * E + (N + 1 : ℝ) * Q
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c, min u₁ u₂, C, hc, lt_min hu₁ hu₂, hC, ?_⟩
  intro d scale B D hd hd₁ hs hB hD hann hbare
  let H := 1 + B
  have hH₁ : 1 ≤ H := le_add_of_nonneg_right hB
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hHinv : |H⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hH)]; exact inv_le_one_of_one_le₀ hH₁
  let S := fun i => Real.log (D i * scale) / (2 * Real.pi)
  let ell := Real.log (1 / d) / (2 * Real.pi)
  have hell : 0 ≤ ell := div_nonneg
    (Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa using hd₁))) (by positivity)
  let geom := fun b => geometricPolynomial K H⁻¹ (b / H)
  let P := fun i => if 2 * (d / scale) ≤ D i then geom (S i) else G.comp (geom (-ell))
  let p := fun q => ∏ i ∈ range q, P i
  have hnorm {b : ℝ} (hb : |b| ≤ B) : |b / H| ≤ 1 := by
    rw [abs_div, abs_of_pos hH, div_le_one₀ hH]
    exact hb.trans (by dsimp [H]; linarith)
  have hgeomdeg (b : ℝ) : (geom b).natDegree ≤ K := truncation_degree _ _
  have hdeg (i : ℕ) : (P i).natDegree ≤ T := by
    dsimp [P]
    split_ifs
    · exact (hgeomdeg _).trans (Nat.le_add_left _ _)
    · exact Polynomial.natDegree_comp_le.trans
        ((Nat.mul_le_mul hG (hgeomdeg _)).trans (Nat.le_add_right _ _))
  have hpdeg (q : ℕ) (hq : q ≤ K) : (p q).natDegree ≤ N := by
    calc
      _ ≤ ∑ i ∈ range q, (P i).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i ∈ range q, T := sum_le_sum fun i _ => hdeg i
      _ = q * T := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      _ ≤ N := (Nat.mul_le_mul_right T hq).trans (Nat.le_add_right _ _)
  have hgeom₀ (b : ℝ) : (geom b).eval 0 = 0 := by rw [geometric_eval, mul_zero, zero_mul]
  have hP₀ (i : ℕ) : (P i).eval 0 = 0 := by
    dsimp [P]
    split_ifs
    · exact hgeom₀ _
    · rw [Polynomial.eval_comp, hgeom₀, hG₀]
  have hPcoeff (i : ℕ) (hi : i < K) (n : ℕ) (hn : n ≤ N) : |(P i).coeff n| ≤ A := by
    dsimp [P]
    split_ifs with h
    · exact (geometric_coeff_bound K n hHinv (hnorm (hann i hi h))).trans hA
    · have hbn : |(-ell) / H| ≤ 1 := hnorm (by
        rw [abs_neg, abs_of_nonneg hell]
        exact hbare i hi (lt_of_not_ge h))
      exact (composition_coeff_bound K N G hG hHinv hbn n hn).trans (by dsimp [A]; linarith)
  have hpcoeff (q : ℕ) (hq : q ≤ K) (n : ℕ) (hn : n ≤ N) : |(p q).coeff n| ≤ Q := by
    refine (product_coeff_bound P hA N q (fun i hi => hPcoeff i (hi.trans_le hq)) n hn).trans ?_
    apply pow_le_pow_right₀ _ hq
    have hN : (1 : ℝ) ≤ N + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
    simpa only [one_mul] using mul_le_mul hN hA zero_le_one (by positivity)
  let b := fun q n => (p q).coeff n * H ^ n
  refine ⟨b, ?_, ?_⟩
  · intro q n hq hn
    refine ⟨?_, ?_, ?_⟩
    · rw [show b q n = (p q).coeff n * H ^ n from rfl, abs_mul,
        abs_of_nonneg (pow_nonneg hH.le _)]
      refine mul_le_mul_of_nonneg_right ((hpcoeff q hq n (hn.trans hKN)).trans ?_) (by positivity)
      dsimp [C]
      linarith only [show 0 ≤ (K : ℝ) * Z ^ K * E by positivity,
        show 0 ≤ (N + 1 : ℝ) * Q by positivity]
    · intro h
      dsimp [b]
      rw [product_vanishing P q n h (fun i _ => hP₀ i), zero_mul]
    · intro hall
      rw [show b q n = (p q).coeff n * H ^ n from rfl, ← Polynomial.comp_C_mul_X_coeff,
        show (p q).comp (Polynomial.C H * Polynomial.X) =
          ∏ i ∈ range q, (P i).comp (Polynomial.C H * Polynomial.X) from Polynomial.prod_comp _ _ _,
        annularTrialCoefficient]
      apply product_coeff_congr _ _ q n _ n le_rfl
      intro i hi j hj
      rw [show P i = geom (S i) from ite_eq_left (hall i hi)]
      exact scaled_geometric_coeff hH.ne' (S i) K n j hn hj
  · intro v hw u huc q J hqJ hJK
    have hu : 0 < u := hw.coupling_pos
    let x := H * u
    have hx : 0 ≤ x := mul_nonneg hH.le hu.le
    have hxc : x ≤ c := by simpa only [x, mul_comm H] using huc
    have hx₄ : x ≤ 1 / 4 := hxc.trans (min_le_left _ _)
    have hxr : x ≤ r / 4 := hxc.trans (min_le_right _ _)
    have hx₁ : x ≤ 1 := by linarith only [hx₄]
    have hx₂ : x ≤ 1 / 2 := by linarith only [hx₄]
    let f := fun i => trialStrength η (d / scale) v (D i)
    have hgeom_arg (s : ℝ) : H⁻¹ * x / (1 - s / H * x) = u / (1 - u * s) := by
      dsimp [x]
      rw [← mul_assoc, inv_mul_cancel₀ hH.ne', one_mul]
      have he : s / H * (H * u) = u * s := by field_simp [hH.ne']
      rw [he]
    have hfactor (i : ℕ) (hi : i < K) :
        |f i - (P i).eval x| ≤ E * x ^ (K + 1) := by
      by_cases h : 2 * (d / scale) ≤ D i
      · have hb := hnorm (hann i hi h)
        have hle : d ≤ D i * scale := by
          exact (div_le_iff₀ hs).mp (by linarith only [h, div_pos hd hs])
        have hup : u * S i < 1 := by
          have hB' : u * S i ≤ u * B :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hann i hi h)) hu.le
          dsimp [x, H] at hx₄
          linarith only [hB', hx₄, hu]
        have hw₂ : WeakCoupling η u₂ d v :=
          ⟨hw.d_pos, hw.d_le_one, hw.v_pos, hw.below_pole, hu,
            hw.coupling_le.trans (min_le_right _ _)⟩
        have hval := (hunit d v hw₂ (D i * scale) hle hup).2.2
        have hd' : d / scale / D i = d / (D i * scale) := by rw [div_div, mul_comm scale]
        have hf : f i = H⁻¹ * x / (1 - S i / H * x) := by
          rw [hgeom_arg, show f i = referenceCoupling η (d / scale / D i) v
            from ite_eq_left h, hd']
          exact hval
        rw [hf, show P i = geom (S i) from ite_eq_left h]
        refine (geometric_estimate K hHinv hb hx hx₂).2.trans
          (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _))
        dsimp [E]
        linarith only [show 0 ≤ M * 2 ^ (K + 1) by positivity, hL]
      · have hb : |(-ell) / H| ≤ 1 := hnorm (by
          rw [abs_neg, abs_of_nonneg hell]
          exact hbare i hi (lt_of_not_ge h))
        let t := H⁻¹ * x / (1 - (-ell) / H * x)
        obtain ⟨ht, hgeom⟩ := geometric_estimate K hHinv hb hx hx₂
        have ht' : |t| < r := by linarith only [ht, hxr, hr]
        have ht₁ : |t| ≤ 1 := by linarith only [ht, hx₄]
        have hp₁ : |(geom (-ell)).eval x| ≤ 1 := by
          have he : 2 * x ^ (K + 1) ≤ 2 * x := by
            exact mul_le_mul_of_nonneg_left
              (by simpa only [pow_one] using pow_le_pow_of_le_one hx hx₁ (show 1 ≤ K + 1 by omega))
              (by norm_num)
          have hh := abs_add_le ((geom (-ell)).eval x - t) t
          rw [sub_add_cancel, abs_sub_comm] at hh
          linarith only [hh, hgeom, he, ht, hx₄]
        have hw₁ : WeakCoupling η u₁ d v :=
          ⟨hw.d_pos, hw.d_le_one, hw.v_pos, hw.below_pole, hu,
            hw.coupling_le.trans (min_le_left _ _)⟩
        have hf : f i = g t := by
          rw [show f i = v from ite_eq_right h, show t = u / (1 + u * ell) by
            dsimp only [t]
            rw [hgeom_arg, mul_neg, sub_neg_eq_add]]
          exact (hinv d v hw₁).1
        rw [hf, show P i = G.comp (geom (-ell)) from ite_eq_right h, Polynomial.eval_comp]
        calc
          _ ≤ |g t - G.eval t| + |G.eval t - G.eval ((geom (-ell)).eval x)| :=
            abs_sub_le _ _ _
          _ ≤ M * (2 * x) ^ (K + 1) + L * (2 * x ^ (K + 1)) :=
            add_le_add ((happrox t ht').trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) ht _) hM.le))
              ((hlip _ _ ht₁ hp₁).trans (mul_le_mul_of_nonneg_left hgeom hL))
          _ ≤ _ := by
            rw [mul_pow]
            dsimp [E]
            nlinarith only [pow_nonneg hx (K + 1)]
    have hpval (i : ℕ) (hi : i < K) : |(P i).eval x| ≤ (N + 1 : ℝ) * A := by
      have hN : (P i).natDegree ≤ N := (hdeg i).trans
        (by have := Nat.mul_le_mul_right T (show 1 ≤ K by omega); dsimp [N]; omega)
      rw [(P i).eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
      calc
        _ ≤ ∑ n ∈ range (N + 1), |(P i).coeff n * x ^ n| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ range (N + 1), A := by
          apply sum_le_sum
          intro n hn
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
          simpa only [mul_one] using mul_le_mul (hPcoeff i hi n (by simpa using hn))
            (pow_le_one₀ hx hx₁) (pow_nonneg hx _) hA₀
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hqK := hqJ.trans hJK
    have hfp (i : ℕ) (hi : i < q) : |f i| ≤ Z := by
      have hh := abs_add_le (f i - (P i).eval x) ((P i).eval x)
      rw [sub_add_cancel] at hh
      have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := K + 1) hx hx₁) hE
      dsimp [Z]
      linarith only [hh, hfactor i (hi.trans_le hqK), hpval i (hi.trans_le hqK), h, mul_one E]
    have hprod : |(∏ i ∈ range q, f i) - (p q).eval x| ≤
        (K : ℝ) * Z ^ K * E * x ^ (J + 1) := by
      rw [Polynomial.eval_prod]
      have hz (i : ℕ) (hi : i < q) : |(P i).eval x| ≤ Z := by
        dsimp [Z]
        linarith only [hpval i (hi.trans_le hqK), hE]
      refine (product_error f (fun i => (P i).eval x) hZ (mul_nonneg hE (pow_nonneg hx _)) q
        hfp hz (fun i hi => hfactor i (hi.trans_le hqK))).trans ?_
      rw [← mul_assoc]
      have hh : (q : ℝ) * Z ^ q ≤ (K : ℝ) * Z ^ K :=
        mul_le_mul (by exact_mod_cast hqK) (pow_le_pow_right₀ hZ hqK)
          (pow_nonneg hZ₀ _) (Nat.cast_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hh hE)
        (pow_le_pow_of_le_one hx hx₁ (Nat.succ_le_succ hJK)) (pow_nonneg hx _) (by positivity)
    have htail := polynomial_tail (p q) hQ N J (hpdeg q hqK) (hJK.trans hKN)
      (hpcoeff q hqK) hx hx₁
    have hsum : ∑ n ∈ range (J + 1), u ^ n * b q n =
        ∑ n ∈ range (J + 1), (p q).coeff n * x ^ n := by
      apply sum_congr rfl
      intro n _
      dsimp [b, x]
      rw [mul_pow]
      ring
    change |(∏ i ∈ range q, f i) - _| ≤ _
    rw [hsum]
    have hpow : H ^ (J + 1) * u ^ (J + 1) = x ^ (J + 1) := (mul_pow _ _ _).symm
    change _ ≤ C * H ^ (J + 1) * u ^ (J + 1)
    rw [mul_assoc, hpow]
    exact (abs_sub_le _ ((p q).eval x) _).trans ((add_le_add hprod htail).trans (by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
      dsimp [C]
      linarith))

end
end KPZ.Foundations
