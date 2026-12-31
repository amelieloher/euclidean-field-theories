module

public import YMFlow.M2.Proofs.Comparison.Sbar
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.LatticeSym.PJ1

/-!
# p.comparison: the Gaussian average of a family with (e.everyfield)

For a family `r` with (e.everyfield) and a kernel `J` from coarse to fine links decaying like
`exp(-c_J |e' - b e|)`, the terms `Π_k J(e'_k, e_k) E[D r_i(JB + Z)(e')[X]]` of the derivatives of
`B ↦ E[Σ_i r_i(JB + Z)]` (`remGaussTerm`):
* `gauss_pt`: summed over `(i, e')` at one coarse tuple, at most the bound of the family times the
  column sums of `J` (uniformly in `B`, since (e.everyfield) is uniform in the field);
* `gauss_tail`: with the weight `exp(κ diam)` of the coarse tuple, summed over the coarse tuples.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory YMFlow

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

theorem sum_lintegral_le {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) {ι : Type}
    (s : Finset ι) (f : ι → Ω₀ → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ ω, f i ω ∂P ≤ ∫⁻ ω, ∑ i ∈ s, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (add_le_add_right ih _).trans ?_
    refine (le_lintegral_add _ _).trans (lintegral_mono fun ω => ?_)
    rw [Finset.sum_insert ha]

theorem tsum_lintegral_le' {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) {ι : Type}
    (f : ι → Ω₀ → ℝ≥0∞) : ∑' i, ∫⁻ ω, f i ω ∂P ≤ ∫⁻ ω, ∑' i, f i ω ∂P := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s =>
    (sum_lintegral_le P s f).trans (lintegral_mono fun ω => ENNReal.sum_le_tsum s)

theorem enorm_prod_real {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]

/-- One summand of the Gaussian average, bounded by the integral of the size of the derivative. -/
theorem enorm_gaussTerm_le {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (Jp : ℝ) (g : Ω₀ → ℝ) :
    ‖Jp * ∫ ω, g ω ∂P‖ₑ ≤ ‖Jp‖ₑ * ∫⁻ ω, ‖g ω‖ₑ ∂P := by
  rw [enorm_mul]
  gcongr
  exact enorm_integral_le_lintegral_enorm _

/-! ## Sums of the decay of `J` -/

theorem col_exp_le {a : ℝ} (ha : 0 < a) (b : ℕ) (e : Link ℤ) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (-(a * pdist f.1 (coarseZ b e.1)))) ≤
      ENNReal.ofReal (YMFlow.Lib.Series.Sρ a) := by
  have h := YMFlow.Lib.Series.tsum_exp_ldist_le ha ((coarseZ b e.1, 0) : Link ℤ)
  refine le_trans (le_of_eq ?_) h
  refine tsum_congr fun f => ?_
  simp only [ldist]
  rw [YMFlow.Lib.LatticeSym.pdist_comm']

theorem pdist_div_le {b : ℕ} (hb : 1 ≤ b) (x y : Pt ℤ) :
    pdist (fun α => x α / (b : ℤ)) y ≤ pdist x (coarseZ b y) + b := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  refine YMFlow.Lib.LatticeSym.pdist_le_of fun α => ?_
  have h1 := YMFlow.Lib.LatticeSym.natAbs_le_pdist x (coarseZ b y) α
  have h2 : |x α - coarseZ b y α| ≤ (pdist x (coarseZ b y) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  have hq := Int.mul_ediv_add_emod (x α) b
  have hr0 := Int.emod_nonneg (x α) (ne_of_gt hb')
  have hr1 := Int.emod_lt_of_pos (x α) hb'
  have hc : coarseZ b y α = (b : ℤ) * y α := rfl
  rw [hc] at h2
  have h3 : |(b : ℤ) * (x α / b - y α)| ≤ (pdist x (coarseZ b y) : ℤ) + b := by
    have : (b : ℤ) * (x α / b - y α) = (x α - b * y α) - x α % b := by linarith
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hr0]
    linarith
  have h4 : |x α / (b : ℤ) - y α| ≤ |(b : ℤ) * (x α / b - y α)| := by
    rw [abs_mul, abs_of_pos hb']
    have : (1 : ℤ) ≤ b := by exact_mod_cast hb
    nlinarith [abs_nonneg (x α / (b : ℤ) - y α)]
  push_cast
  linarith

theorem row_exp_le {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 1 ≤ b) (f : Link ℤ) :
    ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (-(a * pdist f.1 (coarseZ b e.1)))) ≤
      ENNReal.ofReal (Real.exp (a * b) * YMFlow.Lib.Series.Sρ a) := by
  set q : Pt ℤ := fun α => f.1 α / (b : ℤ)
  have h := YMFlow.Lib.Series.tsum_exp_ldist_le ha ((q, 0) : Link ℤ)
  have hS : 0 ≤ Real.exp (a * b) := (Real.exp_pos _).le
  calc ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (-(a * pdist f.1 (coarseZ b e.1))))
      ≤ ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (a * b)) *
          ENNReal.ofReal (Real.exp (-(a * ldist ((q, 0) : Link ℤ) e))) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [← ENNReal.ofReal_mul hS, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h1 : (pdist q e.1 : ℝ) ≤ pdist f.1 (coarseZ b e.1) + b := by
          exact_mod_cast pdist_div_le hb f.1 e.1
        simp only [ldist]
        nlinarith
    _ = ENNReal.ofReal (Real.exp (a * b)) *
          ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (-(a * ldist ((q, 0) : Link ℤ) e))) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (a * b)) * ENNReal.ofReal (YMFlow.Lib.Series.Sρ a) := by gcongr
    _ = _ := (ENNReal.ofReal_mul hS).symm

/-- The decay of `J` with an exponential weight of the rate `κ ≤ c_J/2`. -/
theorem J_weight_le {J : Kern} {b : ℕ} {cJ CJ : ℝ}
    (hJ : ∀ f e, |J f e| ≤ CJ * Real.exp (-(cJ * pdist f.1 (coarseZ b e.1))))
    {κ : ℝ} (hκ : κ ≤ cJ / 2) (f e : Link ℤ) :
    ENNReal.ofReal (Real.exp (κ * pdist f.1 (coarseZ b e.1))) * ‖J f e‖ₑ ≤
      ENNReal.ofReal CJ * ENNReal.ofReal (Real.exp (-(cJ / 2 * pdist f.1 (coarseZ b e.1)))) := by
  have hd : (0 : ℝ) ≤ pdist f.1 (coarseZ b e.1) := Nat.cast_nonneg _
  have hJ0 : 0 ≤ CJ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg (J f e)).trans (hJ f e)) (Real.exp_pos _)
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul hJ0]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (κ * pdist f.1 (coarseZ b e.1)) * |J f e|
      ≤ Real.exp (κ * pdist f.1 (coarseZ b e.1)) *
          (CJ * Real.exp (-(cJ * pdist f.1 (coarseZ b e.1)))) := by gcongr; exact hJ f e
    _ = CJ * Real.exp (κ * pdist f.1 (coarseZ b e.1) + -(cJ * pdist f.1 (coarseZ b e.1))) := by
        rw [Real.exp_add]; ring
    _ ≤ CJ * Real.exp (-(cJ / 2 * pdist f.1 (coarseZ b e.1))) := by
        gcongr
        nlinarith

/-! ## The Gaussian average at one tuple -/

theorem enorm_dirDeriv_le_sup {k n : ℕ} {f : Field ℤ (Lie N) → ℝ} (hf : SmoothSlices n f)
    (hk : k ≤ n) (A : Field ℤ (Lie N)) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N)
    (hXs : ∀ i, ‖Xs i‖ ≤ 1) : ‖dirDeriv f A es Xs‖ₑ ≤ dirDerivSup f A es :=
  (enorm_dirDeriv_le_prod hf hk A es Xs).trans
    ((mul_le_mul_left (prod_enorm_le_one Xs hXs) _).trans (one_mul _).le)

/-- The sum of the summands of the Gaussian average over the terms and the fine tuples. -/
theorem gauss_sum_le {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ}
    {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) (J : Kern)
    (B : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    ∑' p : ι × (Fin l → Link ℤ),
        ‖(∏ k, J (p.2 k) (es k)) * ∫ ω, dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs ∂P‖ₑ ≤
      ∑' e' : Fin l → Link ℤ, (∏ k, ‖J (e' k) (es k)‖ₑ) *
        ∑' i, ∫⁻ ω, ‖dirDeriv (r i) (J.act B + Z ω) e' Xs‖ₑ ∂P := by
  calc _ ≤ ∑' p : ι × (Fin l → Link ℤ), (∏ k, ‖J (p.2 k) (es k)‖ₑ) *
          ∫⁻ ω, ‖dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs‖ₑ ∂P :=
        ENNReal.tsum_le_tsum fun p => (enorm_gaussTerm_le P _ _).trans (by rw [enorm_prod_real])
    _ = _ := by
        rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
        refine tsum_congr fun e' => ?_
        dsimp only
        exact ENNReal.tsum_mul_left

/-! ## The far tail of the Gaussian average -/

theorem diam_weight_le {b : ℕ} (hb : 1 ≤ b) {κ : ℝ} (hκ : 0 ≤ κ) {l : ℕ}
    (E e' : Fin l → Link ℤ) :
    ENNReal.ofReal (Real.exp (κ * tupleDiam E)) ≤
      ENNReal.ofReal (Real.exp (κ * tupleDiam e')) *
        ∏ k, ENNReal.ofReal (Real.exp (2 * κ * pdist (e' k).1 (coarseZ b (E k).1))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h : (tupleDiam E : ℝ) ≤ tupleDiam e' + 2 * ∑ k, (pdist (e' k).1 (coarseZ b (E k).1) : ℝ) := by
    exact_mod_cast YMFlow.Lib.LatticeSym.tupleDiam_le hb E e'
  rw [← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left h hκ]

theorem row_w_le {J : Kern} {b : ℕ} (hb : 1 ≤ b) {cJ CJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ f e, |J f e| ≤ CJ * Real.exp (-(cJ * pdist f.1 (coarseZ b e.1))))
    {κ : ℝ} (hκ : 2 * κ ≤ cJ / 2) (f : Link ℤ) :
    ∑' g : Link ℤ, ENNReal.ofReal (Real.exp (2 * κ * pdist f.1 (coarseZ b g.1))) * ‖J f g‖ₑ ≤
      ENNReal.ofReal CJ * ENNReal.ofReal (Real.exp (cJ / 2 * b) * YMFlow.Lib.Series.Sρ (cJ / 2)) := by
  calc _ ≤ ∑' g : Link ℤ, ENNReal.ofReal CJ *
          ENNReal.ofReal (Real.exp (-(cJ / 2 * pdist f.1 (coarseZ b g.1)))) :=
        ENNReal.tsum_le_tsum fun g => J_weight_le hJ hκ f g
    _ = _ := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr; exact row_exp_le (by positivity) hb f

theorem col_w_le {J : Kern} {b : ℕ} {cJ CJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ f e, |J f e| ≤ CJ * Real.exp (-(cJ * pdist f.1 (coarseZ b e.1))))
    {κ : ℝ} (hκ : 2 * κ ≤ cJ / 2) (e : Link ℤ) :
    ∑' f : Link ℤ, ENNReal.ofReal (Real.exp (2 * κ * pdist f.1 (coarseZ b e.1))) * ‖J f e‖ₑ ≤
      ENNReal.ofReal CJ * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (cJ / 2)) := by
  calc _ ≤ ∑' f : Link ℤ, ENNReal.ofReal CJ *
          ENNReal.ofReal (Real.exp (-(cJ / 2 * pdist f.1 (coarseZ b e.1)))) :=
        ENNReal.tsum_le_tsum fun f => J_weight_le hJ hκ f e
    _ = _ := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr; exact col_exp_le (by positivity) b e

/-- The weighted sum over the tails of the fine tuples with a given first link. -/
theorem inner_tail_le {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    (Ag : Ω₀ → Field ℤ (Lie N)) (e0 : Link ℤ) {j' : ℕ} (hj : j' < 6) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : 2 * κ ≤ c / (2 * (1 + Real.log β ^ 2)))
    (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' tl : Fin j' → Link ℤ,
        ENNReal.ofReal (Real.exp (κ * tupleDiam (Fin.cons e0 tl : Fin (j' + 1) → Link ℤ))) *
        ∑' i, ∫⁻ ω, ‖dirDeriv (r i) (Ag ω) (Fin.cons e0 tl : Fin (j' + 1) → Link ℤ) Xs‖ₑ ∂P ≤
      ENNReal.ofReal (C * β ^ C * Real.exp κ * (1 + 2 * (1 + Real.log β ^ 2) / c)) := by
  calc _ ≤ ∑' tl : Fin j' → Link ℤ, ∫⁻ ω, ∑' i,
          ENNReal.ofReal (Real.exp (κ * tupleDiam (Fin.cons e0 tl : Fin (j' + 1) → Link ℤ))) *
            dirDerivSup (r i) (Ag ω) (Fin.cons e0 tl : Fin (j' + 1) → Link ℤ) ∂P := by
        refine ENNReal.tsum_le_tsum fun tl => ?_
        rw [← ENNReal.tsum_mul_left]
        refine le_trans ?_ (tsum_lintegral_le' P _)
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun ω =>
          mul_le_mul_right (enorm_dirDeriv_le_sup (hF.1 i) (by omega) _ _ _ hXs) _
    _ ≤ ∫⁻ ω, ∑' tl : Fin j' → Link ℤ, ∑' i,
          ENNReal.ofReal (Real.exp (κ * tupleDiam (Fin.cons e0 tl : Fin (j' + 1) → Link ℤ))) *
            dirDerivSup (r i) (Ag ω) (Fin.cons e0 tl : Fin (j' + 1) → Link ℤ) ∂P :=
        tsum_lintegral_le' P _
    _ ≤ ∫⁻ _ω, ENNReal.ofReal (C * β ^ C * Real.exp κ * (1 + 2 * (1 + Real.log β ^ 2) / c)) ∂P :=
        lintegral_mono fun ω => lc_exp_bound hF hc hC hβ (Ag ω) e0 hj hκ0 hκ
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **The far tail of the Gaussian average**: with the weight `exp(κ diam)` of the coarse tuple. -/
theorem gauss_tail {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    (Z : Ω₀ → Field ℤ (Lie N)) (J : Kern) {b : ℕ} (hb : 1 ≤ b) {cJ CJ : ℝ} (hcJ : 0 < cJ)
    (hJ : ∀ f e, |J f e| ≤ CJ * Real.exp (-(cJ * pdist f.1 (coarseZ b e.1))))
    (B : Field ℤ (Lie N)) (e : Link ℤ) {j' : ℕ} (hj : j' < 6) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : 2 * κ ≤ c / (2 * (1 + Real.log β ^ 2))) (hκJ : 2 * κ ≤ cJ / 2)
    (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' es : Fin j' → Link ℤ,
        ENNReal.ofReal (Real.exp (κ * tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ))) *
        ∑' p : ι × (Fin (j' + 1) → Link ℤ),
          ‖(∏ k, J (p.2 k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k)) *
            ∫ ω, dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs ∂P‖ₑ ≤
      (ENNReal.ofReal CJ * ENNReal.ofReal (Real.exp (cJ / 2 * b) * YMFlow.Lib.Series.Sρ (cJ / 2))) ^ j' *
        ((ENNReal.ofReal CJ * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (cJ / 2))) *
        ENNReal.ofReal (C * β ^ C * Real.exp κ * (1 + 2 * (1 + Real.log β ^ 2) / c))) := by
  set Rw := ENNReal.ofReal CJ * ENNReal.ofReal (Real.exp (cJ / 2 * b) * YMFlow.Lib.Series.Sρ (cJ / 2))
  set Cw := ENNReal.ofReal CJ * ENNReal.ofReal (YMFlow.Lib.Series.Sρ (cJ / 2))
  set LC := ENNReal.ofReal (C * β ^ C * Real.exp κ * (1 + 2 * (1 + Real.log β ^ 2) / c))
  set S : (Fin (j' + 1) → Link ℤ) → ℝ≥0∞ := fun e' =>
    ∑' i, ∫⁻ ω, ‖dirDeriv (r i) (J.act B + Z ω) e' Xs‖ₑ ∂P with hS
  set w : Link ℤ → Link ℤ → ℝ≥0∞ := fun f g =>
    ENNReal.ofReal (Real.exp (2 * κ * pdist f.1 (coarseZ b g.1))) * ‖J f g‖ₑ with hw
  set D : (Fin (j' + 1) → Link ℤ) → ℝ≥0∞ := fun e' =>
    ENNReal.ofReal (Real.exp (κ * tupleDiam e')) with hD
  have h1 : ∀ es : Fin j' → Link ℤ,
      ENNReal.ofReal (Real.exp (κ * tupleDiam (Fin.cons e es : Fin (j' + 1) → Link ℤ))) *
        ∑' p : ι × (Fin (j' + 1) → Link ℤ),
          ‖(∏ k, J (p.2 k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k)) *
            ∫ ω, dirDeriv (r p.1) (J.act B + Z ω) p.2 Xs ∂P‖ₑ ≤
      ∑' e' : Fin (j' + 1) → Link ℤ,
        D e' * S e' * ∏ k, w (e' k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k) := by
    intro es
    refine (mul_le_mul_right (gauss_sum_le P Z J B _ Xs) _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun e' => ?_
    calc _ ≤ (D e' * ∏ k, ENNReal.ofReal (Real.exp (2 * κ *
            pdist (e' k).1 (coarseZ b ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k).1)))) *
          ((∏ k, ‖J (e' k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k)‖ₑ) * S e') := by
          gcongr; exact diam_weight_le hb hκ0 _ _
      _ = _ := by simp only [hw, Finset.prod_mul_distrib]; ring
  have h2 : ∀ e' : Fin (j' + 1) → Link ℤ,
      ∑' es : Fin j' → Link ℤ, ∏ k, w (e' k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k) ≤
        w (e' 0) e * Rw ^ j' := by
    intro e'
    have : ∀ es : Fin j' → Link ℤ, ∏ k, w (e' k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k) =
        w (e' 0) e * ∏ k : Fin j', w (e' k.succ) (es k) := fun es => by
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [this]
    rw [ENNReal.tsum_mul_left, YMFlow.Lib.Series.tsum_pi_prod j' (fun k g => w (e' k.succ) g)]
    gcongr
    calc ∏ k : Fin j', ∑' g, w (e' k.succ) g ≤ ∏ _k : Fin j', Rw :=
          Finset.prod_le_prod' fun k _ => row_w_le hb hcJ hJ hκJ _
      _ = Rw ^ j' := by simp
  calc _ ≤ ∑' es : Fin j' → Link ℤ, ∑' e' : Fin (j' + 1) → Link ℤ,
          D e' * S e' * ∏ k, w (e' k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k) :=
        ENNReal.tsum_le_tsum h1
    _ = ∑' e' : Fin (j' + 1) → Link ℤ, D e' * S e' *
          ∑' es : Fin j' → Link ℤ, ∏ k, w (e' k) ((Fin.cons e es : Fin (j' + 1) → Link ℤ) k) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e' => ?_
        exact ENNReal.tsum_mul_left
    _ ≤ ∑' e' : Fin (j' + 1) → Link ℤ, D e' * S e' * (w (e' 0) e * Rw ^ j') :=
        ENNReal.tsum_le_tsum fun e' => mul_le_mul_right (h2 e') _
    _ = Rw ^ j' * ∑' e0 : Link ℤ, w e0 e *
          ∑' tl : Fin j' → Link ℤ, D (Fin.cons e0 tl) * S (Fin.cons e0 tl) := by
        rw [← (Fin.consEquiv fun _ : Fin (j' + 1) => Link ℤ).tsum_eq, ENNReal.tsum_prod',
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun e0 => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun tl => ?_
        simp only [Fin.consEquiv_apply, Fin.cons_zero]
        have hc : (Fin.consEquiv fun _ : Fin (j' + 1) => Link ℤ) (e0, tl) = Fin.cons e0 tl := rfl
        rw [hc]
        ring
    _ ≤ Rw ^ j' * ∑' e0 : Link ℤ, w e0 e * LC :=
        mul_le_mul_right (ENNReal.tsum_le_tsum fun e0 => mul_le_mul_right
          (inner_tail_le hF hc hC hβ P (fun ω => J.act B + Z ω) e0 hj hκ0 hκ Xs hXs) _) _
    _ = Rw ^ j' * ((∑' e0, w e0 e) * LC) := by rw [ENNReal.tsum_mul_right]
    _ ≤ Rw ^ j' * (Cw * LC) := by gcongr; exact col_w_le hcJ hJ hκJ e

end YMFlow.M2.Proofs.Comparison
