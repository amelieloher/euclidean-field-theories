module

public import Phi44.Defs.P1.LatticeOps
public import Phi44.Proofs.S7.Ref.ComplexDispersion
public import Phi44.Proofs.S7.Ref.HolomorphicBall
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniform local bounds for the pole-cleared reference symbol

Paper lines 665–669. Multiplication by the central denominator removes the
central pole, and the noncentral denominators stay nonzero throughout the
complex neighborhood. The smoothing symbol is included in the numerator of
each alias term of the covariance.
-/

open Filter Metric Complex
open scoped BigOperators

namespace Phi44.Proofs

/-- Smoothing multiplier in the complex chart of an alias. -/
@[expose] public noncomputable def complexAliasSmoothing (s : ℕ) (q : Fin 4 → ℂ) (k : Site) : ℂ :=
  1 - complexScaledOmega s q k / (64 * (s : ℂ) ^ 2)

/-- The four-dimensional block multiplier in a complex alias chart. -/
@[expose] public noncomputable def complexAliasWeight (s : ℕ) (q : Fin 4 → ℂ) (k : Site) : ℂ :=
  ∏ j, complexAliasFactor s (complexAliasMomentum s q k j)

/-- Denominator of the reference precision after cancellation at the central alias. -/
@[expose] public noncomputable def clearedReferenceDenom (s : ℕ) (τ ν t : ℂ)
    (q : Fin 4 → ℂ) : ℂ :=
  τ * complexAliasDenominator s ν t q 0 +
    complexAliasSmoothing s q 0 * complexAliasWeight s q 0 ^ 2 +
    ∑ k ∈ (centredBlock s).erase 0,
      complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 *
        complexAliasDenominator s ν t q 0 / complexAliasDenominator s ν t q k

private theorem centered_alias_bound {s : ℕ} {k : Site} (hk : k ∈ centredBlock s) (j : Fin 4) :
    2 * (k j).natAbs + 1 ≤ s := by
  have hj := (Fintype.mem_piFinset.mp hk) j
  have h := (Finset.mem_filter.mp hj).2
  rw [Int.abs_eq_natAbs] at h
  omega

private theorem centered_alias_noncentral_ge {k : Site} (hk : k ≠ 0) :
    1 ≤ ∑ j, (k j : ℝ) ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
    (show (1 : ℝ) ≤ |(k j : ℝ)| by exact_mod_cast Int.one_le_abs hj) 2
  rw [one_pow, sq_abs] at h
  exact h.trans (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ _))

private noncomputable def aliasWeightSq (k : ℤ) : ℝ := ((max 1 |(k : ℝ)|) ^ 2)⁻¹

private theorem aliasWeightSq_nonneg (k : ℤ) : 0 ≤ aliasWeightSq k :=
  inv_nonneg.mpr (sq_nonneg _)

private theorem aliasWeightSq_summable : Summable aliasWeightSq := by
  let f (k : ℤ) := if k = 0 then (1 : ℝ) else 0
  have hf : Summable f := (hasSum_ite_eq 0 (1 : ℝ)).summable
  have h := (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  refine (h.add hf).congr ?_
  intro k
  by_cases hk : k = 0
  · simp [aliasWeightSq, f, hk]
  · have hh : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    simp only [aliasWeightSq, max_eq_right hh, sq_abs, f, hk, ite_false, add_zero, one_div]

private theorem centered_alias_sq_sum_le (s : ℕ) :
    ∑ k ∈ (centredBlock s).erase 0, ∏ j, aliasWeightSq (k j) ≤
      (∑' n, aliasWeightSq n) ^ 4 := by
  classical
  calc
    _ ≤ ∑ k ∈ centredBlock s, ∏ j, aliasWeightSq (k j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => aliasWeightSq_nonneg _)
    _ = ∏ _j : Fin 4, ∑ n ∈ (Finset.Icc (-(s : ℤ)) s).filter fun z => 2 * |z| < (s : ℤ),
           aliasWeightSq n := by
      rw [centredBlock, Finset.sum_prod_piFinset]
    _ ≤ ∏ _j : Fin 4, ∑' n, aliasWeightSq n :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => aliasWeightSq_nonneg _)
        (fun _ _ => aliasWeightSq_summable.sum_le_tsum _ (fun n _ => aliasWeightSq_nonneg n))
    _ = _ := by simp

private theorem complexAliasWeight_sq_norm_le {s : ℕ} [NeZero s] (hs : Odd s)
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi)
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256)
    {k : Site} (hk : ∀ j, 2 * (k j).natAbs + 1 ≤ s) :
    ‖complexAliasWeight s q k ^ 2‖ ≤
      (4 + Real.exp 1) ^ 8 * ∏ j, aliasWeightSq (k j) := by
  let A := (4 + Real.exp 1)
  have hc : A ^ 8 = ∏ _ : Fin 4, A ^ 2 := by simp; ring
  rw [norm_pow, complexAliasWeight, norm_prod, ← Finset.prod_pow, hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro j _
  have h := pow_le_pow_left₀ (norm_nonneg _) (complexAliasFactor_alias_norm_le hs hx hq hk j) 2
  change _ ≤ A ^ 2 * aliasWeightSq (k j)
  simpa only [div_eq_mul_inv, mul_pow, inv_pow, A, aliasWeightSq] using h

/-- The central denominator stays bounded uniformly in the block side. -/
public theorem complexAliasDenominator_zero_norm_le {s : ℕ} [NeZero s]
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi)
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256)
    {ν t : ℂ} {ν₀ t₀ : ℝ} (hν₀ : ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hν : ‖ν - (ν₀ : ℂ)‖ ≤ 1 / 256) (ht : ‖t - (t₀ : ℂ)‖ ≤ 1 / 256) :
    ‖complexAliasDenominator s ν t q 0‖ ≤ 600 := by
  have hν' : ‖ν‖ ≤ 3 := (norm_le_norm_sub_add ν (ν₀ : ℂ)).trans (by
    rw [norm_real, Real.norm_of_nonneg (by linarith only [hν₀.1])]
    linarith only [hν, hν₀.2])
  have ht' : ‖t‖ ≤ 2 := (norm_le_norm_sub_add t (t₀ : ℂ)).trans (by
    rw [norm_real, Real.norm_of_nonneg ht₀.1]
    linarith only [ht, ht₀.2])
  have hs : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hd : (64 : ℝ) ≤ 64 * (s : ℝ) ^ 2 := by
    nlinarith only [hs, sq_nonneg ((s : ℝ) - 1)]
  have he : ‖t / (64 * (s : ℂ) ^ 2)‖ ≤ 1 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    exact (div_le_one (lt_of_lt_of_le (by norm_num) hd)).mpr
      (ht'.trans ((by norm_num : (2 : ℝ) ≤ 64).trans hd))
  have hf := (norm_sub_le ν (t / (64 * (s : ℂ) ^ 2))).trans (add_le_add hν' he)
  unfold complexAliasDenominator
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  have hg := mul_le_mul hf (complexScaledOmega_zero_norm_le (s := s) hx hq)
    (norm_nonneg _) (by norm_num)
  linarith only [hg, ht']

private theorem clearedReferenceDenom_norm_le :
    ∃ B > (0 : ℝ), ∀ (s : ℕ) [NeZero s], Odd s → ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      ∀ (x : Fin 4 → ℝ), (∀ j, |x j| ≤ Real.pi) →
      ∀ (q : Fin 4 → ℂ), (∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256) →
      ∀ (ν₀ t₀ : ℝ), ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2 → t₀ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (ν t : ℂ), ‖ν - (ν₀ : ℂ)‖ ≤ 1 / 256 → ‖t - (t₀ : ℂ)‖ ≤ 1 / 256 →
        ‖clearedReferenceDenom s τ ν t q‖ ≤ B := by
  let A := (4 + Real.exp 1) ^ 8
  let L := (∑' n, aliasWeightSq n) ^ 4
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 ≤ L := pow_nonneg (tsum_nonneg aliasWeightSq_nonneg) _
  refine ⟨1200 + 2 * A + 1200 * A * L, by positivity, ?_⟩
  intro s _ hs τ hτ x hx q hq ν₀ t₀ hν₀ ht₀ ν t hν ht
  have hc := complexAliasDenominator_zero_norm_le (s := s) hx hq hν₀ ht₀ hν ht
  have hb (k : Site) : ‖complexAliasSmoothing s q k‖ ≤ 2 :=
    complexAlias_smoothing_norm_le hq k
  have hf0 : ‖complexAliasWeight s q 0 ^ 2‖ ≤ A := by
    have hh := complexAliasWeight_sq_norm_le hs hx hq (k := 0)
      (fun j => by simpa using Nat.succ_le_of_lt (NeZero.pos s))
    simpa [aliasWeightSq, A] using hh
  have hτ' : ‖(τ : ℂ)‖ ≤ 2 := by
    rw [norm_real, Real.norm_of_nonneg hτ.1]
    exact hτ.2
  have hterm (k : Site) (hk : k ∈ (centredBlock s).erase 0) :
      ‖complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 *
        complexAliasDenominator s ν t q 0 / complexAliasDenominator s ν t q k‖ ≤
        (1200 * A) * ∏ j, aliasWeightSq (k j) := by
    have hkc := centered_alias_bound (Finset.mem_of_mem_erase hk)
    have hk0 := Finset.ne_of_mem_erase hk
    have hqk : 1 ≤ ‖complexAliasDenominator s ν t q k‖ :=
      (centered_alias_noncentral_ge hk0).trans
        ((complexAliasDenominator_re_ge hx hq hkc hk0 hν₀ ht₀ hν ht).trans (re_le_norm _))
    rw [norm_div, norm_mul, norm_mul]
    have hmul := mul_le_mul (mul_le_mul (hb k) (complexAliasWeight_sq_norm_le hs hx hq hkc)
      (norm_nonneg _) (by norm_num)) hc (norm_nonneg _) (by
        exact mul_nonneg (by norm_num) (mul_nonneg hA.le (Finset.prod_nonneg fun _ _ => aliasWeightSq_nonneg _)))
    refine (div_le_self (by positivity) hqk).trans (hmul.trans_eq ?_)
    change 2 * (A * _) * 600 = _
    ring
  have hsum : ‖∑ k ∈ (centredBlock s).erase 0,
      complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 *
        complexAliasDenominator s ν t q 0 / complexAliasDenominator s ν t q k‖ ≤ 1200 * A * L := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (centered_alias_sq_sum_le s) (by positivity)
  unfold clearedReferenceDenom
  refine (norm_add_le ..).trans (add_le_add ?_ hsum)
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul]
  have hτq : ‖(τ : ℂ)‖ * ‖complexAliasDenominator s ν t q 0‖ ≤ 1200 := by
    have hh := mul_le_mul hτ' hc (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at hh ⊢
    exact hh
  exact add_le_add hτq (mul_le_mul (hb 0) hf0 (norm_nonneg _) (by norm_num))

private theorem clearedReferenceDenom_real_lower {s : ℕ} [NeZero s] (hs : Odd s)
    {τ ν t : ℝ} (hτ : 0 ≤ τ) (hν : 1 / 2 ≤ ν) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi) :
    1 / 512 ≤ (clearedReferenceDenom s τ ν t (fun j => (x j : ℂ))).re := by
  let p (k : Site) (j : Fin 4) := (x j + (k j : ℝ) * (2 * Real.pi)) / s
  let W (k : Site) := omegaSymbol (p k)
  let B (k : Site) := 1 - W k / 64
  let Q (k : Site) := (ν - t / (64 * (s : ℝ) ^ 2)) * ((s : ℝ) ^ 2 * W k) + t
  let f (k : Site) := ∏ j, aliasFactor s (p k j)
  let q (j : Fin 4) := (x j : ℂ)
  have hw (k : Site) : 0 ≤ W k := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hB (k : Site) : 3 / 4 ≤ B k := by
    have hh : W k ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p k j)]
    norm_num at hh
    dsimp only [B]
    linarith only [hh]
  have hQ (k : Site) : 0 ≤ Q k := by
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
    have hden : 64 ≤ 64 * (s : ℝ) ^ 2 := by
      nlinarith only [hs1, sq_nonneg ((s : ℝ) - 1)]
    have hdiv : t / (64 * (s : ℝ) ^ 2) ≤ 1 / 64 :=
      div_le_div_of_nonneg_right ht.2 (by linarith only [hden]) |>.trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden)
    exact add_nonneg (mul_nonneg (by linarith only [hν, hdiv])
      (mul_nonneg (sq_nonneg _) (hw k))) ht.1
  have hS0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hBc (k : Site) : complexAliasSmoothing s q k = (B k : ℂ) := by
    change 1 - complexScaledOmega s (fun j => (x j : ℂ)) k / (64 * (s : ℂ) ^ 2) = _
    rw [complexScaledOmega_ofReal]
    have he : (s : ℝ) ^ 2 * W k / (64 * (s : ℝ) ^ 2) = W k / 64 := by
      field_simp [hS0]
    change 1 - (((s : ℝ) ^ 2 * W k : ℝ) : ℂ) / (64 * (s : ℂ) ^ 2) = _
    simp only [B, ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]
    have hcast := congrArg Complex.ofReal he
    push_cast at hcast
    rw [← hcast]
    push_cast
    rfl
  have hQc (k : Site) : complexAliasDenominator s ν t q k = (Q k : ℂ) := by
    simp only [complexAliasDenominator, q, complexScaledOmega_ofReal, Q, W, p,
      ofReal_add, ofReal_mul, ofReal_sub, ofReal_div, ofReal_ofNat, ofReal_pow, ofReal_natCast]
  have hfc (k : Site) : complexAliasWeight s q k = (f k : ℂ) := by
    dsimp only [complexAliasWeight, f]
    rw [ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have he : complexAliasMomentum s q k j = (p k j : ℂ) := by
      simp only [complexAliasMomentum, q, p, ofReal_div, ofReal_add, ofReal_mul, ofReal_natCast,
        ofReal_intCast, ofReal_ofNat]
    rw [he, complexAliasFactor_ofReal s hs]
  have hf0 : (1 / 2 : ℝ) ^ 4 ≤ |f 0| := by
    dsimp only [f]
    rw [Finset.abs_prod]
    calc
      _ = ∏ _ : Fin 4, (1 / 2 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ => by
        simpa only [p, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero] using
          aliasFactor_central_abs_ge (s := s) (hx j))
  have hf0sq : 1 / 256 ≤ f 0 ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 4) hf0 2
    rw [sq_abs] at h
    norm_num at h
    exact h
  have hb₀ : (1 / 512 : ℝ) ≤ B 0 * f 0 ^ 2 := by
    have hh := mul_le_mul (hB 0) hf0sq (by norm_num) (by linarith only [hB 0])
    linarith only [hh]
  change _ ≤ (clearedReferenceDenom s τ ν t q).re
  simp only [clearedReferenceDenom, hBc, hQc, hfc, ← ofReal_pow, ← ofReal_mul, ← ofReal_div,
    ← ofReal_add, ← ofReal_sum, ofReal_re]
  have hterm : 0 ≤ ∑ k ∈ (centredBlock s).erase 0, B k * f k ^ 2 * Q 0 / Q k :=
    Finset.sum_nonneg fun k _ => div_nonneg
      (mul_nonneg (mul_nonneg (by linarith only [hB k]) (sq_nonneg _)) (hQ 0)) (hQ k)
  linarith only [hb₀, hterm, mul_nonneg hτ (hQ 0)]

private abbrev SymbolParameters := ℂ × ℂ × (Fin 4 → ℂ)

private theorem symbolParameters_closedBall {w : SymbolParameters} {ν t : ℝ} {x : Fin 4 → ℝ} {r : ℝ} :
    w ∈ closedBall ((ν : ℂ), (t : ℂ), fun i => (x i : ℂ)) r ↔
      ‖w.1 - (ν : ℂ)‖ ≤ r ∧ ‖w.2.1 - (t : ℂ)‖ ≤ r ∧ ∀ j, ‖w.2.2 j - (x j : ℂ)‖ ≤ r := by
  rw [mem_closedBall_iff_norm, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonempty]
  rfl

/-- The cleared expression is differentiable at every point where its
noncentral denominators are nonzero. -/
public theorem clearedReferenceDenom_diffAt {s : ℕ} [NeZero s] (τ : ℝ)
    {w : ℂ × ℂ × (Fin 4 → ℂ)}
    (hne : ∀ k ∈ (centredBlock s).erase 0, complexAliasDenominator s w.1 w.2.1 w.2.2 k ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ × ℂ × (Fin 4 → ℂ) => clearedReferenceDenom s τ w.1 w.2.1 w.2.2) w := by
  have hΩ (k : Site) : DifferentiableAt ℂ (fun w : SymbolParameters =>
      complexScaledOmega s w.2.2 k) w := by
    unfold complexScaledOmega complexAliasMomentum
    exact DifferentiableAt.fun_sum fun j _ => by fun_prop
  have hb (k : Site) : DifferentiableAt ℂ (fun w : SymbolParameters =>
      complexAliasSmoothing s w.2.2 k) w := by
    unfold complexAliasSmoothing
    fun_prop
  have hd (k : Site) : DifferentiableAt ℂ (fun w : SymbolParameters =>
      complexAliasDenominator s w.1 w.2.1 w.2.2 k) w := by
    unfold complexAliasDenominator
    fun_prop
  have hf (k : Site) : DifferentiableAt ℂ (fun w : SymbolParameters => complexAliasWeight s w.2.2 k) w := by
    unfold complexAliasWeight
    have hf' (j : Fin 4) : DifferentiableAt ℂ (fun u : SymbolParameters =>
        complexAliasFactor s (complexAliasMomentum s u.2.2 k j)) w := by
      apply (complexAliasFactor_analytic s _).differentiableAt.comp w
      unfold complexAliasMomentum
      fun_prop
    have hh := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 4)))
      (fun j _ => (hf' j).hasFDerivAt)
    simpa only [Finset.prod_apply] using hh.differentiableAt
  unfold clearedReferenceDenom
  have hsum : DifferentiableAt ℂ (fun w : SymbolParameters => ∑ k ∈ (centredBlock s).erase 0,
      complexAliasSmoothing s w.2.2 k * complexAliasWeight s w.2.2 k ^ 2 *
        complexAliasDenominator s w.1 w.2.1 w.2.2 0 / complexAliasDenominator s w.1 w.2.1 w.2.2 k) w :=
    DifferentiableAt.fun_sum fun k hk => by
      simp only [div_eq_mul_inv]
      exact (((hb k).mul ((hf k).pow 2)).mul (hd 0)).mul ((hd k).inv (hne k hk))
  exact ((differentiableAt_const (τ : ℂ)).mul (hd 0) |>.add
    ((hb 0).mul ((hf 0).pow 2))).add hsum

/-- After shrinking the neighborhood by an absolute amount, the cleared
denominator stays uniformly away from zero, including at zero mass. -/
public theorem clearedReferenceDenom_uniform_re_ge :
    ∃ r > (0 : ℝ), r ≤ 1 / 256 ∧
      ∀ (s : ℕ) [NeZero s], Odd s → ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      ∀ (x : Fin 4 → ℝ), (∀ j, |x j| ≤ Real.pi) →
      ∀ (q : Fin 4 → ℂ), (∀ j, ‖q j - (x j : ℂ)‖ ≤ r) →
      ∀ (ν₀ t₀ : ℝ), ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2 → t₀ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (ν t : ℂ), ‖ν - (ν₀ : ℂ)‖ ≤ r → ‖t - (t₀ : ℂ)‖ ≤ r →
        1 / 1024 ≤ (clearedReferenceDenom s τ ν t q).re := by
  obtain ⟨B, hB, hupper⟩ := clearedReferenceDenom_norm_le
  let ρ := (1 / 256 : ℝ)
  let r := min (ρ / 2) (ρ / (2048 * B))
  have hρ : 0 < ρ := by norm_num [ρ]
  have hr : 0 < r := lt_min (half_pos hρ) (by positivity)
  have hrρ : r ≤ ρ / 2 := min_le_left _ _
  refine ⟨r, hr, hrρ.trans (half_le_self hρ.le), ?_⟩
  intro s _ hs τ hτ x hx q hq ν₀ t₀ hν₀ ht₀ ν t hν ht
  let F (w : SymbolParameters) := clearedReferenceDenom s τ w.1 w.2.1 w.2.2
  let v : SymbolParameters := ((ν₀ : ℂ), (t₀ : ℂ), fun j => (x j : ℂ))
  let w : SymbolParameters := (ν, t, q)
  have hv : 1 / 512 ≤ (F v).re := clearedReferenceDenom_real_lower hs hτ.1 hν₀.1 ht₀ hx
  have hw : w ∈ closedBall v r := symbolParameters_closedBall.mpr ⟨hν, ht, hq⟩
  have hdiff : DifferentiableOn ℂ F (closedBall v ρ) := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := symbolParameters_closedBall.mp hu
    apply (clearedReferenceDenom_diffAt τ (w := u) ?_).differentiableWithinAt
    intro k hk he
    have h := complexAliasDenominator_re_ge hx h3 (centered_alias_bound (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk) hν₀ ht₀ h1 h2
    rw [he, zero_re] at h
    exact (by norm_num : ¬(1 : ℝ) ≤ 0) ((centered_alias_noncentral_ge (Finset.ne_of_mem_erase hk)).trans h)
  have hnorm (u : SymbolParameters) (hu : u ∈ closedBall v ρ) : ‖F u‖ ≤ B := by
    obtain ⟨h1, h2, h3⟩ := symbolParameters_closedBall.mp hu
    exact hupper s hs τ hτ x hx u.2.2 h3 ν₀ t₀ hν₀ ht₀ u.1 u.2.1 h1 h2
  have hchange := ref_holomorphicBall_change_le F hρ hdiff hnorm
    (closedBall_subset_closedBall hrρ hw)
  have hd : ‖w - v‖ ≤ ρ / (2048 * B) :=
    (mem_closedBall_iff_norm.mp hw).trans (min_le_right _ _)
  have hsmall : ‖F w - F v‖ ≤ 1 / 1024 := by
    refine hchange.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
    field_simp [hρ.ne', hB.ne']
    norm_num
  have hRe := re_le_norm (F v - F w)
  rw [sub_re, norm_sub_rev] at hRe
  change _ ≤ (F w).re
  linarith only [hv, hRe, hsmall]

end Phi44.Proofs
