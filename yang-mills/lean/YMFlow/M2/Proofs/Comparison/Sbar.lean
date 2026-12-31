module

public import YMFlow.M2.Proofs.Comparison.Lip
public import YMFlow.Lib.OneStep.XM1

/-!
# p.comparison: families with (e.everyfield) at one tuple, and the terms of `S̄_{m+1}`

* `fam_pt_le`, `fam_enorm_le`, `fam_summable`: at one tuple the termwise derivatives of a family with
  (e.everyfield) sum to at most a power of `β` (uniformly in the field), so they are summable;
* `tsum_sub_enorm_le`: the difference of two convergent sums is at most the sum of the differences;
* `sbar_everyField`, `sbar_dep`: the terms of `S̄_{m+1}(exp(β_m^{-1/2}B))` satisfy (e.everyfield) with
  `β_{m+1}` and depend on finitely many links.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open YMFlow

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ}

/-! ## Families at one tuple -/

theorem fam_pt_le {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    (A : Field ℤ (Lie N)) (e : Link ℤ) {j' : ℕ} (hj : j' < 6) (es : Fin j' → Link ℤ) :
    ∑' i, dirDerivSup (r i) A (Fin.cons e es : Fin (j' + 1) → Link ℤ) ≤
      ENNReal.ofReal (C * β ^ C * (1 + 2 * (1 + Real.log β ^ 2) / c)) := by
  have h := lc_exp_bound hF hc hC hβ A e hj le_rfl (by rw [mul_zero]; positivity)
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, mul_one] at h
  exact (ENNReal.le_tsum es).trans h

theorem prod_enorm_le_one {k : ℕ} (Xs : Fin k → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∏ i, ‖Xs i‖ₑ ≤ 1 := by
  calc ∏ i, ‖Xs i‖ₑ ≤ ∏ _i : Fin k, (1 : ℝ≥0∞) :=
        Finset.prod_le_prod' fun i _ => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hXs i)
    _ = 1 := by simp

theorem fam_enorm_le' {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    (A : Field ℤ (Lie N)) {j' : ℕ} (hj : j' < 6) (es : Fin (j' + 1) → Link ℤ)
    (Xs : Fin (j' + 1) → Lie N) :
    ∑' i, ‖dirDeriv (r i) A es Xs‖ₑ ≤
      (∏ i, ‖Xs i‖ₑ) * ENNReal.ofReal (C * β ^ C * (1 + 2 * (1 + Real.log β ^ 2) / c)) := by
  have hes : es = Fin.cons (es 0) (Fin.tail es) := (Fin.cons_self_tail es).symm
  calc ∑' i, ‖dirDeriv (r i) A es Xs‖ₑ ≤ ∑' i, (∏ k, ‖Xs k‖ₑ) * dirDerivSup (r i) A es :=
        ENNReal.tsum_le_tsum fun i => enorm_dirDeriv_le_prod (hF.1 i) (by omega) A es Xs
    _ = (∏ k, ‖Xs k‖ₑ) * ∑' i, dirDerivSup (r i) A es := ENNReal.tsum_mul_left
    _ ≤ _ := by
        gcongr
        rw [hes]
        exact fam_pt_le hF hc hC hβ A (es 0) hj (Fin.tail es)

theorem fam_enorm_le {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    (A : Field ℤ (Lie N)) {j' : ℕ} (hj : j' < 6) (es : Fin (j' + 1) → Link ℤ)
    (Xs : Fin (j' + 1) → Lie N) (hXs : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' i, ‖dirDeriv (r i) A es Xs‖ₑ ≤
      ENNReal.ofReal (C * β ^ C * (1 + 2 * (1 + Real.log β ^ 2) / c)) := by
  refine (fam_enorm_le' hF hc hC hβ A hj es Xs).trans ?_
  calc (∏ i, ‖Xs i‖ₑ) * _ ≤ 1 * ENNReal.ofReal (C * β ^ C * (1 + 2 * (1 + Real.log β ^ 2) / c)) := by
        gcongr; exact prod_enorm_le_one Xs hXs
    _ = _ := one_mul _

theorem fam_summable {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (hc : 0 < c) (hC : 0 < C) (hβ : 0 < β)
    (A : Field ℤ (Lie N)) {j' : ℕ} (hj : j' < 6) (es : Fin (j' + 1) → Link ℤ)
    (Xs : Fin (j' + 1) → Lie N) :
    Summable fun i => |dirDeriv (r i) A es Xs| := by
  have h := fam_enorm_le' hF hc hC hβ A hj es Xs
  have hne : ∑' i, ‖dirDeriv (r i) A es Xs‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => enorm_ne_top)
      ENNReal.ofReal_ne_top) h
  have := tsum_enorm_ne_top_iff_summable_norm.1 hne
  simpa only [Real.norm_eq_abs] using this

theorem tsum_sub_enorm_le {ι : Type} {a b : ι → ℝ} (ha : Summable a) (hb : Summable b) :
    ‖(∑' i, a i) - ∑' i, b i‖ₑ ≤ ∑' i, ‖a i - b i‖ₑ := by
  rw [← ha.tsum_sub hb]
  exact enorm_tsum_le_tsum_enorm

variable {ε : ℝ} {K : Construction N ε}

/-! ## The terms of `S̄_{m+1}` -/

theorem sbar_scale (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) :
    0 ≤ F.βs m ^ (-(1 : ℝ) / 2) ∧ F.βs m ^ (-(1 : ℝ) / 2) ≤ 2 * F.βs (m + 1) ^ (-(1 : ℝ) / 2) := by
  have h3 : (3 : ℝ) ≤ F.βs (m + 1) := (F.adm (m + 1) hm1).three_le
  refine ⟨Real.rpow_nonneg (by linarith [YMFlow.Lib.OneStep.beta_succ_le F hm1]) _, ?_⟩
  have h := Real.rpow_le_rpow_of_nonpos (by linarith) (YMFlow.Lib.OneStep.beta_succ_le F hm1)
    (by norm_num : -(1 : ℝ) / 2 ≤ 0)
  have h0 : 0 ≤ F.βs (m + 1) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  linarith

theorem sbar_everyField {c C : ℝ}
    (h : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (s : ℝ), 0 ≤ s →
      s ≤ 2 * F.βs m ^ (-(1 : ℝ) / 2) → M2.EveryFieldFam c C (F.βs m) (F.sbarTerm m hm s))
    (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) :
    M2.EveryFieldFam c C (F.βs (m + 1)) (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2))) :=
  h F (m + 1) hm1 _ (sbar_scale F hm1).1 (sbar_scale F hm1).2

/-- The index of a term of `S̄_m` among the terms of the remainder. -/
def sbarToRem (F : Flow K) (m q : ℕ) : F.SbarIdx m → F.RemIdx m q
  | Sum.inl t => Sum.inl t
  | Sum.inr x => Sum.inr (Sum.inl x)

theorem sbarTerm_eq_remTerm (F : Flow K) {m : ℕ} (hm : F.Def m) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ}
    (W : Fin (q + 1) → LocalAction N c' Cj') (s : ℝ) (i : F.SbarIdx m) (A : Field ℤ (Lie N)) :
    F.sbarTerm m hm s i A =
      F.remTerm m hm q W (sbarToRem F m q i) ((F.βs m ^ ((1 : ℝ) / 2) * s) • A) := by
  have h3 : (3 : ℝ) ≤ F.βs m := (F.adm m hm).three_le
  have hs : F.βs m ^ (-(1 : ℝ) / 2) • ((F.βs m ^ ((1 : ℝ) / 2) * s) • A) = s • A := by
    rw [smul_smul, ← mul_assoc, ← Real.rpow_add (by linarith)]
    norm_num
  rcases i with t | ⟨⟨σ, X⟩, e₀, y⟩
  · simp only [Flow.sbarTerm, sbarToRem, Flow.remTerm, hs]
  · simp only [Flow.sbarTerm, sbarToRem, Flow.remTerm, hs]

theorem sbar_dep (hT : M2.Remainder.Terms N ε K) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ} (F : Flow K) {m : ℕ}
    (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') (s : ℝ) (i : F.SbarIdx m) :
    ∃ X : Finset (Link ℤ), DependsOn (F.sbarTerm m hm s i) (X : Set (Link ℤ)) := by
  obtain ⟨g, hg, -, hX, -, -⟩ := hT q c' Cj' F m hm W
  obtain ⟨X, hXd, -⟩ := hX (sbarToRem F m q i)
  refine ⟨X, fun A A' hAA => ?_⟩
  rw [sbarTerm_eq_remTerm F hm W s i A, sbarTerm_eq_remTerm F hm W s i A', hg, hg]
  refine hXd _ _ fun e he => ?_
  simp only [expField, Pi.smul_apply, hAA e he]

end YMFlow.M2.Proofs.Comparison
