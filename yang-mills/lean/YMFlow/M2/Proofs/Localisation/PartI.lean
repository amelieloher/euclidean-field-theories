module

public import YMFlow.M2.Proofs.Localisation.Sums
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Taylor.Taylor04

/-!
# l.localisation, part (i) (10:85, proof 10:94-98)

`Bound` (the main estimate with `R₀ = 0`), `Far` (with `R₀ = (log β)⁴`) and `Local` (the near terms have
the same derivatives at `A` and `A'`).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Localisation

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## `log 3` -/

theorem log_ge {β : ℝ} (hβ : 3 ≤ β) : 1 + 1 / 40 ≤ Real.log β :=
  Lib.Misc.log_three_gt.le.trans (Real.log_le_log (by norm_num) hβ)

/-! ## The constants of part (i) -/

/-- The constant of `Bound`. -/
def CB (c C₀ D : ℝ) : ℝ := max 1 (max (Pc c C₀ D) (kc C₀ D))

/-- The constant of `Far`. -/
def CF (c C₀ D w : ℝ) : ℝ := Pc c C₀ D * Real.exp (2 * (kc C₀ D + w) ^ 2 / c)

theorem one_le_CB (c C₀ D : ℝ) : 1 ≤ CB c C₀ D := le_max_left _ _

theorem CF_nonneg {c C₀ : ℝ} (hc : 0 < c) (hC : 0 < C₀) (D w : ℝ) : 0 ≤ CF c C₀ D w :=
  mul_nonneg (Pc_nonneg hc hC D) (Real.exp_pos _).le

variable {β : ℝ} (R : WeaklyLocal N β)

/-- `Bound` for one weakly local action. -/
theorem termRowSum_univ_le {c C₀ : ℝ} (hc : 0 < c) (hC : 0 < C₀) (hdec : HasDecayOf R.a β c C₀)
    (hβ : 1 ≤ β) {l' : ℕ} (hl : l' < 3) (A : Field ℤ (Lie N)) (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    termRowSum R Set.univ l' A e D ≤ ENNReal.ofReal (CB c C₀ D * β ^ CB c C₀ D) := by
  refine (termRowSum_main R hc hC hdec hβ Set.univ hl A e hD 0
    fun t _ he => ⟨e, he, Nat.cast_nonneg _⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  have hβ0 : 0 < β := by linarith
  exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
    (Real.rpow_le_rpow_of_exponent_le hβ ((le_max_right _ _).trans (le_max_right _ _)))
    (Real.rpow_nonneg hβ0.le _) (by linarith [one_le_CB c C₀ D])

theorem wlRowNorm_le_CB {c C₀ : ℝ} (hc : 0 < c) (hC : 0 < C₀) (hdec : HasDecayOf R.a β c C₀)
    (hβ : 1 ≤ β) {l' : ℕ} (hl : l' < 3) (A : Field ℤ (Lie N)) (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    wlRowNorm R l' A e D ≤ ENNReal.ofReal (CB c C₀ D * β ^ CB c C₀ D) :=
  (Lib.Taylor.wlRowNorm_le_termRowSum R l' A e D).trans (termRowSum_univ_le R hc hC hdec hβ hl A e hD)

/-- The exponential factor of the far terms. -/
theorem far_exp_le {c β k w : ℝ} (hc : 0 < c) (hβ : 3 ≤ β) :
    β ^ k * Real.exp (-(c / (1 + Real.log β ^ 2) * Real.log β ^ 4 / 4)) ≤
      Real.exp (2 * (k + w) ^ 2 / c) * β ^ (-w) := by
  set L := Real.log β
  have hL := Lib.Gaussian.one_le_log hβ
  have hβ0 : 0 < β := by linarith
  have hΛ : 0 < 1 + L ^ 2 := by positivity
  have h1 : c * L ^ 2 / 8 ≤ c / (1 + L ^ 2) * L ^ 4 / 4 := by
    rw [div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity)]
    have : L ^ 2 * (1 + L ^ 2) ≤ 2 * L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 1), sq_nonneg L]
    nlinarith
  have h2 : (k + w) * L - c * L ^ 2 / 8 ≤ 2 * (k + w) ^ 2 / c := by
    have : 2 * (k + w) ^ 2 / c - ((k + w) * L - c * L ^ 2 / 8) = 2 / c * (c * L / 4 - (k + w)) ^ 2 := by
      field_simp; ring
    have : 0 ≤ 2 / c * (c * L / 4 - (k + w)) ^ 2 := by positivity
    linarith
  rw [Real.rpow_def_of_pos hβ0, Real.rpow_def_of_pos hβ0, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  linarith

/-- `Far` for one weakly local action. -/
theorem termRowSum_far_le {c C₀ : ℝ} (hc : 0 < c) (hC : 0 < C₀) (hdec : HasDecayOf R.a β c C₀)
    (hβ : 3 ≤ β) {l' : ℕ} (hl : l' < 3) (A : Field ℤ (Lie N)) (e : Link ℤ) {D : ℝ} (hD : 0 ≤ D)
    (w : ℝ) : termRowSum R (farTerms β e) l' A e D ≤ ENNReal.ofReal (CF c C₀ D w * β ^ (-w)) := by
  have hS : ∀ t ∈ farTerms β e, e ∈ Lib.Misc.supp t → ∃ f ∈ Lib.Misc.supp t, Real.log β ^ 4 ≤ (ldist e f : ℝ) := by
    intro t ht _
    simp only [farTerms, Set.mem_setOf_eq, Set.not_subset] at ht
    obtain ⟨f, hf, hfn⟩ := ht
    exact ⟨f, hf, le_of_lt (not_le.1 hfn)⟩
  refine (termRowSum_main R hc hC hdec (by linarith) _ hl A e hD _ hS).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have := far_exp_le (k := kc C₀ D) (w := w) hc hβ
  have hP := Pc_nonneg hc hC D
  unfold CF
  calc Pc c C₀ D * β ^ kc C₀ D * Real.exp (-(c / (1 + Real.log β ^ 2) * Real.log β ^ 4 / 4)) =
      Pc c C₀ D * (β ^ kc C₀ D * Real.exp (-(c / (1 + Real.log β ^ 2) * Real.log β ^ 4 / 4))) := by
        ring
    _ ≤ Pc c C₀ D * (Real.exp (2 * (kc C₀ D + w) ^ 2 / c) * β ^ (-w)) := by gcongr
    _ = _ := by ring

/-- The sum over the terms of the sizes at one tuple is at most the row sum. -/
theorem tsum_dirDerivSup_le {l' : ℕ} (A : Field ℤ (Lie N)) (e : Link ℤ) (es : Fin l' → Link ℤ)
    {D : ℝ} (hD : 0 ≤ D) :
    ∑' t, dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ) ≤
      termRowSum R Set.univ l' A e D := by
  unfold termRowSum
  refine le_trans ?_ (ENNReal.le_tsum es)
  rw [tsum_univ (f := fun t => dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ))]
  have h1 : 1 ≤ ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by
      have := Nat.cast_nonneg (α := ℝ) (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ))
      linarith) hD)
  calc _ = 1 * ∑' t, dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ) := (one_mul _).symm
    _ ≤ _ := by gcongr

/-- `Local` for one weakly local action. -/
theorem coefRowNorm_sub_le {c C₀ : ℝ} (hc : 0 < c) (hC : 0 < C₀) (hdec : HasDecayOf R.a β c C₀)
    (hβ : 3 ≤ β) {l' : ℕ} (hl : l' < 3) {A A' : Field ℤ (Lie N)} (e : Link ℤ)
    (hA : ∀ f ∈ nearLinks β e, A f = A' f) {D : ℝ} (hD : 0 ≤ D) (w : ℝ) :
    coefRowNorm (l' := l') (fun es Xs => R.deriv A es Xs - R.deriv A' es Xs) e D ≤
      ENNReal.ofReal (2 * CF c C₀ D w * β ^ (-w)) := by
  have hβ1 : 1 ≤ β := by linarith
  have hfin : ∀ (B : Field ℤ (Lie N)) (es : Fin l' → Link ℤ),
      ∑' t, dirDerivSup (R.term t) B (Fin.cons e es : Fin (l' + 1) → Link ℤ) ≠ ∞ := fun B es =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((tsum_dirDerivSup_le R B e es hD).trans (termRowSum_univ_le R hc hC hdec hβ1 hl B e hD))
  have hpt : ∀ es : Fin l' → Link ℤ,
      coordDerivMax (fun Xs => R.deriv A (Fin.cons e es : Fin (l' + 1) → Link ℤ) Xs -
        R.deriv A' (Fin.cons e es : Fin (l' + 1) → Link ℤ) Xs) ≤
      (∑' t : farTerms β e, dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ)) +
        ∑' t : farTerms β e, dirDerivSup (R.term t) A' (Fin.cons e es : Fin (l' + 1) → Link ℤ) := by
    intro es
    refine iSup_le fun as => ?_
    have hX : ∀ i, ‖(fun i => lieBasis N (as i)) i‖ ≤ 1 := fun i => (Lib.SUChart.norm_lieBasis (as i)).le
    exact Lib.Taylor.enorm_deriv_sub_le R e hA _ _ (Lib.Taylor.summable_dirDeriv R A _ _ hX (hfin A es))
      (Lib.Taylor.summable_dirDeriv R A' _ _ hX (hfin A' es)) hX
  unfold coefRowNorm
  calc _ ≤ ∑' es : Fin l' → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ) : ℝ)) ^ D) *
        ((∑' t : farTerms β e, dirDerivSup (R.term t) A (Fin.cons e es : Fin (l' + 1) → Link ℤ)) +
          ∑' t : farTerms β e, dirDerivSup (R.term t) A' (Fin.cons e es : Fin (l' + 1) → Link ℤ)) :=
        ENNReal.tsum_le_tsum fun es => by gcongr; exact hpt es
    _ = termRowSum R (farTerms β e) l' A e D + termRowSum R (farTerms β e) l' A' e D := by
        unfold termRowSum
        simp_rw [mul_add]
        exact ENNReal.tsum_add
    _ ≤ ENNReal.ofReal (CF c C₀ D w * β ^ (-w)) + ENNReal.ofReal (CF c C₀ D w * β ^ (-w)) :=
        add_le_add (termRowSum_far_le R hc hC hdec hβ hl A e hD w)
          (termRowSum_far_le R hc hC hdec hβ hl A' e hD w)
    _ = _ := by
        have : 0 ≤ CF c C₀ D w * β ^ (-w) :=
          mul_nonneg (CF_nonneg hc hC D w) (Real.rpow_nonneg (by linarith) _)
        rw [← ENNReal.ofReal_add this this]; congr 1; ring

/-! ## The clauses of part (i) -/

variable {ε : ℝ} {K : Construction N ε}

theorem bound : Localisation.Bound N ε K := by
  intro u cdec Cdec C2 C3 D hD
  refine ⟨CB cdec Cdec D, fun Dt m hm l' hl A e => ?_⟩
  have hβ : 1 ≤ Dt.βs m := by linarith [Dt.hyp.three_le m hm]
  have h := termRowSum_univ_le (Dt.R m) Dt.hyp.cdec_pos Dt.hyp.Cdec_pos (Dt.hyp.decay m hm) hβ hl A e
    (by linarith : (0 : ℝ) ≤ D)
  exact ⟨(Lib.Taylor.wlRowNorm_le_termRowSum _ l' A e D).trans h, h⟩

theorem far : Localisation.Far N ε K := by
  intro u cdec Cdec C2 C3 D hD w _
  exact ⟨CF cdec Cdec D w, fun Dt m hm l' hl A e =>
    termRowSum_far_le (Dt.R m) Dt.hyp.cdec_pos Dt.hyp.Cdec_pos (Dt.hyp.decay m hm)
      (Dt.hyp.three_le m hm) hl A e (by linarith) w⟩

theorem local_ : Localisation.Local N ε K := by
  intro u cdec Cdec C2 C3 D hD w _
  exact ⟨2 * CF cdec Cdec D w, fun Dt m hm l' hl A A' e hA =>
    coefRowNorm_sub_le (Dt.R m) Dt.hyp.cdec_pos Dt.hyp.Cdec_pos (Dt.hyp.decay m hm)
      (Dt.hyp.three_le m hm) hl e hA (by linarith) w⟩

end YMFlow.M2.Proofs.Localisation
