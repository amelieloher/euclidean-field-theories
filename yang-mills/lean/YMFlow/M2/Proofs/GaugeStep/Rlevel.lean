module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Proofs.GaugeStep.Log
public import YMFlow.Paper.Defs.Contraction
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor38
import YMFlow.Lib.Torus.Torus03

/-!
# The derivatives of a weakly local action as multilinear maps (l.gauge, helper)

* `Mq R q A es`: the derivative of the term `q` at `A` at the links `es` as a continuous multilinear map
  (`dirDeriv_eq_Mq`); its norm is at most `dirDerivSup` (`enorm_Mq_le`).
* Where `Σ_q dirDerivSup < ∞` (Localisation.Bound), `R.deriv A es = Σ_q Mq` (`deriv_eq_Mtot`).
* `enorm_cml_le`: `|M(v)| ≤ dim^k · coordDerivMax M · Π|v_i|` (basis expansion; `sum_basis_eval` copied
  from M2 `Vertices/TorusEval.lean`).
* `pair3`, `pair2`, `pair1`: the pairing of a row of coefficients with fields of polynomial growth.
* `fubini_enorm`: interchange of two absolutely convergent sums.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Sums of reals controlled in `ℝ≥0∞` -/

theorem real_of_enorm_tsum {ι : Type} {f : ι → ℝ} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∑' i, ‖f i‖ₑ ≤ B) : Summable f ∧ |∑' i, f i| ≤ B.toReal := by
  have h1 : ∑' i, ((‖f i‖₊ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top hB h
  have hs : Summable f := Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 h1)
  refine ⟨hs, ?_⟩
  have h2 : ‖∑' i, f i‖ₑ ≤ B := enorm_tsum_le_tsum_enorm.trans h
  rw [Real.enorm_eq_ofReal_abs] at h2
  exact (ENNReal.ofReal_le_iff_le_toReal hB).1 h2

/-- Interchange of two sums which converge absolutely. -/
theorem fubini_enorm {β γ : Type} (f : β → γ → ℝ) (h : ∑' c, ∑' b, ‖f b c‖ₑ ≠ ⊤) :
    (Summable fun b => ∑' c, f b c) ∧ ∑' c, ∑' b, f b c = ∑' b, ∑' c, f b c := by
  have h1 : ∑' bc : β × γ, ((‖Function.uncurry f bc‖₊ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := by
    have e : ∑' bc : β × γ, ((‖Function.uncurry f bc‖₊ : ℝ≥0) : ℝ≥0∞) = ∑' c, ∑' b, ‖f b c‖ₑ := by
      rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
      rfl
    rw [e]
    exact h
  have hs : Summable (Function.uncurry f) :=
    Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 h1)
  exact ⟨hs.prod, hs.tsum_comm⟩

/-! ## The coefficient bound -/

/-- The dimension of the Lie algebra as a real number. -/
abbrev dimL (N : ℕ) : ℝ := (Module.finrank ℝ (Lie N) : ℝ)

theorem enorm_cml_le {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Lie N) ℝ)
    (v : Fin k → Lie N) :
    ‖M v‖ₑ ≤ ENNReal.ofReal (dimL N ^ k) * coordDerivMax (fun Xs => M Xs) * ∏ i, ‖v i‖ₑ := by
  rw [← Lib.Torus.sum_basis_eval M v]
  refine (enorm_sum_le _ _).trans ?_
  have hterm : ∀ α : Fin k → LieIdx N,
      ‖M (fun i => lieBasis N (α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (v i)‖ₑ ≤
        coordDerivMax (fun Xs => M Xs) * ∏ i, ‖v i‖ₑ := by
    intro α
    rw [enorm_mul]
    refine mul_le_mul' ?_ ?_
    · unfold coordDerivMax
      exact le_iSup (fun as : Fin k → LieIdx N => (‖M fun i => lieBasis N (as i)‖₊ : ℝ≥0∞)) α
    · rw [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
      refine Finset.prod_le_prod' fun i _ => ?_
      rw [← enorm_eq_nnnorm, Real.enorm_eq_ofReal_abs, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have := abs_real_inner_le_norm (lieBasis N (α i)) (v i)
      rwa [Lib.SUChart.norm_lieBasis, one_mul] at this
  refine (Finset.sum_le_sum fun α _ => hterm α).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, mul_assoc]
  refine le_of_eq ?_
  congr 1
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  simp only [Fintype.card_fin, Nat.cast_pow]

/-! ## The derivatives of the terms as multilinear maps -/

variable {β : ℝ}

/-- The linear map `X ↦ (X at f)` restricted to the links of `S`. -/
@[expose] def atL (S : Finset (Link ℤ)) (f : Link ℤ) : Lie N →L[ℝ] (S → Lie N) :=
  ContinuousLinearMap.pi fun g => if (g : Link ℤ) = f then ContinuousLinearMap.id ℝ (Lie N) else 0

theorem atL_apply (S : Finset (Link ℤ)) (f : Link ℤ) (X : Lie N) : atL S f X = Lib.Misc.rT S (atLink f X) := by
  funext g
  simp only [atL, ContinuousLinearMap.pi_apply, Lib.Misc.rT, atLink, Pi.single_apply]
  split_ifs <;> rfl

/-- The derivative of the term `q` at `A` at the links `es`, a continuous multilinear map. -/
@[expose] def Mq (R : WeaklyLocal N β) (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) {k : ℕ}
    (es : Fin k → Link ℤ) : ContinuousMultilinearMap ℝ (fun _ : Fin k => Lie N) ℝ :=
  (iteratedFDeriv ℝ k (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0).compContinuousLinearMap fun i => atL (Lib.Misc.supp q) (es i)

section Terms

variable {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
include hc hN

theorem dirDeriv_eq_Mq (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3)
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    dirDeriv (R.term q) A es Xs = Mq R q A es Xs := by
  rw [Lib.Taylor.dirDeriv_eq_Orbit hc hN R q (subset_refl _) A hk es Xs]
  simp only [Mq, ContinuousMultilinearMap.compContinuousLinearMap_apply, atL_apply]

omit hc hN in
theorem enorm_dirDeriv_le' {k : ℕ} (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ‖dirDeriv (R.term q) A es Xs‖ₑ ≤ dirDerivSup (R.term q) A es :=
  le_iSup₂ (f := fun (Xs : Fin k → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1) =>
    (‖dirDeriv (R.term q) A es Xs‖₊ : ℝ≥0∞)) Xs hX

theorem enorm_Mq_le (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3)
    (es : Fin k → Link ℤ) : ‖Mq R q A es‖ₑ ≤ dirDerivSup (R.term q) A es := by
  by_cases htop : dirDerivSup (R.term q) A es = ⊤
  · rw [htop]
    exact le_top
  have hb : ‖Mq R q A es‖ ≤ (dirDerivSup (R.term q) A es).toReal := by
    refine (Mq R q A es).opNorm_le_bound ENNReal.toReal_nonneg fun m => ?_
    by_cases hz : ∃ l, m l = 0
    · obtain ⟨l, hl⟩ := hz
      rw [(Mq R q A es).map_coord_zero l hl, norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    push Not at hz
    have hc' : ∀ l, ‖m l‖ ≠ 0 := fun l => norm_ne_zero_iff.mpr (hz l)
    set m' : Fin k → Lie N := fun l => (‖m l‖)⁻¹ • m l with hm'
    have hn : ∀ l, ‖m' l‖ ≤ 1 := fun l => by
      simp [hm', norm_smul, inv_mul_cancel₀ (hc' l)]
    have hmm : m = fun l => ‖m l‖ • m' l := by
      funext l
      simp [hm', smul_smul, mul_inv_cancel₀ (hc' l)]
    have e : Mq R q A es m = (∏ l, ‖m l‖) • Mq R q A es m' := by
      conv_lhs => rw [hmm]
      exact (Mq R q A es).map_smul_univ _ _
    have h1 : |Mq R q A es m'| ≤ (dirDerivSup (R.term q) A es).toReal := by
      rw [← dirDeriv_eq_Mq hc hN R q A hk es m']
      have := enorm_dirDeriv_le' R q A es m' hn
      rw [Real.enorm_eq_ofReal_abs] at this
      exact (ENNReal.ofReal_le_iff_le_toReal htop).1 this
    rw [e, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
    simp only [abs_norm]
    exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal hb

/-- `|D^k𝔯_q(A)[X_1, …, X_k]| ≤ |D^k𝔯_q(A)| ∏|X_i|`. -/
theorem enorm_dirDeriv_le_mul (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3)
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    ‖dirDeriv (R.term q) A es Xs‖ₑ ≤ dirDerivSup (R.term q) A es * ∏ i, ‖Xs i‖ₑ := by
  rw [dirDeriv_eq_Mq hc hN R q A hk es Xs]
  have h := (Mq R q A es).le_opNNNorm Xs
  have h' : ‖Mq R q A es Xs‖ₑ ≤ ‖Mq R q A es‖ₑ * ∏ i, ‖Xs i‖ₑ := by
    simp only [enorm_eq_nnnorm]
    rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 h
  exact h'.trans (mul_le_mul_left (enorm_Mq_le hc hN R q A hk es) _)

theorem summable_Mq (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3) (es : Fin k → Link ℤ)
    (hfin : ∑' q, dirDerivSup (R.term q) A es ≠ ⊤) : Summable fun q => Mq R q A es := by
  have h1 : ∑' q, ((‖Mq R q A es‖₊ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun q => enorm_Mq_le hc hN R q A hk es)
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 h1)

/-- `R.deriv A es = Σ_q Mq` as a function of the directions. -/
theorem deriv_eq_tsum_Mq (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3) (es : Fin k → Link ℤ)
    (hfin : ∑' q, dirDerivSup (R.term q) A es ≠ ⊤) (Xs : Fin k → Lie N) :
    R.deriv A es Xs = (∑' q, Mq R q A es) Xs := by
  unfold WeaklyLocal.deriv
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Lie N) ℝ Xs).map_tsum
    (summable_Mq hc hN R A hk es hfin)
  simp only [ContinuousMultilinearMap.apply_apply] at h
  rw [h]
  exact tsum_congr fun q => dirDeriv_eq_Mq hc hN R q A hk es Xs

/-- The derivatives of `R` at given links are multilinear where the sizes of the terms are summable. -/
theorem deriv_cml (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3) (es : Fin k → Link ℤ)
    (hfin : ∑' q, dirDerivSup (R.term q) A es ≠ ⊤) :
    ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Lie N) ℝ, ∀ Xs, R.deriv A es Xs = M Xs :=
  ⟨_, deriv_eq_tsum_Mq hc hN R A hk es hfin⟩

theorem summable_dirDeriv' (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3) (es : Fin k → Link ℤ)
    (hfin : ∑' q, dirDerivSup (R.term q) A es ≠ ⊤) (Xs : Fin k → Lie N) :
    Summable fun q => dirDeriv (R.term q) A es Xs := by
  have h := (summable_Mq hc hN R A hk es hfin).mapL
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Lie N) ℝ Xs)
  refine h.congr fun q => ?_
  simp only [ContinuousMultilinearMap.apply_apply]
  exact (dirDeriv_eq_Mq hc hN R q A hk es Xs).symm

end Terms

/-! ## The termwise sizes and the termwise row sums -/

theorem one_le_weight {l : ℕ} (es : Fin l → Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    1 ≤ ENNReal.ofReal ((1 + (tupleDiam es : ℝ)) ^ D) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by have := (tupleDiam es).cast_nonneg (α := ℝ); linarith) hD)

theorem tsum_dirDerivSup_le (R : WeaklyLocal N β) (l' : ℕ) (A : Field ℤ (Lie N))
    (es : Fin (l' + 1) → Link ℤ) {D : ℝ} (hD : 0 ≤ D) :
    ∑' t, dirDerivSup (R.term t) A es ≤ termRowSum R Set.univ l' A (es 0) D := by
  unfold termRowSum
  refine le_trans ?_ (ENNReal.le_tsum (Fin.tail es))
  rw [Fin.cons_self_tail, tsum_univ (f := fun t => dirDerivSup (R.term t) A es)]
  calc ∑' t, dirDerivSup (R.term t) A es = 1 * ∑' t, dirDerivSup (R.term t) A es := (one_mul _).symm
    _ ≤ _ := by
      gcongr
      have := one_le_weight (Fin.cons (es 0) (Fin.tail es) : Fin (l' + 1) → Link ℤ) hD
      rwa [Fin.cons_self_tail] at this

end YMFlow.M2.Proofs.GaugeStep
