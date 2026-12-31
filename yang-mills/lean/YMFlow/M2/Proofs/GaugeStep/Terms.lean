module

public import YMFlow.M2.Proofs.GaugeStep.Pair
public import YMFlow.M2.Proofs.GaugeStep.Chain
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Taylor.Taylor11

/-!
# Sums over the terms (l.gauge, helper)

* `hasSum_terms3`, `hasSum_terms2`, `hasSum_terms1`: the sum over the terms `q` of the derivatives of
  the charts at the restricted fields is the sum over the links of the derivative of `R`.
* `tsum_enorm_Mq3_le`: the double sum of the absolute values is bounded by a termwise row sum, over any
  set of terms outside of which the summands vanish.
* `sym3`, `sym2`: permutations of the arguments of the derivatives of a `C^3` function.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaugeStep

open YMFlow YMFlow.M2

variable {N : ℕ} {β : ℝ}

theorem sym3 {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] = iteratedFDeriv ℝ 3 f x ![v, w, u] := by
  have h := Lib.LatticeSym.iteratedFDeriv_comp_perm 3 f x hf (finRotate 3) ![u, v, w]
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem sym2 {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    iteratedFDeriv ℝ 2 f x ![u, v] = iteratedFDeriv ℝ 2 f x ![v, u] := by
  have h := Lib.LatticeSym.iteratedFDeriv_comp_perm 2 f x hf (Equiv.swap 0 1) ![u, v]
  rw [← h]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem termRowSum_mono (R : WeaklyLocal N β) (T : Set (Pt ℤ × Finset (Link ℤ))) (l' : ℕ)
    (A : Field ℤ (Lie N)) (e : Link ℤ) {D D' : ℝ} (h : D ≤ D') :
    termRowSum R T l' A e D ≤ termRowSum R T l' A e D' := by
  unfold termRowSum
  refine ENNReal.tsum_le_tsum fun es => ?_
  gcongr
  have := (tupleDiam (Fin.cons e es : Fin (l' + 1) → Link ℤ)).cast_nonneg (α := ℝ)
  linarith

section Terms

variable {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
include hc hN

theorem enorm_Mq_apply_le (q : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3)
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    ‖Mq R q A es Xs‖ₑ ≤ dirDerivSup (R.term q) A es * ∏ i, ‖Xs i‖ₑ := by
  rw [← dirDeriv_eq_Mq hc hN R q A hk es Xs]
  exact enorm_dirDeriv_le_mul hc hN R q A hk es Xs

theorem deriv_eq_tsum (A : Field ℤ (Lie N)) {k : ℕ} (hk : k ≤ 3) (es : Fin k → Link ℤ)
    (Xs : Fin k → Lie N) : R.deriv A es Xs = ∑' q, Mq R q A es Xs := by
  unfold WeaklyLocal.deriv
  exact tsum_congr fun q => dirDeriv_eq_Mq hc hN R q A hk es Xs

/-- The termwise bound of order three over a set of terms. -/
theorem tsum_enorm_Mq3_le (T : Set (Pt ℤ × Finset (Link ℤ))) (A : Field ℤ (Lie N)) (e : Link ℤ)
    (X : Lie N) (Y Z : Field ℤ (Lie N)) {KY KZ a b : ℝ} (hKY : 0 ≤ KY) (hKZ : 0 ≤ KZ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hY : ∀ f, ‖Y f‖ ≤ KY * (1 + (ldist e f : ℝ)) ^ a)
    (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b)
    (hT : ∀ q (p : Link ℤ × Link ℤ), q ∉ T → Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2] = 0) :
    ∑' p : Link ℤ × Link ℤ, ∑' q, ‖Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2]‖ₑ ≤
      ENNReal.ofReal (‖X‖ * KY * KZ) * termRowSum R T 2 A e (a + b) := by
  have hrow : termRowSum R T 2 A e (a + b) = ∑' p : Link ℤ × Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (![e, p.1, p.2] : Fin 3 → Link ℤ) : ℝ)) ^ (a + b)) *
        ∑' t : T, dirDerivSup (R.term t) A ![e, p.1, p.2] := by
    unfold termRowSum
    exact tsum_fin2 (fun es => ENNReal.ofReal ((1 + (tupleDiam es : ℝ)) ^ (a + b)) *
      ∑' t : T, dirDerivSup (R.term t) A es) e
  rw [hrow, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [tsum_subtype T (fun t => dirDerivSup (R.term t) A ![e, p.1, p.2]), ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  by_cases hq : q ∈ T
  · rw [Set.indicator_of_mem hq]
    refine (enorm_Mq_apply_le hc hN R q A (by norm_num) _ _).trans ?_
    calc dirDerivSup (R.term q) A ![e, p.1, p.2] * ∏ i, ‖(![X, Y p.1, Z p.2] : Fin 3 → Lie N) i‖ₑ
        ≤ dirDerivSup (R.term q) A ![e, p.1, p.2] * (ENNReal.ofReal (‖X‖ * KY * KZ) *
          ENNReal.ofReal ((1 + (tupleDiam (![e, p.1, p.2] : Fin 3 → Link ℤ) : ℝ)) ^ (a + b))) := by
          gcongr
          exact prod_weight3 e p.1 p.2 X Y Z hKY hKZ ha hb hY hZ
      _ = _ := by ring
  · rw [hT q p hq, enorm_zero]
    exact zero_le

/-- The termwise bound of order two. -/
theorem tsum_enorm_Mq2_le (A : Field ℤ (Lie N)) (e : Link ℤ) (X : Lie N) (Z : Field ℤ (Lie N))
    {KZ b : ℝ} (hKZ : 0 ≤ KZ) (hb : 0 ≤ b) (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b) :
    ∑' p : Link ℤ, ∑' q, ‖Mq R q A ![e, p] ![X, Z p]‖ₑ ≤
      ENNReal.ofReal (‖X‖ * KZ) * termRowSum R Set.univ 1 A e b := by
  have hrow : termRowSum R Set.univ 1 A e b = ∑' p : Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (![e, p] : Fin 2 → Link ℤ) : ℝ)) ^ b) *
        ∑' t : (Set.univ : Set (Pt ℤ × Finset (Link ℤ))), dirDerivSup (R.term t) A ![e, p] := by
    unfold termRowSum
    exact tsum_fin1 (fun es => ENNReal.ofReal ((1 + (tupleDiam es : ℝ)) ^ b) *
      ∑' t : (Set.univ : Set (Pt ℤ × Finset (Link ℤ))), dirDerivSup (R.term t) A es) e
  rw [hrow, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [tsum_univ (f := fun t => dirDerivSup (R.term t) A ![e, p]), ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  refine (enorm_Mq_apply_le hc hN R q A (by norm_num) _ _).trans ?_
  calc dirDerivSup (R.term q) A ![e, p] * ∏ i, ‖(![X, Z p] : Fin 2 → Lie N) i‖ₑ
      ≤ dirDerivSup (R.term q) A ![e, p] * (ENNReal.ofReal (‖X‖ * KZ) *
        ENNReal.ofReal ((1 + (tupleDiam (![e, p] : Fin 2 → Link ℤ) : ℝ)) ^ b)) := by
        gcongr
        exact prod_weight2 e p X Z hKZ hb hZ
    _ = _ := by ring

/-- **Fubini of order three.** -/
theorem hasSum_terms3 (A : Field ℤ (Lie N)) (e : Link ℤ) (X : Lie N) (Y Z : Field ℤ (Lie N))
    {KY KZ a b : ℝ} (hKY : 0 ≤ KY) (hKZ : 0 ≤ KZ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : ∀ f, ‖Y f‖ ≤ KY * (1 + (ldist e f : ℝ)) ^ a) (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b)
    (hfin : termRowSum R Set.univ 2 A e (a + b) ≠ ⊤) :
    HasSum (fun q => iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
        ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Y, Lib.Misc.rT (Lib.Misc.supp q) Z])
      (∑' p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, Z p.2]) := by
  have hb' := tsum_enorm_Mq3_le hc hN R Set.univ A e X Y Z hKY hKZ ha hb hY hZ
    (fun q _ hq => absurd (Set.mem_univ q) hq)
  have hne : ∑' p : Link ℤ × Link ℤ, ∑' q, ‖Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2]‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb'
  obtain ⟨hs, heq⟩ := fubini_enorm (fun q (p : Link ℤ × Link ℤ) =>
    Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2]) hne
  have hd : ∀ p : Link ℤ × Link ℤ, R.deriv A ![e, p.1, p.2] ![X, Y p.1, Z p.2] =
      ∑' q, Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2] :=
    fun p => deriv_eq_tsum hc hN R A (by norm_num) _ _
  have hv : (fun q => iteratedFDeriv ℝ 3 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0
      ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Y, Lib.Misc.rT (Lib.Misc.supp q) Z]) =
      fun q => ∑' p : Link ℤ × Link ℤ, Mq R q A ![e, p.1, p.2] ![X, Y p.1, Z p.2] :=
    funext fun q => (hasSum_Mq3 R q A e X Y Z).tsum_eq.symm
  rw [tsum_congr hd, heq, hv]
  exact hs.hasSum

/-- **Fubini of order two.** -/
theorem hasSum_terms2 (A : Field ℤ (Lie N)) (e : Link ℤ) (X : Lie N) (Z : Field ℤ (Lie N))
    {KZ b : ℝ} (hKZ : 0 ≤ KZ) (hb : 0 ≤ b) (hZ : ∀ f, ‖Z f‖ ≤ KZ * (1 + (ldist e f : ℝ)) ^ b)
    (hfin : termRowSum R Set.univ 1 A e b ≠ ⊤) :
    HasSum (fun q => iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Z])
      (∑' p : Link ℤ, R.deriv A ![e, p] ![X, Z p]) := by
  have hb' := tsum_enorm_Mq2_le hc hN R A e X Z hKZ hb hZ
  have hne : ∑' p : Link ℤ, ∑' q, ‖Mq R q A ![e, p] ![X, Z p]‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb'
  obtain ⟨hs, heq⟩ := fubini_enorm (fun q (p : Link ℤ) => Mq R q A ![e, p] ![X, Z p]) hne
  have hd : ∀ p : Link ℤ, R.deriv A ![e, p] ![X, Z p] = ∑' q, Mq R q A ![e, p] ![X, Z p] :=
    fun p => deriv_eq_tsum hc hN R A (by norm_num) _ _
  have hv : (fun q => iteratedFDeriv ℝ 2 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X, Lib.Misc.rT (Lib.Misc.supp q) Z]) =
      fun q => ∑' p : Link ℤ, Mq R q A ![e, p] ![X, Z p] :=
    funext fun q => (hasSum_Mq2 R q A e X Z).tsum_eq.symm
  rw [tsum_congr hd, heq, hv]
  exact hs.hasSum

/-- **The sum of order one.** -/
theorem hasSum_terms1 (A : Field ℤ (Lie N)) (e : Link ℤ) (X : Lie N) {D : ℝ} (hD : 0 ≤ D)
    (hfin : termRowSum R Set.univ 0 A e D ≠ ⊤) :
    HasSum (fun q => iteratedFDeriv ℝ 1 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X])
      (R.deriv A ![e] ![X]) := by
  have hf : ∑' q, dirDerivSup (R.term q) A ![e] ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (tsum_dirDerivSup_le R 0 A ![e] hD)
  have hs := summable_dirDeriv' hc hN R A (by norm_num) ![e] hf ![X]
  unfold WeaklyLocal.deriv
  have hv : (fun q => iteratedFDeriv ℝ 1 (Lib.Taylor.Gt R q (Lib.Misc.supp q) A) 0 ![atL (Lib.Misc.supp q) e X]) =
      fun q => dirDeriv (R.term q) A ![e] ![X] :=
    funext fun q => by rw [dirDeriv_eq_Mq hc hN R q A (by norm_num), Mq_apply1]
  rw [hv]
  exact hs.hasSum

end Terms

end YMFlow.M2.Proofs.GaugeStep
