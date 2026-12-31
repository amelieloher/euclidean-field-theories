module

public import YMFlow.M2.Proofs.Polynomials.MultiBound
public import YMFlow.M2.Proofs.Polynomials.RBound
public import YMFlow.Lib.Taylor.Taylor10

/-!
# Polynomials, helper: global bounds of the derivatives of `𝓡` on the torus

The covariance formula (GaussEquation PartCov) asks for M1 `InterpHyp` of `𝓡`. By x.remainder
(`Periodisation`) a derivative of `𝓡` at links of the torus is a sum over the lifts of the links `2, …, j`
of the derivatives of the terms on `ℤ⁴` at the periodic field; the terms which do not depend on the first
lift contribute `0`, and the others are summed in (e.everyfield) (`EveryFieldRem`, `R = 0`), which is at most
`Cβ^C` at every field. The derivatives along the basis directions then bound the operator norms
(`norm_iteratedFDeriv_le`), and the projection `zeroTree` has norm at most one.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- A derivative in unit directions is at most the supremum `dirDerivSup`. -/
theorem ofReal_abs_dirDeriv_le {R : Type} [CommRing R] [DecidableEq R] {j : ℕ} (f : Field R (Lie N) → ℝ)
    (A : Field R (Lie N)) (es : Fin j → Link R) (Xs : Fin j → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ENNReal.ofReal |dirDeriv f A es Xs| ≤ dirDerivSup f A es := by
  have h : ENNReal.ofReal |dirDeriv f A es Xs| = (‖dirDeriv f A es Xs‖₊ : ℝ≥0∞) := by
    rw [← Real.enorm_eq_ofReal_abs]; rfl
  rw [h]
  exact le_iSup₂_of_le (f := fun Xs (_ : ∀ i, ‖Xs i‖ ≤ 1) => (‖dirDeriv f A es Xs‖₊ : ℝ≥0∞)) Xs hX le_rfl

/-- **The sum over the lifts is at most the sum of (e.everyfield) with `R = 0`.** -/
theorem tsum_lifts_le {ι : Type} (r : ι → Field ℤ (Lie N) → ℝ) (hr : ∀ i, SmoothSlices 6 (r i))
    (A : Field ℤ (Lie N)) (e : Link ℤ) {L : ℕ+} {j' : ℕ} (hj : j' < 6)
    (es : Fin j' → Link (Torus L)) (Xs : Fin (j' + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    ∑' (fs : (i : Fin j') → {f : Link ℤ // projLink L f = es i}) (t : ι),
      ENNReal.ofReal |dirDeriv (r t) A (Fin.cons e (fun i => (fs i).1)) Xs| ≤
        everyFieldSumFam r A e 0 j' := by
  rw [ENNReal.tsum_comm]
  unfold everyFieldSumFam
  set P : ι → Prop := fun i => DependsOnLink (r i) e ∧ ∃ f, DependsOnLink (r i) f ∧ (0 : ℝ) ≤ (ldist e f : ℝ)
  set g : ι → ℝ≥0∞ := fun i => ∑' es' : Fin j' → Link ℤ,
    dirDerivSup (r i) A (Fin.cons e es' : Fin (j' + 1) → Link ℤ)
  refine le_of_le_of_eq (b := ∑' t, {i | P i}.indicator g t) (ENNReal.tsum_le_tsum fun t => ?_)
    (tsum_subtype {i | P i} g).symm
  by_cases hdep : DependsOnLink (r t) e
  · have hP : t ∈ {i | P i} := ⟨hdep, e, hdep, Nat.cast_nonneg _⟩
    rw [Set.indicator_of_mem hP]
    have hinj : Function.Injective
        (fun fs : (i : Fin j') → {f : Link ℤ // projLink L f = es i} => fun i => (fs i).1) :=
      fun a b h => funext fun i => Subtype.ext (congrFun h i)
    refine (ENNReal.tsum_le_tsum fun fs => ofReal_abs_dirDeriv_le (r t) A _ Xs hX).trans ?_
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun es' : Fin j' → Link ℤ => dirDerivSup (r t) A (Fin.cons e es' : Fin (j' + 1) → Link ℤ))
  · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun fs => ?_) bot_le
    rw [dirDeriv_cons_eq_zero A e _ Xs ((hr t (j' + 1) A _ Xs).of_le (by exact_mod_cast (by omega : j' + 1 ≤ 6)))
      hdep]
    simp

/-- **A derivative of `𝓡` of order `j' + 1 ≤ 6` in unit directions is at most `Cβ^C`**, with the constants
of (e.everyfield) for its terms. -/
theorem abs_dirDeriv_remainderR_le (hR : M2.Remainder.Stmt N ε K) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ}
    {c C : ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj')
    (hEF : EveryFieldFam c C (F.βs m) (F.remTerm m hm q W))
    (A : Field (Torus (F.side m)) (Lie N)) {j' : ℕ} (hj : j' < 6)
    (es : Fin (j' + 1) → Link (Torus (F.side m))) (Xs : Fin (j' + 1) → Lie N)
    (hX : ∀ i, ‖Xs i‖ ≤ 1) :
    |dirDeriv (remainderR F m hm W) A es Xs| ≤ max (C * F.βs m ^ C) 0 := by
  set e := liftLink (es 0)
  have hes : es = Fin.cons (projLink (F.side m) e) (Fin.tail es) := by
    rw [projLink_liftLink, Fin.cons_self_tail]
  have h := ((hR.2.2.2.2.2.2.2 q c' Cj' F m hm W A).2 j' hj e (Fin.tail es) Xs)
  dsimp only at h
  obtain ⟨hs1, hs2, heq⟩ := h
  rw [hes, heq]
  refine (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 ?_
  have hn : ∀ {α : Type} (f : α → ℝ), Summable (fun a => |f a|) →
      ENNReal.ofReal |∑' a, f a| ≤ ∑' a, ENNReal.ofReal |f a| := fun f hf => by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hf]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs])
  refine (hn _ hs2).trans ?_
  refine (ENNReal.tsum_le_tsum fun fs => hn _ (hs1 fs)).trans ?_
  refine (tsum_lifts_le _ hEF.1 _ e hj (Fin.tail es) Xs hX).trans ?_
  refine (hEF.2 _ e 0 le_rfl j' hj).trans (ENNReal.ofReal_le_ofReal ?_)
  simp

theorem norm_zeroTreeL_le (b : ℕ) (L : ℕ+) : ‖YMFlow.Lib.Taylor.ztCLM N b L‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [one_mul, YMFlow.Lib.Taylor.ztCLM_apply]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun e => ?_
    unfold zeroTree
    split_ifs
    · simp
    · exact norm_le_pi_norm A e

/-- **The first two derivatives of `𝓡` are bounded on the torus.** -/
theorem exists_norm_iteratedFDeriv_remainderR_le (hR : M2.Remainder.Stmt N ε K) {q : ℕ} {c' : ℝ}
    {Cj' : ℕ → ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') :
    ∃ M : ℝ, ∀ A, ∀ j' < 2, ‖iteratedFDeriv ℝ (j' + 1) (remainderR F m hm W) A‖ ≤ M := by
  obtain ⟨c, C, -, -, hC⟩ := hR.2.2.2.2.2.2.1 q c' Cj'
  set B := max (C * F.βs m ^ C) 0
  set k : ℝ := (Fintype.card (Link (Torus (F.side m)) × LieIdx N) : ℝ)
  have hRc : ContDiff ℝ 6 (remainderR F m hm W) :=
    YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hR.2.2.2.2.2.2.2 q c' Cj' F m hm W 0).1
  refine ⟨max (k * B) (k ^ 2 * B), fun A j' hj => ?_⟩
  have h := norm_iteratedFDeriv_le (j := j' + 1) (hRc.of_le (by exact_mod_cast (by omega : j' + 1 ≤ 6))) A
    (le_max_right _ _) fun es as => abs_dirDeriv_remainderR_le hR F m hm W (hC F m hm W) A (by omega) es _
      fun i => ((lieBasis N).orthonormal.1 (as i)).le
  interval_cases j'
  · exact h.trans (by rw [zero_add, pow_one]; exact le_max_left _ _)
  · exact h.trans (le_max_right _ _)

/-- **`𝓡` satisfies the hypothesis of the interpolation (M1 `InterpHyp`)**, as a function of the fine field
which does not depend on the coarse field: it is smooth and bounded with its first two derivatives. -/
theorem interpHyp_remainderR (hR : M2.Remainder.Stmt N ε K) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ}
    (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') :
    InterpHyp F m (fun A (_ : Field (Torus (F.side (m + 1))) (Lie N)) => remainderR F m hm W A) := by
  obtain ⟨M0, hM0⟩ := exists_abs_remainderR_le F m hm W
  obtain ⟨M1, hM1⟩ := exists_norm_iteratedFDeriv_remainderR_le hR F m hm W
  have hRc : ContDiff ℝ 6 (remainderR F m hm W) :=
    YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hR.2.2.2.2.2.2.2 q c' Cj' F m hm W 0).1
  set Z := YMFlow.Lib.Taylor.ztCLM N K.b (F.side m)
  have hfun : (fun A => remainderR F m hm W (zeroTree K.b A)) = remainderR F m hm W ∘ Z :=
    funext fun A => by simp [Z, YMFlow.Lib.Taylor.ztCLM_apply]
  have hcomp : ∀ A, ∀ j' < 2, ‖iteratedFDeriv ℝ (j' + 1) (remainderR F m hm W ∘ Z) A‖ ≤ M1 :=
    fun A j' hj => by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hRc A
      (by exact_mod_cast (by omega : j' + 1 ≤ 6))]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have h1 : ∏ _i : Fin (j' + 1), ‖Z‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg Z) fun _ _ => norm_zeroTreeL_le _ _
    calc _ ≤ ‖iteratedFDeriv ℝ (j' + 1) (remainderR F m hm W) (Z A)‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ M1 := by rw [mul_one]; exact hM1 _ j' hj
  intro B
  dsimp only
  rw [hfun]
  refine ⟨(hRc.comp Z.contDiff).of_le (by norm_num), max M0 M1, 0, fun A _ => ⟨?_, ?_, ?_⟩⟩
  · simpa using (hM0 A).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_one]
    simpa using (hcomp A 0 (by norm_num)).trans (le_max_right _ _)
  · simpa using (hcomp A 1 (by norm_num)).trans (le_max_right _ _)

end YMFlow.M2.Proofs.Polynomials
