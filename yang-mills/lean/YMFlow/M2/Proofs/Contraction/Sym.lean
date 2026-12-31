module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.LatticeSym.LatticeSym02
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Taylor.Taylor13
import YMFlow.Lib.Taylor.Taylor16

/-!
# t.contraction: the derivatives of `𝓡` are symmetric and multilinear (10:23)

`R.deriv A es Xs` is the sum of the derivatives of the terms, each the iterated derivative of a `C³`
function at the directions `projF (X_i at e_i)`. So it is linear in the first argument, multilinear
(`derivML`, a form), and symmetric in the first two slots. `iter3_swap01` is copied from M2
`Proofs/Halving/Sym.lean`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Contraction

open YMFlow YMFlow.M2

variable {N : ℕ}

section Third

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}

theorem iter2_swap01 (hg : ContDiff ℝ 3 g) (x v0 v1 : E) :
    iteratedFDeriv ℝ 2 g x ![v0, v1] = iteratedFDeriv ℝ 2 g x ![v1, v0] :=
  IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := hg.contDiffAt.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast (by norm_num : 2 ≤ 3)))

end Third

section Term

variable {β : ℝ} (R : WeaklyLocal N β)

theorem dirDeriv_term_swap2 (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (es : Fin 2 → Link ℤ) (Xs : Fin 2 → Lie N) :
    dirDeriv (R.term t) A ![es 1, es 0] ![Xs 1, Xs 0] = dirDeriv (R.term t) A es Xs := by
  rw [Lib.Taylor.dirDeriv_term_eq R (by norm_num), Lib.Taylor.dirDeriv_term_eq R (by norm_num),
    Lib.Misc.fin2_eta (fun i => Lib.Taylor.projF β t (atLink (![es 1, es 0] i) (![Xs 1, Xs 0] i))),
    Lib.Misc.fin2_eta (fun i => Lib.Taylor.projF β t (atLink (es i) (Xs i)))]
  exact iter2_swap01 (Lib.Taylor.contDiff_gX (R.smooth t.2)) _ _ _

theorem dirDeriv_term_swap3 (t : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N))
    (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    dirDeriv (R.term t) A ![es 1, es 0, es 2] ![Xs 1, Xs 0, Xs 2] = dirDeriv (R.term t) A es Xs := by
  rw [Lib.Taylor.dirDeriv_term_eq R (by norm_num), Lib.Taylor.dirDeriv_term_eq R (by norm_num),
    Lib.LatticeSym.iter3_fin3 (fun i => Lib.Taylor.projF β t (atLink (![es 1, es 0, es 2] i) (![Xs 1, Xs 0, Xs 2] i))),
    Lib.LatticeSym.iter3_fin3 (fun i => Lib.Taylor.projF β t (atLink (es i) (Xs i)))]
  exact Lib.LatticeSym.iter3_swap01 (Lib.Taylor.contDiff_gX (R.smooth t.2)) _ _ _ _

/-- The first two slots of a derivative of order two or three can be exchanged. -/
theorem deriv_swap {l : ℕ} (hl : l + 1 < 3) (A : Field ℤ (Lie N)) (g e : Link ℤ) (es : Fin l → Link ℤ)
    (Y X : Lie N) (Xs : Fin l → Lie N) :
    R.deriv A (Fin.cons g (Fin.cons e es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ)
        (Fin.cons Y (Fin.cons X Xs : Fin (l + 1) → Lie N) : Fin (l + 2) → Lie N) =
      R.deriv A (Fin.cons e (Fin.cons g es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ)
        (Fin.cons X (Fin.cons Y Xs : Fin (l + 1) → Lie N) : Fin (l + 2) → Lie N) := by
  unfold WeaklyLocal.deriv
  refine tsum_congr fun t => ?_
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · have h := dirDeriv_term_swap2 R t A
      (Fin.cons e (Fin.cons g es : Fin 1 → Link ℤ) : Fin 2 → Link ℤ)
      (Fin.cons X (Fin.cons Y Xs : Fin 1 → Lie N) : Fin 2 → Lie N)
    rw [← h]
    congr 1
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  · have h := dirDeriv_term_swap3 R t A
      (Fin.cons e (Fin.cons g es : Fin 2 → Link ℤ) : Fin 3 → Link ℤ)
      (Fin.cons X (Fin.cons Y Xs : Fin 2 → Lie N) : Fin 3 → Lie N)
    rw [← h]
    congr 1
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl

theorem projF_atLink_add (t : Pt ℤ × Finset (Link ℤ)) (e : Link ℤ) (X Y : Lie N) :
    Lib.Taylor.projF β t (atLink e (X + Y)) = Lib.Taylor.projF β t (atLink e X) + Lib.Taylor.projF β t (atLink e Y) := by
  funext l
  by_cases h : ((l.1.1 + t.1, l.1.2) : Link ℤ) = e
  · simp [Lib.Taylor.projF, atLink, h, smul_add]
  · simp [Lib.Taylor.projF, atLink, h]

theorem projF_atLink_smul (t : Pt ℤ × Finset (Link ℤ)) (e : Link ℤ) (r : ℝ) (X : Lie N) :
    Lib.Taylor.projF β t (atLink e (r • X)) = r • Lib.Taylor.projF β t (atLink e X) := by
  funext l
  by_cases h : ((l.1.1 + t.1, l.1.2) : Link ℤ) = e
  · simp [Lib.Taylor.projF, atLink, h, smul_comm (β ^ (-(1 : ℝ) / 2)) r]
  · simp [Lib.Taylor.projF, atLink, h]

theorem summable_deriv {c C : ℝ} (hdec : HasDecayOf R.a β c C) {j' : ℕ} (hj : j' < 3)
    (B : Field ℤ (Lie N)) (es : Fin (j' + 1) → Link ℤ) (Xs : Fin (j' + 1) → Lie N) :
    Summable fun t => dirDeriv (R.term t) B es Xs :=
  Summable.of_enorm (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (Lib.Taylor.prod_enorm_ne_top Xs) ENNReal.ofReal_ne_top)
    (Lib.Taylor.tsum_enorm_dirDeriv_le R hdec hj B es Xs))

theorem update_map {j : ℕ} (t : Pt ℤ × Finset (Link ℤ)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N)
    (i : Fin j) (Y : Lie N) [DecidableEq (Fin j)] :
    (fun k => Lib.Taylor.projF β t (atLink (es k) (Function.update Xs i Y k))) =
      Function.update (fun k => Lib.Taylor.projF β t (atLink (es k) (Xs k))) i (Lib.Taylor.projF β t (atLink (es i) Y)) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

/-- `R.deriv A es` as a multilinear function of the directions. -/
@[expose] def derivML {c C : ℝ} (hdec : HasDecayOf R.a β c C) {j' : ℕ} (hj : j' < 3) (A : Field ℤ (Lie N))
    (es : Fin (j' + 1) → Link ℤ) : MultilinearMap ℝ (fun _ : Fin (j' + 1) => Lie N) ℝ where
  toFun Xs := R.deriv A es Xs
  map_update_add' Xs i X Y := by
    unfold WeaklyLocal.deriv
    rw [← (summable_deriv R hdec hj A es _).tsum_add (summable_deriv R hdec hj A es _)]
    refine tsum_congr fun t => ?_
    rw [Lib.Taylor.dirDeriv_term_eq R (by omega), Lib.Taylor.dirDeriv_term_eq R (by omega), Lib.Taylor.dirDeriv_term_eq R (by omega),
      update_map, update_map, update_map, projF_atLink_add, ContinuousMultilinearMap.map_update_add]
  map_update_smul' Xs i r X := by
    unfold WeaklyLocal.deriv
    rw [smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [Lib.Taylor.dirDeriv_term_eq R (by omega), Lib.Taylor.dirDeriv_term_eq R (by omega), update_map, update_map,
      projF_atLink_smul, ContinuousMultilinearMap.map_update_smul, smul_eq_mul]

/-- The expansion of the first direction in the basis. -/
theorem deriv_cons_expand {c C : ℝ} (hdec : HasDecayOf R.a β c C) {j' : ℕ} (hj : j' < 3)
    (A : Field ℤ (Lie N)) (es : Fin (j' + 1) → Link ℤ) (Y : Lie N) (Xs : Fin j' → Lie N) :
    R.deriv A es (Fin.cons Y Xs : Fin (j' + 1) → Lie N) =
      ∑ b, inner ℝ (lieBasis N b) Y * R.deriv A es (Fin.cons (lieBasis N b) Xs : Fin (j' + 1) → Lie N) := by
  have hY : Y = ∑ b, inner ℝ (lieBasis N b) Y • lieBasis N b := ((lieBasis N).sum_repr' Y).symm
  have hu : ∀ Z : Lie N, (Fin.cons Z Xs : Fin (j' + 1) → Lie N) =
      Function.update (Fin.cons 0 Xs : Fin (j' + 1) → Lie N) 0 Z := fun Z => by
    rw [Fin.update_cons_zero]
  have hL : ∀ Z : Lie N, R.deriv A es (Fin.cons Z Xs : Fin (j' + 1) → Lie N) =
      (derivML R hdec hj A es).toLinearMap (Fin.cons 0 Xs : Fin (j' + 1) → Lie N) 0 Z := fun Z => by
    rw [hu Z]; rfl
  simp_rw [hL]
  conv_lhs => rw [hY]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The size of the derivative in the directions `Y, u_a, …`: at most `dim |Y|` times the largest
coefficient. -/
theorem enorm_deriv_cons_le {c C : ℝ} (hdec : HasDecayOf R.a β c C) {l : ℕ} (hl : l + 1 < 3)
    (A : Field ℤ (Lie N)) (g e : Link ℤ) (es : Fin l → Link ℤ) {M : ℝ} {Y : Lie N} (hY : ‖Y‖ ≤ M)
    (as : Fin (l + 1) → LieIdx N) :
    ‖R.deriv A (Fin.cons g (Fin.cons e es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ)
        (Fin.cons Y (Lib.Gaussian.bas as) : Fin (l + 2) → Lie N)‖ₑ ≤
      ENNReal.ofReal (Fintype.card (LieIdx N) * M) *
        coordDerivMax (fun Xs => R.deriv A
          (Fin.cons e (Fin.cons g es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ) Xs) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hY
  rw [deriv_cons_expand R hdec (j' := l + 1) (by omega)]
  refine (enorm_sum_le _ _).trans ?_
  have hterm : ∀ b : LieIdx N, ‖inner ℝ (lieBasis N b) Y * R.deriv A
      (Fin.cons g (Fin.cons e es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ)
        (Fin.cons (lieBasis N b) (Lib.Gaussian.bas as) : Fin (l + 2) → Lie N)‖ₑ ≤ ENNReal.ofReal M *
        coordDerivMax (fun Xs => R.deriv A
          (Fin.cons e (Fin.cons g es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ) Xs) := by
    intro b
    rw [enorm_mul]
    refine mul_le_mul' ?_ ?_
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
      rw [Lib.SUChart.norm_lieBasis, one_mul]; exact hY
    · have hb : (Lib.Gaussian.bas as : Fin (l + 1) → Lie N) =
          (Fin.cons (lieBasis N (as 0)) (Lib.Gaussian.bas (Fin.tail as)) : Fin (l + 1) → Lie N) := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hb, deriv_swap R hl]
      have h2 : (Fin.cons (lieBasis N (as 0)) (Fin.cons (lieBasis N b) (Lib.Gaussian.bas (Fin.tail as)) :
          Fin (l + 1) → Lie N) : Fin (l + 2) → Lie N) =
          Lib.Gaussian.bas (Fin.cons (as 0) (Fin.cons b (Fin.tail as) : Fin (l + 1) → LieIdx N) :
            Fin (l + 2) → LieIdx N) := by
        funext i
        refine Fin.cases rfl (fun i => ?_) i
        refine Fin.cases rfl (fun i => ?_) i
        rfl
      rw [h2]
      exact Lib.Gaussian.le_coordDerivMax (fun Xs => R.deriv A
          (Fin.cons e (Fin.cons g es : Fin (l + 1) → Link ℤ) : Fin (l + 2) → Link ℤ) Xs) _
  refine (Finset.sum_le_sum fun b _ => hterm b).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc,
    Finset.card_univ, ENNReal.ofReal_natCast]

end Term

end YMFlow.M2.Proofs.Contraction
