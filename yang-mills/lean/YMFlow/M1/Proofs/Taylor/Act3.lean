module

public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import YMFlow.Lib.Series.Series03

/-!
# Expansion of a field in an orthonormal basis (for Statement 6.5)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

variable {N : ℕ}

/-- A field is the sum of its components in an orthonormal basis of the Lie algebra. -/
theorem field_expand {R : Type} [CommRing R] [DecidableEq R] [Fintype (Link R)] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Lie N)) (A : Field R (Lie N)) :
    A = ∑ p : Link R × ι, inner ℝ (b p.2) (A p.1) • atLink p.1 (b p.2) := by
  funext e
  simp only [Finset.sum_apply, Pi.smul_apply, atLink, Pi.single_apply, smul_ite, smul_zero]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
  · simp only [if_true]
    exact (b.sum_repr' (A e)).symm
  · intro e' _ hne
    simp [Ne.symm hne]
  · simp

theorem tri_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) (u : E) {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (v : ι → E) {r : ℝ} (ha : ∀ p, |a p| ≤ r) :
    |T ![u, ∑ p, a p • v p, ∑ p, a p • v p]| ≤ r ^ 2 * ∑ p, ∑ q, |T ![u, v p, v q]| := by
  classical
  let T' : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ := T.curryLeft u
  have e1 : ∀ x y, T ![u, x, y] = T' ![x, y] := by
    intro x y
    show T ![u, x, y] = T (Fin.cons u ![x, y])
    congr 1
  set S : E := ∑ p, a p • v p with hS
  have e2 : (![S, S] : Fin 2 → E) = fun _ => ∑ p, a p • v p := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2]
  have e3 : T' (fun _ => ∑ p, a p • v p) = ∑ f : Fin 2 → ι, (∏ i, a (f i)) * T' (fun i => v (f i)) := by
    have := MultilinearMap.map_sum T'.toMultilinearMap (fun (_ : Fin 2) (p : ι) => a p • v p)
    simp only [ContinuousMultilinearMap.coe_coe] at this
    rw [this]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ]
    rfl
  rw [e3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have e4 : ∑ f : Fin 2 → ι, |(∏ i, a (f i)) * T' (fun i => v (f i))| ≤
      ∑ f : Fin 2 → ι, r ^ 2 * |T' (fun i => v (f i))| := by
    refine Finset.sum_le_sum fun f _ => ?_
    rw [abs_mul]
    have h0 : 0 ≤ r := (abs_nonneg _).trans (ha (f 0))
    have h1 : |∏ i, a (f i)| ≤ r ^ 2 := by
      rw [Finset.abs_prod, Fin.prod_univ_two, sq]
      exact mul_le_mul (ha _) (ha _) (abs_nonneg _) h0
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  refine e4.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv ι) _ _ fun f => ?_
  have : (fun i => v (f i)) = ![v (f 0), v (f 1)] := by
    funext i; fin_cases i <;> rfl
  rw [this, ← e1]
  rfl

theorem sum4_rearrange {α κ : Type*} [Fintype α] [Fintype κ] (F : α → κ → α → κ → ℝ) :
    ∑ a, ∑ k, ∑ b, ∑ k', F a k b k' = ∑ k, ∑ k', ∑ a, ∑ b, F a k b k' := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc ∑ a, ∑ b, ∑ k', F a k b k' = ∑ a, ∑ k', ∑ b, F a k b k' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k', ∑ a, ∑ b, F a k b k' := Finset.sum_comm

theorem sum_pairs {α κ : Type*} [Fintype α] [Fintype κ] (F : α → κ → α → κ → ℝ) :
    ∑ p : α × κ, ∑ q : α × κ, F p.1 p.2 q.1 q.2 = ∑ k, ∑ k', ∑ a, ∑ b, F a k b k' := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  exact sum4_rearrange F

/-- The third derivative on `u, A, A`, from the bounds of the sums over the two last links. -/
theorem third_bound {L : ℕ+} (g : Field (Torus L) (Lie N) → ℝ) (Cc : ℝ)
    (h3 : ∀ (y : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (Xs : Fin 3 → Lie N),
      (∀ i, ‖Xs i‖ ≤ 1) → ∑ es : Fin 2 → Link (Torus L),
        |iteratedFDeriv ℝ 3 g y (fun i => atLink ((Fin.cons e₁ es : Fin 3 → Link (Torus L)) i) (Xs i))| ≤ Cc)
    (y A : Field (Torus L) (Lie N)) {r : ℝ} (hA : ∀ e, ‖A e‖ ≤ r) (e : Link (Torus L)) (X : Lie N)
    (hX : ‖X‖ ≤ 1) :
    |iteratedFDeriv ℝ 3 g y ![atLink e X, A, A]| ≤
      (Module.finrank ℝ (Lie N) : ℝ) ^ 2 * r ^ 2 * Cc := by
  classical
  let b := stdOrthonormalBasis ℝ (Lie N)
  have hb : ∀ k, ‖b k‖ = 1 := fun k => b.orthonormal.1 k
  have hexp := field_expand b A
  have hcoef : ∀ p : Link (Torus L) × Fin (Module.finrank ℝ (Lie N)), |inner ℝ (b p.2) (A p.1)| ≤ r := by
    intro p
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hb, one_mul]; exact hA _
  have h1 := tri_bound (iteratedFDeriv ℝ 3 g y) (atLink e X)
    (fun p : Link (Torus L) × Fin (Module.finrank ℝ (Lie N)) => inner ℝ (b p.2) (A p.1))
    (fun p => atLink p.1 (b p.2)) hcoef
  rw [← hexp] at h1
  refine h1.trans ?_
  have hr : 0 ≤ r ^ 2 := sq_nonneg _
  have h2 : ∑ p : Link (Torus L) × Fin (Module.finrank ℝ (Lie N)),
      ∑ q : Link (Torus L) × Fin (Module.finrank ℝ (Lie N)),
        |iteratedFDeriv ℝ 3 g y ![atLink e X, atLink p.1 (b p.2), atLink q.1 (b q.2)]| ≤
      (Module.finrank ℝ (Lie N) : ℝ) ^ 2 * Cc := by
    calc _ = ∑ k, ∑ k', ∑ e', ∑ e'',
          |iteratedFDeriv ℝ 3 g y ![atLink e X, atLink e' (b k), atLink e'' (b k')]| :=
          sum_pairs (fun e' k e'' k' =>
            |iteratedFDeriv ℝ 3 g y ![atLink e X, atLink e' (b k), atLink e'' (b k')]|)
      _ ≤ ∑ k : Fin (Module.finrank ℝ (Lie N)), ∑ k' : Fin (Module.finrank ℝ (Lie N)), Cc := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => ?_
          have := h3 y e ![X, b k, b k'] (by
            intro i; fin_cases i
            · exact hX
            · exact (hb k).le
            · exact (hb k').le)
          refine le_trans (le_of_eq ?_) this
          rw [← Lib.Series.sum_pair_fun]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
          congr 2
          funext i; fin_cases i <;> rfl
      _ = (Module.finrank ℝ (Lie N) : ℝ) ^ 2 * Cc := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  nlinarith

end YMFlow.M1.Taylor
