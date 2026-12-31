module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Taylor.RQ2

/-!
# Polynomials, helper: iterated derivatives from the derivatives along the links

For a `C^j` function `G` of a Lie field on a torus, `dirDeriv G A es Xs` is `D^jG(A)` at the fields `X_i 1_{e_i}`
(`dirDeriv_eq_iteratedFDeriv`), and a bound of these at the vectors of the basis bounds the operator norm of
`D^jG(A)` (`norm_iteratedFDeriv_le`), with the number of coordinates to the power `j`. A derivative in a link on
which a function does not depend vanishes (`dirDeriv_cons_eq_zero`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.Polynomials

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

theorem sliceL_single {L : ℕ+} {j : ℕ} (es : Fin j → Link (Torus L)) (Xs : Fin j → Lie N) (i : Fin j) :
    Lib.Taylor.dirLin es Xs (Pi.single i 1) = atLink (es i) (Xs i) := by
  rw [Lib.Taylor.dirLin_apply, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- `dirDeriv` is the iterated derivative at the fields `X_i 1_{e_i}`. -/
theorem dirDeriv_eq_iteratedFDeriv {L : ℕ+} {j : ℕ} {G : Field (Torus L) (Lie N) → ℝ} (hG : ContDiff ℝ j G)
    (A : Field (Torus L) (Lie N)) (es : Fin j → Link (Torus L)) (Xs : Fin j → Lie N) :
    dirDeriv G A es Xs = iteratedFDeriv ℝ j G A (fun i => atLink (es i) (Xs i)) := by
  unfold dirDeriv
  have e : (fun t : Fin j → ℝ => G (A + ∑ i, t i • atLink (es i) (Xs i))) =
      (fun z => G (A + z)) ∘ Lib.Taylor.dirLin es Xs := by
    funext t
    simp [Lib.Taylor.dirLin_apply]
  have hc : ContDiff ℝ j (fun z => G (A + z)) := hG.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc 0 le_rfl]
  simp [sliceL_single, iteratedFDeriv_comp_add_left]

/-- **The operator norm from the values at the basis.** -/
theorem norm_multilinear_le {L : ℕ+} {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Field (Torus L) (Lie N)) ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (es : Fin j → Link (Torus L)) (as : Fin j → LieIdx N),
      |M (fun i => atLink (es i) (lieBasis N (as i)))| ≤ B) :
    ‖M‖ ≤ (Fintype.card (Link (Torus L) × LieIdx N) : ℝ) ^ j * B := by
  refine M.opNorm_le_bound (by positivity) fun v => ?_
  set P := Link (Torus L) × LieIdx N
  have hv : (fun i => v i) = fun i => ∑ p : P, inner ℝ (lieBasis N p.2) (v i p.1) • atLink p.1 (lieBasis N p.2) :=
    funext fun i => by
      funext e
      rw [Finset.sum_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single e (fun e' _ he' => by simp [atLink, Ne.symm he']) (by simp)]
      simp only [Pi.smul_apply, atLink, Pi.single_eq_same]
      exact ((lieBasis N).sum_repr' (v i e)).symm
  rw [show M v = M (fun i => v i) from rfl, hv, M.map_sum]
  simp_rw [M.map_smul_univ]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r : Fin j → P,
      ‖(∏ i, inner ℝ (lieBasis N (r i).2) (v i (r i).1)) •
        M (fun i => atLink (r i).1 (lieBasis N (r i).2))‖ ≤ B * ∏ i, ‖v i‖ := fun r => by
    rw [norm_smul, mul_comm, norm_prod]
    refine mul_le_mul (by simpa [Real.norm_eq_abs] using hB (fun i => (r i).1) (fun i => (r i).2))
      (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_) (by positivity) hB0
    calc ‖inner ℝ (lieBasis N (r i).2) (v i (r i).1)‖ ≤ ‖lieBasis N (r i).2‖ * ‖v i (r i).1‖ :=
          norm_inner_le_norm _ _
      _ = ‖v i (r i).1‖ := by rw [(lieBasis N).orthonormal.1, one_mul]
      _ ≤ ‖v i‖ := norm_le_pi_norm (v i) _
  refine (Finset.sum_le_sum fun r _ => hterm r).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The norm of `D^jG(A)` from the derivatives along the links.** -/
theorem norm_iteratedFDeriv_le {L : ℕ+} {j : ℕ} {G : Field (Torus L) (Lie N) → ℝ} (hG : ContDiff ℝ j G)
    (A : Field (Torus L) (Lie N)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (es : Fin j → Link (Torus L)) (as : Fin j → LieIdx N),
      |dirDeriv G A es (fun i => lieBasis N (as i))| ≤ B) :
    ‖iteratedFDeriv ℝ j G A‖ ≤ (Fintype.card (Link (Torus L) × LieIdx N) : ℝ) ^ j * B :=
  norm_multilinear_le _ hB0 fun es as => by
    rw [← dirDeriv_eq_iteratedFDeriv hG A es]
    exact hB es as

/-- **A derivative in a link on which the function does not depend vanishes.** -/
theorem dirDeriv_cons_eq_zero {j : ℕ} {G : Field ℤ (Lie N) → ℝ} (A : Field ℤ (Lie N)) (e : Link ℤ)
    (es : Fin j → Link ℤ) (Xs : Fin (j + 1) → Lie N)
    (hs : ContDiff ℝ (j + 1) (fun t : Fin (j + 1) → ℝ =>
      G (A + ∑ i, t i • atLink ((Fin.cons e es : Fin (j + 1) → Link ℤ) i) (Xs i))))
    (hG : ¬ M2.DependsOnLink G e) :
    dirDeriv G A (Fin.cons e es : Fin (j + 1) → Link ℤ) Xs = 0 := by
  set φ := fun t : Fin (j + 1) → ℝ =>
    G (A + ∑ i, t i • atLink ((Fin.cons e es : Fin (j + 1) → Link ℤ) i) (Xs i))
  set P : (Fin (j + 1) → ℝ) →L[ℝ] (Fin (j + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i => if i = 0 then 0 else ContinuousLinearMap.proj i
  have hP : ∀ t, P t = Function.update t 0 0 := fun t => by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [P]
    · simp [P, hi]
  have hφ : φ = φ ∘ P := by
    funext t
    simp only [Function.comp, hP]
    by_contra hne
    refine hG ⟨_, _, fun e' he' => ?_, hne⟩
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = 0
    · subst hi
      simp [atLink, he']
    · rw [Function.update_of_ne hi]
  unfold dirDeriv
  change iteratedFDeriv ℝ (j + 1) φ 0 _ = 0
  rw [hφ, ContinuousLinearMap.iteratedFDeriv_comp_right _ hs 0 le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (j + 1)) ?_
  rw [hP]
  funext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [Function.update_of_ne hi, Ne.symm hi]

end YMFlow.M2.Proofs.Polynomials
