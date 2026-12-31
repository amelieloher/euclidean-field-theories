module

public import YMFlow.M3.Proofs.VacuumGraphs.TreeBlock
public import YMFlow.M3.Proofs.VacuumGraphs.DetAlg
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import YMFlow.Lib.Haar.RZ1
public import YMFlow.Lib.Laplace.RY1

/-!
# `[𝒟_U(0) | j]` is invertible when `U` is one on the tree

`dMat b U A` is the matrix of `𝒟_U(A)` from the internal gauge labels to the field labels, `jMat` the inclusion of
the free coordinates. When `U` is one on `𝒯`, the rows of `𝒟_U(0)` at the links of the tree are the differences
`φ(e_+) - φ(e_-)` (`dMat_mulVec_tree`), so `[𝒟_U(0) | j]` is injective (`tree_inj`, by `eq_zero_of_tree`); with
`#𝒯 ≤ #internal points` (`tree_tgt_injective`) it is square (`card_flab`) and invertible (`exists_equiv_det`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (jMat)
open YMFlow.Lib.Laplace (IntLab dMat dt)

open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+}

/-- A vector on the internal gauge labels, extended by zero. -/
def extZ (b : ℕ) (a : IntLab b L N → ℝ) : GLabT L N → ℝ := fun φ => if h : ¬ InCoarseT b φ.1 then a ⟨φ, h⟩ else 0

theorem sum_ind_mul (a : IntLab b L N → ℝ) (q : GLabT L N) :
    ∑ φ : IntLab b L N, (if φ.1 = q then (1 : ℝ) else 0) * a φ = extZ b a q := by
  unfold extZ
  by_cases hq : ¬ InCoarseT b q.1
  · rw [dif_pos hq, Finset.sum_eq_single ⟨q, hq⟩ (fun φ _ hφ => by
      rw [if_neg fun h' => hφ (Subtype.ext h'), zero_mul]) (by simp)]
    simp
  · rw [dif_neg hq]
    refine Finset.sum_eq_zero fun φ _ => ?_
    rw [if_neg fun h' => hq (by rw [← h']; exact φ.2), zero_mul]

/-- **The rows of `𝒟_U(0)` at a link where `U` is one.** -/
theorem dMat_mulVec_one (U : Field (Torus L) (SU N)) {e : Link (Torus L)} (hU : U e = 1) (α : LieIdx N)
    (a : IntLab b L N → ℝ) : (dMat b U 0 *ᵥ a) (e, α) = extZ b a (e.tgt, α) - extZ b a (e.1, α) := by
  have hrow : ∀ φ : IntLab b L N, dMat b U 0 (e, α) φ =
      (if φ.1 = (e.tgt, α) then 1 else 0) - (if φ.1 = (e.1, α) then 1 else 0) := fun φ => by
    unfold dMat gaugeDKer
    rw [gaugeDerivD_zero_T, hU, YMFlow.Lib.SUChart.adSU_one, inner_sub_right]
    congr 1 <;> simp only [Pi.single_apply] <;> split_ifs <;>
      simp_all [Prod.ext_iff, eq_comm]
  simp only [mulVec, dotProduct, hrow, sub_mul, Finset.sum_sub_distrib, sum_ind_mul]

/-- **`[𝒟_U(0) | j]` is injective when `U` is one on the tree.** -/
theorem tree_inj (h : (L : ℕ) = b * Lc) (U : Field (Torus L) (SU N)) (hU : ∀ e, inTreeT b e → U e = 1)
    (a : IntLab b L N → ℝ) (w : FreeLinkT b L N → ℝ)
    (hv : fromCols (dMat b U 0) (jMat b L N) *ᵥ Sum.elim a w = 0) : a = 0 ∧ w = 0 := by
  rw [fromCols_mulVec_sumElim] at hv
  have hj : ∀ i : FLabT L N, (jMat b L N *ᵥ w) i = if hi : ¬ inTreeT b i.1 then w ⟨i, hi⟩ else 0 := by
    intro i
    simp only [mulVec, dotProduct, jMat, ite_mul, one_mul, zero_mul]
    by_cases hi : ¬ inTreeT b i.1
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i, hi⟩ (fun f _ hf => if_neg fun h' => hf (Subtype.ext h'.symm))
        (by simp)]
      simp
    · rw [dif_neg hi]
      exact Finset.sum_eq_zero fun f _ => if_neg fun h' => hi (by rw [h']; exact f.2)
  have hz : extZ b a = 0 := by
    have key := eq_zero_of_tree (Lc := Lc) h (fun x α => extZ b a (x, α))
      (fun x hx => funext fun α => by simp [extZ, hx]) (fun x i he => funext fun α => by
        have e1 := congrFun hv ((x, i), α)
        rw [Pi.add_apply, hj, dif_neg (not_not.2 he), add_zero, dMat_mulVec_one U (hU _ he)] at e1
        exact sub_eq_zero.1 e1)
    funext φ
    exact congrFun (key φ.1) φ.2
  have ha : a = 0 := funext fun φ => by
    have := congrFun hz φ.1
    simpa [extZ, φ.2] using this
  refine ⟨ha, funext fun f => ?_⟩
  have e1 := congrFun hv f.1
  rw [ha, mulVec_zero, zero_add, hj, dif_pos f.2] at e1
  exact e1

/-- **`#field labels = #internal gauge labels + #free coordinates`.** -/
theorem card_flab (h : (L : ℕ) = b * Lc) (U : Field (Torus L) (SU N)) (hU : ∀ e, inTreeT b e → U e = 1) :
    Fintype.card (FLabT L N) = Fintype.card (IntLab b L N) + Fintype.card (FreeLinkT b L N) := by
  refine le_antisymm ?_ ?_
  · have hcompl := Fintype.card_subtype_compl (fun i : FLabT L N => inTreeT b i.1)
    have hle : Fintype.card {i : FLabT L N // inTreeT b i.1} ≤ Fintype.card (IntLab b L N) := by
      refine Fintype.card_le_of_injective (fun i => ⟨(i.1.1.tgt, i.1.2), tgt_not_coarse (Lc := Lc) h i.2⟩) ?_
      rintro ⟨⟨⟨x, k⟩, α⟩, hi⟩ ⟨⟨⟨x', k'⟩, α'⟩, hi'⟩ he
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨hk, hx⟩ := tree_tgt_injective (Lc := Lc) h hi hi' he.1
      subst hk hx
      simp [he.2]
    have hc : Fintype.card {i : FLabT L N // inTreeT b i.1} ≤ Fintype.card (FLabT L N) :=
      Fintype.card_subtype_le _
    have : Fintype.card {i : FLabT L N // ¬ inTreeT b i.1} = Fintype.card (FreeLinkT b L N) := rfl
    omega
  · have hinj : Function.Injective (fromCols (dMat b U 0) (jMat b L N)).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have e : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by funext x; cases x <;> rfl
      rw [mulVecLin_apply, e] at hv
      obtain ⟨h1, h2⟩ := tree_inj (Lc := Lc) h U hU _ _ hv
      rw [e, h1, h2]
      funext x; cases x <;> rfl
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] using this

/-- **`[𝒟_U(0) | j]` is square and invertible.** -/
theorem exists_equiv_det (h : (L : ℕ) = b * Lc) (U : Field (Torus L) (SU N))
    (hU : ∀ e, inTreeT b e → U e = 1) :
    ∃ e : FLabT L N ≃ IntLab b L N ⊕ FreeLinkT b L N, dt e (fromCols (dMat b U 0) (jMat b L N)) ≠ 0 := by
  have hc : Fintype.card (FLabT L N) = Fintype.card (IntLab b L N ⊕ FreeLinkT b L N) := by
    rw [Fintype.card_sum]; exact card_flab (Lc := Lc) h U hU
  refine ⟨Fintype.equivOfCardEq hc, fun h0 => ?_⟩
  set e := Fintype.equivOfCardEq hc
  obtain ⟨v, hv0, hv⟩ := (exists_mulVec_eq_zero_iff (M := (fromCols (dMat b U 0) (jMat b L N)).submatrix id e)).2 h0
  rw [submatrix_mulVec_equiv] at hv
  have hv' : fromCols (dMat b U 0) (jMat b L N) *ᵥ (v ∘ e.symm) = 0 := by
    funext i
    have := congrFun hv (e.symm (e.symm.symm i))
    simpa using this
  have hsplit : v ∘ e.symm = Sum.elim (v ∘ e.symm ∘ Sum.inl) (v ∘ e.symm ∘ Sum.inr) := by
    funext x; cases x <;> rfl
  rw [hsplit] at hv'
  obtain ⟨h1, h2⟩ := tree_inj (Lc := Lc) h U hU _ _ hv'
  apply hv0
  funext i
  have : (v ∘ e.symm) (e i) = 0 := by
    rw [hsplit]
    rcases e i with x | x
    · exact congrFun h1 x
    · exact congrFun h2 x
  simpa using this

end YMFlow.M3.Proofs.VacuumGraphs
