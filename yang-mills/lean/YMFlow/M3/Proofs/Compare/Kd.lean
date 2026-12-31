module

public import YMFlow.M3.Proofs.Compare.Alg
public import YMFlow.M3.Proofs.Compare.Tad
public import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Resolvent.RX3
public import YMFlow.Lib.Ward.XQ1

/-!
# l.compare: `𝒦𝒟 = 0` from the fundamental solutions

(e.kd) of B:128 on one lattice, from `IsFundSol` (in `JointData.Valid`): `𝒢𝒦 + 𝒟(𝒮𝒟*) = 1` and `(𝒮𝒟*)𝒟 = 1` give
`𝒢(𝒦𝒟) = 𝒟 - 𝒟 = 0`, and `𝒦𝒟 = (𝒫𝒢)(𝒦𝒟) = 𝒫(𝒢(𝒦𝒟)) = 0`. The products with `𝒟` are finite sums; the one
associativity with three infinite sums, `(𝒦𝒢)𝒦 = 𝒦(𝒢𝒦)`, uses the exponential decay of `𝒦` (`vok_phiVert`) and
the polynomial growth of `𝒢` (`YMFlow.Lib.Ward.assoc_dgd`). On the fine lattice by the flux scaling.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent

variable {N : ℕ}

theorem mulSummable_row {S S' S'' S₃ : Type} {A : TKer N S S'} {B : TKer N S' S''} {C : TKer N S'' S₃}
    (hA : RowFin A) (h : B.MulSummable C) : (A.mul B).MulSummable C := by
  have := MulSummable.adj (mulSummable_col (RowFin.adj hA) (MulSummable.adj h))
  simpa only [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions] using this

theorem rowFin_DDa (X : Lie N) : RowFin ((Dker0 X).mul (Dker0 X).adj) := by
  have e : ((Dker0 X).mul (Dker0 X).adj).adj = (Dker0 X).mul (Dker0 X).adj := by
    rw [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions]
  have := ColFin.adj (ColFin.mul (colFin_D X) (RowFin.adj (rowFin_D X)))
  rwa [e] at this

/-- `(𝒦𝒢)𝒦 = 𝒦(𝒢𝒦)` for `𝒢` of polynomial growth. -/
theorem assoc_KGK {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (X : Lie N) {G : TKer N (Link ℤ) (Link ℤ)}
    (hG : G.PolyGrowth linkSites linkSites) :
    (Kker W X).MulSummable G ∧ ((Kker W X).mul G).MulSummable (Kker W X) ∧
      (Kker W X).MulSummable (G.mul (Kker W X)) ∧
      ((Kker W X).mul G).mul (Kker W X) = (Kker W X).mul (G.mul (Kker W X)) := by
  have hw : IsWt (wS (N := N) linkSites) := isWt_link
  have lK := ll_Kker W X
  have gG := gg_of_poly hG
  have nKG : NN (Kker W X) G := fun p q => nn_ll_gg hw hw hw lK gG p q
  have nGK : NN G (Kker W X) := fun p q => nn_gg_ll hw hw hw gG lK p q
  have nKG_K : NN ((Kker W X).mul G) (Kker W X) := fun p q => by
    rw [nKG.mul_lab]; exact nn_gg_ll hw hw hw (LL.mm_gg hw hw hw lK gG) lK p q
  have nK_GK : NN (Kker W X) (G.mul (Kker W X)) := fun p q => by
    rw [nGK.mul_lab]; exact nn_ll_gg hw hw hw lK (GG.mm_ll hw hw hw gG lK) p q
  refine ⟨nKG.mulSummable, nKG_K.mulSummable, nK_GK.mulSummable, YMFlow.Lib.Resolvent.ext_lab ?_⟩
  rw [nKG_K.mul_lab, nKG.mul_lab, nK_GK.mul_lab, nGK.mul_lab]
  exact assoc_dgd hw hw hw hw lK gG lK

/-- **(e.kd) `𝒦𝒟 = 0`** from the fundamental solutions. -/
theorem kd_zero {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W X G S) : (Kker W X).mul (Dker0 X) = 0 := by
  obtain ⟨-, -, -, -, hGp, -, -, -, -, -, -, sSDaD, sGK, -, ePG, -, -, eSDD, eGKD, -⟩ := h.1 2 le_rfl
  set K := Kker W X
  set D := Dker0 X
  obtain ⟨sKG, sKGK, sKGK', aKGK⟩ := assoc_KGK W X hGp
  have e1 : ((G 2).mul K).mul D = (G 2).mul (K.mul D) := assoc_col (colFin_D X) sGK
  have hGKD : (G 2).mul (K.mul D) = 0 := by
    have e2 : (D.mul ((S 2).mul D.adj)).mul D = D := by rw [assoc_row (rowFin_D X) sSDaD, eSDD, YMFlow.Lib.Resolvent.mul_one']
    have e3 : (((G 2).mul K + D.mul ((S 2).mul D.adj))).mul D = TKer.one.mul D := congrArg (fun F => F.mul D) eGKD
    rw [YMFlow.Lib.Resolvent.one_mul',
      YMFlow.Lib.Resolvent.add_mul_of _ _ _ (summable_of_col (colFin_D X)) (summable_of_col (colFin_D X)), e1, e2] at e3
    exact add_eq_right.1 e3
  have sDDG : (D.mul D.adj).MulSummable (G 2) := summable_of_row (rowFin_DDa X)
  have t1 : (K.mul (G 2)).mul (K.mul D) = 0 := by
    rw [← assoc_col (colFin_D X) sKGK, aKGK, assoc_col (colFin_D X) sKGK', e1, hGKD, mul_zero']
  have t2 : ((D.mul D.adj).mul (G 2)).mul (K.mul D) = 0 := by
    rw [assoc_row (rowFin_DDa X) (mulSummable_col (colFin_D X) sGK), hGKD, mul_zero']
  calc K.mul D = ((K + D.mul D.adj).mul (G 2)).mul (K.mul D) := by rw [ePG, YMFlow.Lib.Resolvent.one_mul']
    _ = (K.mul (G 2)).mul (K.mul D) + ((D.mul D.adj).mul (G 2)).mul (K.mul D) := by
        rw [YMFlow.Lib.Resolvent.add_mul_of _ _ _ sKG sDDG, YMFlow.Lib.Resolvent.add_mul_of _ _ _ (mulSummable_col (colFin_D X) sKGK)
          (mulSummable_col (colFin_D X) (mulSummable_row (rowFin_DDa X) sGK))]
    _ = 0 := by rw [t1, t2, add_zero]

/-- (e.kd) on the fine lattice. -/
theorem kd_fine {c : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c Cj} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (h : IsFundSol W X G S) (b : ℕ) :
    (Kker W (fineX b X)).mul (Dker0 (fineX b X)) = 0 := by
  rw [YMFlow.Lib.Gaussian.Kker_fineX, YMFlow.Lib.Gaussian.Dker0_fineX, YMFlow.Lib.Gaussian.fluxScale_mul,
    kd_zero h]
  funext n s s'
  simp [TKer.fluxScale]

end YMFlow.M3.Proofs.Compare
