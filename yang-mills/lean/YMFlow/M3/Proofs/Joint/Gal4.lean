module

public import YMFlow.M3.Proofs.Joint.Gal3
public import YMFlow.M3.Proofs.Joint.Restr
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Resolvent.RX3

/-!
# x.joint, helper: the identities of `Ĩ` and `Ĩ₀` (B:430-439)

With `P = 𝒟∘𝒟∘⁺ = 1 - Π` and `M = 𝒦_f + Q'*Q'`: `Ĩ = 𝒢∘Q'* + P𝓘`, `PĨ = P𝓘` (as `P𝒢∘ = 0`), `MĨ = Q'*` (as
`M𝒢∘ = Π`, `MP = 0`, `ΠQ'* = Q'*`); `Ĩ₀` does not depend on the extension (`𝒟_fE = 𝒟∘E`, `𝒟∘⁺𝒟∘ = intOne`);
`𝒟_fĨ₀ = Ĩ𝒟_c`: with `Y = 𝒟_f𝓘₀`, `Q'*𝒟_c = Q'*Q'Y = MY` (clause (2), `restrZ𝓘₀ = 1`, `𝒦_f𝒟_f = 0`), so
`Ĩ𝒟_c = ΠY + P𝓘𝒟_c` and `Y - Ĩ𝒟_c = P(Y - 𝓘𝒟_c)` lies in the range of `P`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## `restrZ` and `𝒟_f` on internal functions -/

theorem restrZ_mul {b : ℕ} {S : Type} (F : TKer N (Pt ℤ) S) :
    (M3.Joint.restrZ b).mul F = fun n y s => F n (coarseZ b y) s := by
  funext n y s
  have key : ∀ (a c : Fin 3), (∑' x, M3.Joint.restrZ (N := N) b a y x * F c x s) =
      if a = 0 then F c (coarseZ b y) s else 0 := fun a c => by
    rw [tsum_eq_single (coarseZ b y) fun x hx => by simp [M3.Joint.restrZ, hx]]
    simp only [M3.Joint.restrZ, and_true]
    split_ifs <;> simp_all
  unfold TKer.mul
  simp only [key]
  fin_cases n <;> simp [Fin.sum_univ_three]

theorem restrZ_mul_I0 {ε : ℝ} (K : Construction N ε) (X : Lie N) :
    (M3.Joint.restrZ K.b).mul (IzeroKer K X) = TKer.one := by
  rw [restrZ_mul]
  funext n y y'
  rw [IzeroKer_coarseZ]
  simp only [TKer.one]

theorem Df_mul_eq {S : Type} (b : ℕ) (X : Lie N) {G : TKer N (Pt ℤ) S}
    (hG : ∀ n x s, InCoarseZ b x → G n x s = 0) : (Dker0 (fineX b X)).mul G = (fineD b X).mul G := by
  funext n e s
  unfold TKer.mul
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · refine tsum_congr fun x => ?_
    by_cases hx : InCoarseZ b x
    · rw [hG c x s hx, mul_zero, mul_zero]
    · simp [fineD, hx]
  · rfl

/-! ## `Ĩ` -/

section It

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}
  {S : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)}

variable (hS : IsGappedLapInv K X S) (hG : IsGcirc K W0 X S Go) (hI : IsInterp K X I)

include hG in
theorem P_mul_Go : ((fineD K.b X).mul (DcircPlus K X S)).mul Go = 0 := by
  rw [← YMFlow.Lib.Resolvent.one_sub_Pi, YMFlow.Lib.Resolvent.sub_mul_of _ _ _ (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row) hG.2.2.1, YMFlow.Lib.Resolvent.one_mul',
    hG.2.2.2.2.2.1, sub_self]

include hS hG hI in
/-- **`(I - Π)Ĩ = (I - Π)𝓘`.** -/
theorem clause7_i : (TKer.one - PiCirc K X S).mul (Itilde K X S Go I) = (TKer.one - PiCirc K X S).mul I := by
  have hP := (YMFlow.Lib.Resolvent.locP hS).rd (YMFlow.Lib.Resolvent.wL K)
  have h1 := YMFlow.Lib.Resolvent.CD.mul (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.locGo K W0 hG) (YMFlow.Lib.Resolvent.cd_of_fin (YMFlow.Lib.Resolvent.wS_nonneg _) (YMFlow.Lib.Resolvent.finite_QprimeKer_adj_col K X))
  have h2 := YMFlow.Lib.Resolvent.CD.mul (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.locP hS) (YMFlow.Lib.Resolvent.cgI K hI)
  rw [YMFlow.Lib.Resolvent.one_sub_Pi, YMFlow.Lib.Resolvent.Itilde_eq, YMFlow.Lib.Resolvent.mul_addF (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) hP h1.cg).mulSummable
      (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) hP h2.cg).mulSummable,
    ← YMFlow.Lib.Resolvent.assoc_dlg' (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wL K) hP (YMFlow.Lib.Resolvent.locGo K W0 hG) (YMFlow.Lib.Resolvent.cgQadj K X), P_mul_Go K W0 hG, YMFlow.Lib.Resolvent.zero_mul', zero_add,
    ← YMFlow.Lib.Resolvent.assoc_dlg' (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wL K) hP (YMFlow.Lib.Resolvent.locP hS) (YMFlow.Lib.Resolvent.cgI K hI).cg, P_mul_P hS]

variable (hX : ‖X‖ = 1) (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0)

include hS hG hI hX hKD in
/-- **`Π(𝒦_f + Q'*Q')Ĩ = Q'*`.** -/
theorem clause7_ii : (PiCirc K X S).mul ((KfQ K W0 X).mul (Itilde K X S Go I)) = (QprimeKer K X).adj := by
  rw [YMFlow.Lib.Resolvent.M_mul_It K W0 hS hG hI hX hKD, YMFlow.Lib.Resolvent.Pi_mul_Qadj K hX hS]

end It

/-! ## `Ĩ₀` -/

section I0

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}
  {S : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)}
  (hS : IsGappedLapInv K X S) (hG : IsGcirc K W0 X S Go) (hI : IsInterp K X I)

include hS hG hI in
/-- The columns of `𝒟_f𝓘₀ - Ĩ𝒟_c` decay. -/
theorem cdZ : YMFlow.Lib.Resolvent.CD (fineLinkSites K.b)
    ((Dker0 (fineX K.b X)).mul (IzeroKer K X) - (Itilde K X S Go I).mul (Dker0 X)) := fun q => by
  rw [YMFlow.Lib.Resolvent.tl_sub]
  exact YMFlow.Lib.Resolvent.vd_sub (YMFlow.Lib.Resolvent.wS_nonneg _)
    (YMFlow.Lib.Resolvent.cd_of_fin (YMFlow.Lib.Resolvent.wS_nonneg _) (YMFlow.Lib.Resolvent.finite_mul_col (YMFlow.Lib.Resolvent.finite_Dker0_col _) (finite_I0_col K X)) q)
    (cd_mul_fin (YMFlow.Lib.Resolvent.wS_nonneg _) (YMFlow.Lib.Resolvent.cdIt K W0 hS hG hI) (YMFlow.Lib.Resolvent.finite_Dker0_col X) q)

include hS hG hI in
/-- **`Ĩ₀` does not depend on the extension** (B:439). -/
theorem clause7_iii (E : TKer N (Pt ℤ) (Pt ℤ)) (hE : E.ExpDecay X (finePtSites K.b) ptSites)
    (hE0 : ∀ n x y, InCoarseZ K.b x → E n x y = 0) :
    Itilde0Of K X (IzeroKer K X + E) S Go I = Itilde0 K X S Go I := by
  have hlE : YMFlow.Lib.Resolvent.Loc (finePtSites K.b) ptSites E := YMFlow.Lib.Resolvent.ll_of_exp hE
  have hDp := (YMFlow.Lib.Resolvent.locDp hS).rd (YMFlow.Lib.Resolvent.wP K)
  have hDE : YMFlow.Lib.Resolvent.CD (fineLinkSites K.b) ((fineD K.b X).mul E) := YMFlow.Lib.Resolvent.CD.mul (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wP K) (YMFlow.Lib.Resolvent.locD K X) (hlE.cd isWt_pt)
  unfold Itilde0 Itilde0Of
  rw [YMFlow.Lib.Resolvent.mul_addF (Dker0_mulSummable _ _) (Dker0_mulSummable _ _), Df_mul_eq K.b X hE0,
    show (Dker0 (fineX K.b X)).mul (IzeroKer K X) + (fineD K.b X).mul E - (Itilde K X S Go I).mul (Dker0 X) =
      ((Dker0 (fineX K.b X)).mul (IzeroKer K X) - (Itilde K X S Go I).mul (Dker0 X)) + (fineD K.b X).mul E by
      abel,
    YMFlow.Lib.Resolvent.mul_addF (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) hDp (cdZ K W0 hS hG hI).cg).mulSummable (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) hDp hDE.cg).mulSummable,
    ← YMFlow.Lib.Resolvent.assoc_dlg' (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wP K) hDp (YMFlow.Lib.Resolvent.locD K X) (hlE.cd isWt_pt).cg, Dp_mul_D hS, YMFlow.Lib.Resolvent.intOne_mul _ hE0]
  abel

variable (hX : ‖X‖ = 1) (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0)

include hX hKD in
/-- **`Q'*𝒟_c = MY`** for `Y = 𝒟_f𝓘₀`. -/
theorem Qadj_mul_Dc : (QprimeKer K X).adj.mul (Dker0 X) =
    (KfQ K W0 X).mul ((Dker0 (fineX K.b X)).mul (IzeroKer K X)) := by
  have hYfin := YMFlow.Lib.Resolvent.finite_mul_col (YMFlow.Lib.Resolvent.finite_Dker0_col (fineX K.b X)) (finite_I0_col K X)
  calc (QprimeKer K X).adj.mul (Dker0 X)
      = (QprimeKer K X).adj.mul ((Dker0 X).mul ((M3.Joint.restrZ K.b).mul (IzeroKer K X))) := by
        rw [restrZ_mul_I0, YMFlow.Lib.Resolvent.mul_one']
    _ = (QprimeKer K X).adj.mul (((Dker0 X).mul (M3.Joint.restrZ K.b)).mul (IzeroKer K X)) := by
        rw [assoc_finR (YMFlow.Lib.Resolvent.nn_finL (finite_Dker0_row X)) (finite_I0_col K X)]
    _ = (QprimeKer K X).adj.mul ((QprimeKer K X).mul ((Dker0 (fineX K.b X)).mul (IzeroKer K X))) := by
        rw [← YMFlow.Lib.Resolvent.clause2_eq K X hX, assoc_finR (YMFlow.Lib.Resolvent.nn_finL (YMFlow.Lib.Resolvent.finite_Q_row K X)) (finite_I0_col K X)]
    _ = ((QprimeKer K X).adj.mul (QprimeKer K X)).mul ((Dker0 (fineX K.b X)).mul (IzeroKer K X)) :=
        (assoc_finR (YMFlow.Lib.Resolvent.nn_finL (YMFlow.Lib.Resolvent.finite_QprimeKer_adj_row K X)) hYfin).symm
    _ = (KfQ K W0 X).mul ((Dker0 (fineX K.b X)).mul (IzeroKer K X)) := by
        unfold KfQ
        rw [YMFlow.Lib.Resolvent.add_mul_of _ _ _ (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hYfin) (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hYfin),
          ← assoc_finR (F := Kker W0.toLocalTerms (fineX K.b X)) (YMFlow.Lib.Resolvent.nn_finR (YMFlow.Lib.Resolvent.finite_Dker0_col _))
            (finite_I0_col K X), hKD, YMFlow.Lib.Resolvent.zero_mul', zero_add]

include hS hG hI hX hKD in
/-- **`𝒟_f𝓘₀ - Ĩ𝒟_c = P(𝒟_f𝓘₀ - 𝓘𝒟_c)`.** -/
theorem Z_eq : (Dker0 (fineX K.b X)).mul (IzeroKer K X) - (Itilde K X S Go I).mul (Dker0 X) =
    ((fineD K.b X).mul (DcircPlus K X S)).mul
      ((Dker0 (fineX K.b X)).mul (IzeroKer K X) - I.mul (Dker0 X)) := by
  have hYfin := YMFlow.Lib.Resolvent.finite_mul_col (YMFlow.Lib.Resolvent.finite_Dker0_col (fineX K.b X)) (finite_I0_col K X)
  have hIDfin := YMFlow.Lib.Resolvent.finite_mul_col (YMFlow.Lib.Resolvent.finite_I_col K X hI) (YMFlow.Lib.Resolvent.finite_Dker0_col X)
  rw [YMFlow.Lib.Resolvent.Itilde_eq, YMFlow.Lib.Resolvent.add_mul_of _ _ _ (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ (YMFlow.Lib.Resolvent.finite_Dker0_col X))
      (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ (YMFlow.Lib.Resolvent.finite_Dker0_col X)),
    assoc_finR (YMFlow.Lib.Resolvent.nn_finR (YMFlow.Lib.Resolvent.finite_QprimeKer_adj_col K X)) (YMFlow.Lib.Resolvent.finite_Dker0_col X), Qadj_mul_Dc K W0 hX hKD,
    ← assoc_finR (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) ((YMFlow.Lib.Resolvent.locGo K W0 hG).rd (YMFlow.Lib.Resolvent.wL K)) (YMFlow.Lib.Resolvent.cdM K W0 hX.le).cg) hYfin,
    YMFlow.Lib.Resolvent.Go_mul_M K W0 hX hKD hS hG, assoc_finR (YMFlow.Lib.Resolvent.nn_finR (YMFlow.Lib.Resolvent.finite_I_col K X hI)) (YMFlow.Lib.Resolvent.finite_Dker0_col X),
    YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hYfin) (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hIDfin), ← YMFlow.Lib.Resolvent.one_sub_Pi K,
    YMFlow.Lib.Resolvent.sub_mul_of TKer.one (PiCirc K X S) ((Dker0 (fineX K.b X)).mul (IzeroKer K X))
      (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row) (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ hYfin), YMFlow.Lib.Resolvent.one_mul']
  abel

include hS hG hI hX hKD in
/-- **`𝒟_fĨ₀ = Ĩ𝒟_c`** (B:434-437). -/
theorem clause7_iv : (Dker0 (fineX K.b X)).mul (Itilde0 K X S Go I) = (Itilde K X S Go I).mul (Dker0 X) := by
  have hWfin := finite_sub_col (YMFlow.Lib.Resolvent.finite_mul_col (YMFlow.Lib.Resolvent.finite_Dker0_col (fineX K.b X)) (finite_I0_col K X))
    (YMFlow.Lib.Resolvent.finite_mul_col (YMFlow.Lib.Resolvent.finite_I_col K X hI) (YMFlow.Lib.Resolvent.finite_Dker0_col X))
  have hW := YMFlow.Lib.Resolvent.cd_of_fin (YMFlow.Lib.Resolvent.wS_nonneg (N := N) (dS := fineLinkSites K.b)) hWfin
  have hPW := YMFlow.Lib.Resolvent.CD.mul (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.locP hS) hW
  unfold Itilde0 Itilde0Of
  rw [YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (Dker0_mulSummable _ _) (Dker0_mulSummable _ _), Z_eq K W0 hS hG hI hX hKD,
    Df_mul_eq K.b X (fun n x s hx => mul_row_zero _ _ _ (fun m w => Dp_rows hS m x w hx) n s),
    ← YMFlow.Lib.Resolvent.assoc_dlg' (YMFlow.Lib.Resolvent.wP K) (YMFlow.Lib.Resolvent.wL K) ((YMFlow.Lib.Resolvent.locD K X).rd (YMFlow.Lib.Resolvent.wL K)) (YMFlow.Lib.Resolvent.locDp hS) hPW.cg,
    ← YMFlow.Lib.Resolvent.assoc_dlg' (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wL K) ((YMFlow.Lib.Resolvent.locP hS).rd (YMFlow.Lib.Resolvent.wL K)) (YMFlow.Lib.Resolvent.locP hS) hW.cg, P_mul_P hS,
    ← Z_eq K W0 hS hG hI hX hKD, sub_sub_cancel]

end I0

end YMFlow.M3.Proofs.Joint
