module

public import YMFlow.M3.Proofs.Joint.PairM
public import YMFlow.M3.Proofs.Joint.Schur
public import YMFlow.Lib.Resolvent.RX3

/-!
# x.joint, helper: the pair (e.plus)

`(𝒢₊, 𝒩₊)` is a pair on the joint space (B:440-449): `𝒦Ξ_c = (0, 𝒦_c)`, so `𝒢₊𝒦 = (Π, -𝒢∘Q'*; 0, 0) + Ξ_c(0, 𝒢_c𝒦_c)`,
and `𝒟𝒩₊` is the complement by `𝒟_fĨ₀ = Ĩ𝒟_c`, `Ĩ₀φ|_{ℤ⁴} = φ` and the pair of l.kernels on the coarse lattice.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N} {J : JointData N}

/-- Clause (4) as a hypothesis on the coarse families at one length. -/
structure Coarse (X : Lie N) (Gc : TKer N (Link ℤ) (Link ℤ)) (Nc : TKer N (Pt ℤ) (Link ℤ)) : Prop where
  ga : Gc.adj = Gc
  g : Gp X K.b .coarseL .coarseL Gc
  n : Gp X K.b .coarseP .coarseL Nc
  gk : Gc.MulSummable (Kker W0.toLocalTerms X)
  e1 : Gc.mul (Kker W0.toLocalTerms X) + (Dker0 X).mul Nc = TKer.one
  e2 : Nc.mul (Dker0 X) = TKer.one

theorem coarse_of (hF : IsFundSol W0.toLocalTerms X J.Gc J.Sc) {R : ℝ} (hR : 2 ≤ R) :
    Coarse K W0 X (J.Gc R) ((J.Sc R).mul (Dker0 X).adj) := by
  obtain ⟨a1, -, m1, m2, p1, p2, -, -, -, -, -, -, gk, -, -, -, -, e2, e1, i1, i2, c1, c2, -, -⟩ := hF.1 R hR
  have hb := oneLeb K
  have hS : Gp X K.b .coarseP .coarseP (J.Sc R) := gp_of_fund m2 c2 i2 p2
  have hD : Gs X K.b .coarseL .coarseP (Dker0 X) := ⟨gd_Dc hb, Lib.Resolvent.D_inv X⟩
  refine ⟨?_, gp_of_fund m1 c1 i1 p1, hS.mul_gs hb (hD.adj hb), gk, e1, e2⟩
  funext n e e'
  show (J.Gc R n e' e).transpose = J.Gc R n e e'
  rw [a1, Matrix.transpose_transpose]

variable {K W0} (h : YMFlow.Lib.Resolvent.Gap7 K W0 X J)
include h

theorem Gap7.it : Gs X K.b .fineL .coarseL (J.Itil K X) := ⟨(Mems.It (hm := h.hm)) h.hX h.hJ.2.2, (Mems.Iti (hm := h.hm)) h.hX h.hJ.2.2⟩

theorem Gap7.i0 : Gs X K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I) :=
  ⟨(Mems.I0 (hm := h.hm)) h.hX h.hJ.2.2, (Mems.I0i (hm := h.hm)) W0 h.hX h.hJ.2.2 h.hJ.1 h.hJ.2.1⟩

theorem Gap7.dp : Gs X K.b .fineP .fineL (DcircPlus K X J.So) := ⟨(Mems.Dp (hm := h.hm)), (Mems.Dpi (hm := h.hm))⟩

theorem Gap7.xiC : Gs X K.b .joint .coarseL (XiC (J.Itil K X)) := (Gap7.it (h := h)).jcol (Gs.one (oneLeb K) .coarseL)

theorem Gap7.interp : Gs X K.b .fineL .coarseL J.I := ⟨gd_interp K h.hJ.2.2, h.hJ.2.2.2.2.2.1⟩

theorem Gap7.kj_adj : (jointKker K W0 X).adj = jointKker K W0 X := by
  rw [(YMFlow.Lib.Resolvent.clause1 K W0 X h.hX).2, jblock_adj, YMFlow.Lib.Resolvent.M_adj K W0 h.hX.le, adj_neg', adj_neg', YMFlow.Lib.Resolvent.adj_one,
    YMFlow.Lib.SUChart.adj_adj_Compositions]

theorem Gap7.gs_Q : Gs X K.b .coarseL .fineL (QprimeKer K X) := ⟨gd_Q K h.hX, Q_inv K h.hX⟩

theorem Gap7.gs_G : Gs X K.b .fineL .fineL J.Go := ⟨h.hm.G, h.hm.Gi⟩

theorem Gap7.kc_adj : (Kker W0.toLocalTerms X).adj = Kker W0.toLocalTerms X := by
  have hb := oneLeb K
  have e : (TKer.one + -(QprimeKer K X).mul (J.Go.mul (QprimeKer K X).adj)).adj =
      TKer.one + -(QprimeKer K X).mul (J.Go.mul (QprimeKer K X).adj) := by
    rw [YMFlow.Lib.Resolvent.adj_add', adj_neg', YMFlow.Lib.Resolvent.adj_one, YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_mul_Kernels,
      YMFlow.Lib.SUChart.adj_adj_Compositions, YMFlow.Lib.Resolvent.Go_adj K W0 h.hJ.2.1,
      assoc_pss hb ((Gap7.gs_Q (h := h)).gp hb) (Gap7.gs_G (h := h)) ((Gap7.gs_Q (h := h)).adj hb)]
  rw [← sub_eq_add_neg, h.hv] at e
  exact e

/-- `Ξ_c*𝒦 = (0, 𝒦_c)`. -/
theorem Gap7.xi_k : (XiC (J.Itil K X)).adj.mul (jointKker K W0 X) = TKer.jrow 0 (Kker W0.toLocalTerms X) := by
  have e := congrArg TKer.adj h.k_xi
  rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, (Gap7.kj_adj (h := h)), jcol_adj, YMFlow.Lib.Resolvent.adj_zero', (Gap7.kc_adj (h := h))] at e

theorem Gap7.gs_M : Gs X K.b .fineL .fineL (KfQ K W0 X) := ⟨gd_KfQ K W0 h.hX, KfQ_inv K W0 h.hX⟩

/-- `𝒦` is local on the joint space. -/
theorem Gap7.gs_Kj : Gs X K.b .joint .joint (jointKker K W0 X) := by
  have hb := oneLeb K
  have hQ := (Gap7.gs_Q (h := h))
  have hn : Gs X K.b .coarseL .fineL (-QprimeKer K X) := by
    rw [← zero_sub]; exact Gs.zero.sub hQ
  have hn' : Gs X K.b .fineL .coarseL (-(QprimeKer K X).adj) := by
    rw [← zero_sub]; exact Gs.zero.sub (hQ.adj hb)
  rw [(YMFlow.Lib.Resolvent.clause1 K W0 X h.hX).2, jblock_eq_jcol]
  exact ((Gap7.gs_M (h := h)).jrow hb hn').jcol (hn.jrow hb (Gs.one hb .coarseL))

/-! ## `𝒢₊𝒦` -/

variable {Gc : TKer N (Link ℤ) (Link ℤ)} {Nc : TKer N (Pt ℤ) (Link ℤ)} (hc : Coarse K W0 X Gc Nc)

theorem Gap7.go_mul_kj : (TKer.jblock J.Go 0 0 0).mul (jointKker K W0 X) =
    TKer.jblock (PiCirc K X J.So) (-J.Go.mul (QprimeKer K X).adj) 0 0 := by
  have hb := oneLeb K
  rw [(YMFlow.Lib.Resolvent.clause1 K W0 X h.hX).2, jblock_mul_jblock _ _ _ _ _ _ _ _ ((Gd.nn (hF := (Gap7.gs_G (h := h)).d)) hb (Gap7.gs_M (h := h)).d).mulSummable
    (mulSummable_zero_left _) (mulSummable_neg_right (YMFlow.Lib.Resolvent.mulSummable_Qadj K X _)) (mulSummable_zero_left _)
    (mulSummable_zero_left _) (mulSummable_zero_left _) (mulSummable_zero_left _) (mulSummable_zero_left _),
    YMFlow.Lib.Resolvent.Go_mul_M K W0 h.hX h.hKD h.hJ.1 h.hJ.2.1]
  simp only [YMFlow.Lib.Resolvent.zero_mul', add_zero, mul_neg', neg_zero]

include hc

theorem Gap7.gp_G : Gp X K.b .joint .joint (Gplus J.Go (J.Itil K X) Gc) :=
  have hb := oneLeb K
  (((Gap7.gs_G (h := h)).blockF hb).gp hb).add hb ((Gap7.xiC (h := h)).mul_gp hb (hc.g.mul_gs hb ((Gap7.xiC (h := h)).adj hb)))

theorem Gap7.gplus_mul : (Gplus J.Go (J.Itil K X) Gc).mul (jointKker K W0 X) =
    TKer.jblock (PiCirc K X J.So) (-J.Go.mul (QprimeKer K X).adj + (J.Itil K X).mul (Gc.mul (Kker W0.toLocalTerms X)))
      0 (Gc.mul (Kker W0.toLocalTerms X)) := by
  have hb := oneLeb K
  have hg := hc.g.mul_gs hb ((Gap7.xiC (h := h)).adj hb)
  unfold Gplus
  rw [YMFlow.Lib.Resolvent.add_mul_of _ _ _ (((Gd.nn (hF := ((Gap7.gs_G (h := h)).blockF hb).d)) hb (Gap7.gs_Kj (h := h)).d).mulSummable)
      (((Gap7.xiC (h := h)).mul_gp hb hg).nn_gs hb (Gap7.gs_Kj (h := h))).mulSummable, (Gap7.go_mul_kj (h := h)),
    assoc_sps hb (Gap7.xiC (h := h)) hg (Gap7.gs_Kj (h := h)), assoc_pss hb hc.g ((Gap7.xiC (h := h)).adj hb) (Gap7.gs_Kj (h := h)), (Gap7.xi_k (h := h)), mul_jrow, YMFlow.Lib.Resolvent.mul_zero']
  unfold XiC
  rw [jcol_mul_jrow, jblock_add]
  simp only [add_zero, zero_add, YMFlow.Lib.Resolvent.mul_zero', YMFlow.Lib.Resolvent.one_mul']

theorem Gap7.gplus_adj : (Gplus J.Go (J.Itil K X) Gc).adj = Gplus J.Go (J.Itil K X) Gc := by
  have hb := oneLeb K
  unfold Gplus
  rw [YMFlow.Lib.Resolvent.adj_add', jblock_adj, YMFlow.Lib.Resolvent.Go_adj K W0 h.hJ.2.1, YMFlow.Lib.SUChart.adj_mul_Kernels,
    YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.SUChart.adj_adj_Compositions, hc.ga,
    assoc_sps hb (Gap7.xiC (h := h)) hc.g ((Gap7.xiC (h := h)).adj hb)]
  simp only [YMFlow.Lib.Resolvent.adj_zero']

/-! ## `𝒟𝒩₊` -/

omit hc

theorem Gap7.r_dp : (M3.Joint.restrZ K.b).mul (DcircPlus K X J.So) = 0 := by
  rw [restrZ_mul]
  funext n y e
  exact Dp_rows h.hJ.1 n _ e fun i => ⟨y i, rfl⟩

omit h in
theorem i0_row (hS : IsGappedLapInv K X J.So) :
    (M3.Joint.restrZ K.b).mul (Itilde0 K X J.So J.Go J.I) = TKer.one := by
  rw [restrZ_mul]
  funext n y y'
  exact Itilde0_coarseZ K X _ _ _ hS.1 n y y'

/-- The second component of `𝒩₊`. -/
theorem Gap7.gp_Y (hc : Coarse K W0 X Gc Nc) : Gp X K.b .fineP .coarseL
    (-((DcircPlus K X J.So).mul J.I) + (Itilde0 K X J.So J.Go J.I).mul Nc) := by
  have hb := oneLeb K
  have e : Gs X K.b .fineP .coarseL (-((DcircPlus K X J.So).mul J.I)) := by
    rw [← zero_sub]; exact Gs.zero.sub ((Gap7.dp (h := h)).mul hb (Gap7.interp (h := h)))
  exact (e.gp hb).add hb ((Gap7.i0 (h := h)).mul_gp hb hc.n)

theorem Gap7.gp_N (hc : Coarse K W0 X Gc Nc) : Gp X K.b .fineP .joint (Nplus K X J.So J.Go J.I Nc) :=
  ((Gap7.dp (h := h)).gp (oneLeb K)).jrow (oneLeb K) ((Gap7.gp_Y (h := h)) hc)

include hc

theorem Gap7.df_y : (Dker0 (fineX K.b X)).mul
    (-((DcircPlus K X J.So).mul J.I) + (Itilde0 K X J.So J.Go J.I).mul Nc) =
    -((fineD K.b X).mul (DcircPlus K X J.So)).mul J.I + (J.Itil K X).mul ((Dker0 X).mul Nc) := by
  have hb := oneLeb K
  have e1 : (Dker0 (fineX K.b X)).mul (DcircPlus K X J.So) = (fineD K.b X).mul (DcircPlus K X J.So) :=
    Df_mul_eq K.b X (Dp_rows h.hJ.1)
  have e2 : (Dker0 (fineX K.b X)).mul (Itilde0 K X J.So J.Go J.I) = (J.Itil K X).mul (Dker0 X) :=
    clause7_iv K W0 h.hJ.1 h.hJ.2.1 h.hJ.2.2 h.hX h.hKD
  rw [YMFlow.Lib.Resolvent.mul_addF (Dker0_mulSummable _ _) (Dker0_mulSummable _ _), mul_neg',
    ← assoc_ssp hb (gs_Df K) (Gap7.dp (h := h)) ((Gap7.interp (h := h)).gp hb), e1, ← assoc_ssp hb (gs_Df K) (Gap7.i0 (h := h)) hc.n, e2,
    assoc_ssp hb (Gap7.it (h := h)) ⟨gd_Dc hb, Lib.Resolvent.D_inv X⟩ hc.n]

theorem Gap7.dcr_y : ((Dker0 X).mul (M3.Joint.restrZ K.b)).mul
    (-((DcircPlus K X J.So).mul J.I) + (Itilde0 K X J.So J.Go J.I).mul Nc) = (Dker0 X).mul Nc := by
  have hb := oneLeb K
  have hr := finite_restrZ_row (N := N) K.b
  have e : (M3.Joint.restrZ K.b).mul (-((DcircPlus K X J.So).mul J.I) + (Itilde0 K X J.So J.Go J.I).mul Nc) = Nc := by
    rw [YMFlow.Lib.Resolvent.mul_addF (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ hr) (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ hr), mul_neg',
      ← assoc_finL hr ((Gd.nn (hF := (Gap7.dp (h := h)).d)) hb (Gap7.interp (h := h)).d), (Gap7.r_dp (h := h)), ← assoc_finL hr ((Gap7.i0 (h := h)).nn_gp hb hc.n), i0_row h.hJ.1,
      YMFlow.Lib.Resolvent.zero_mul', YMFlow.Lib.Resolvent.one_mul', neg_zero, zero_add]
  rw [assoc_finL (finite_Dker0_row X) (YMFlow.Lib.Resolvent.nn_finL hr), e]

/-- **`𝒢₊𝒦 + 𝒟𝒩₊ = 1`.** -/
theorem Gap7.plus_one : (Gplus J.Go (J.Itil K X) Gc).mul (jointKker K W0 X) +
    (jointDker K.b X (l := 0) ![]).mul (Nplus K X J.So J.Go J.I Nc) = TKer.one := by
  have hb := oneLeb K
  have hr := finite_restrZ_row (N := N) K.b
  have e1 : (Dker0 (fineX K.b X)).mul (DcircPlus K X J.So) = (fineD K.b X).mul (DcircPlus K X J.So) :=
    Df_mul_eq K.b X (Dp_rows h.hJ.1)
  have e2 : ((Dker0 X).mul (M3.Joint.restrZ K.b)).mul (DcircPlus K X J.So) = 0 := by
    rw [assoc_finL (finite_Dker0_row X) (YMFlow.Lib.Resolvent.nn_finL hr), (Gap7.r_dp (h := h)), YMFlow.Lib.Resolvent.mul_zero']
  have e3 : (J.Itil K X).mul (Gc.mul (Kker W0.toLocalTerms X)) + (J.Itil K X).mul ((Dker0 X).mul Nc) =
      J.Itil K X := by
    have hD : Gs X K.b .coarseL .coarseP (Dker0 X) := ⟨gd_Dc hb, Lib.Resolvent.D_inv X⟩
    have hk : Gc.mul (Kker W0.toLocalTerms X) = TKer.one - (Dker0 X).mul Nc := eq_sub_of_add_eq hc.e1
    have s2 := ((Gap7.it (h := h)).nn_gp hb (hD.mul_gp hb hc.n)).mulSummable
    rw [hk, YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ YMFlow.Lib.Resolvent.finite_one_col) s2, YMFlow.Lib.Resolvent.mul_one', sub_add_cancel]
  have e4 : J.Itil K X = J.Go.mul (QprimeKer K X).adj +
      ((fineD K.b X).mul (DcircPlus K X J.So)).mul J.I := YMFlow.Lib.Resolvent.Itilde_eq K
  unfold Nplus
  rw [(Gap7.gplus_mul (h := h)) hc, YMFlow.Lib.Ward.jointDker_eq, jcol_mul_jrow, (Gap7.df_y (h := h)) hc, (Gap7.dcr_y (h := h)) hc, e1, e2, jblock_add,
    one_eq_jblock, hc.e1, add_zero]
  congr 1
  · unfold PiCirc; exact sub_add_cancel _ _
  · calc _ = ((J.Itil K X).mul (Gc.mul (Kker W0.toLocalTerms X)) + (J.Itil K X).mul ((Dker0 X).mul Nc)) -
          (J.Go.mul (QprimeKer K X).adj + ((fineD K.b X).mul (DcircPlus K X J.So)).mul J.I) := by abel
      _ = 0 := by rw [e3, ← e4, sub_self]

/-! ## `𝒩₊𝒟` -/

omit hc in
/-- `𝒟∘⁺Ĩ = 𝒟∘⁺𝓘`. -/
theorem Gap7.dp_it : (DcircPlus K X J.So).mul (J.Itil K X) = (DcircPlus K X J.So).mul J.I := by
  have hb := oneLeb K
  have hf : Gs X K.b .fineL .fineP (fineD K.b X) := ⟨gd_fineD hb, fineD_inv K.b X⟩
  have e0 : (DcircPlus K X J.So).mul ((fineD K.b X).mul (DcircPlus K X J.So)) = DcircPlus K X J.So := by
    rw [← assoc_ssp hb (Gap7.dp (h := h)) hf ((Gap7.dp (h := h)).gp hb), Dp_mul_D h.hJ.1, YMFlow.Lib.Resolvent.intOne_mul _ (Dp_rows h.hJ.1)]
  have e1 : (TKer.one - PiCirc K X J.So).mul (J.Itil K X) = (TKer.one - PiCirc K X J.So).mul J.I :=
    clause7_i K W0 h.hJ.1 h.hJ.2.1 h.hJ.2.2
  rw [YMFlow.Lib.Resolvent.one_sub_Pi] at e1
  have e2 := congrArg (TKer.mul (DcircPlus K X J.So)) e1
  rwa [← assoc_ssp hb (Gap7.dp (h := h)) (hf.mul hb (Gap7.dp (h := h))) ((Gap7.it (h := h)).gp hb), ← assoc_ssp hb (Gap7.dp (h := h)) (hf.mul hb (Gap7.dp (h := h))) ((Gap7.interp (h := h)).gp hb),
    e0] at e2

omit h hc in
theorem finite_restrZ_col (K : Construction N ε) (x : Pt ℤ) :
    {y | ∃ a, M3.Joint.restrZ (N := N) K.b a y x ≠ 0}.Finite := by
  refine ((Set.finite_singleton x).preimage
    (YMFlow.Lib.Misc.coarseZ_injective (b := K.b) (by have := YMFlow.Lib.Resolvent.hb0 K; omega)).injOn).subset fun y ⟨a, ha⟩ => ?_
  by_contra hne
  exact ha (by simp only [M3.Joint.restrZ]; rw [if_neg fun h' => hne h'.2.symm])

omit h hc in
theorem gs_R (K : Construction N ε) : Gs X K.b .coarseP .fineP (M3.Joint.restrZ K.b : TKer N (Pt ℤ) (Pt ℤ)) := by
  refine ⟨gd_restrZ (oneLeb K), fun n y x => ?_⟩
  show ((1 : ℝ) * 1) • M3.Joint.restrZ K.b n (-y) (-x) = _
  have e : coarseZ K.b (-y) = -coarseZ K.b y := funext fun i => by simp [coarseZ]
  simp only [M3.Joint.restrZ, e, neg_inj, one_mul, one_smul]

omit h hc in
/-- `1 - Ĩ₀(·|_{ℤ⁴})` has internal values. -/
theorem one_sub_W (hS : IsGappedLapInv K X J.So) (n : Fin 3) (x s : Pt ℤ) (hx : InCoarseZ K.b x) :
    (TKer.one - (Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b) : TKer N (Pt ℤ) (Pt ℤ)) n x s = 0 := by
  obtain ⟨z, rfl⟩ : ∃ z, x = coarseZ K.b z := by
    choose z hz using hx
    exact ⟨z, funext hz⟩
  have e1 : (M3.Joint.restrZ K.b).mul ((Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b)) =
      (M3.Joint.restrZ K.b : TKer N (Pt ℤ) (Pt ℤ)) := by
    rw [← assoc_finL (finite_restrZ_row K.b) (YMFlow.Lib.Resolvent.nn_finR (finite_restrZ_col K)), i0_row hS, YMFlow.Lib.Resolvent.one_mul']
  have e2 := congrFun (congrFun (congrFun e1 n) z) s
  rw [restrZ_mul] at e2
  show (TKer.one : TKer N (Pt ℤ) (Pt ℤ)) n (coarseZ K.b z) s -
    ((Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b)) n (coarseZ K.b z) s = 0
  have e3 : ((Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b)) n (coarseZ K.b z) s =
    M3.Joint.restrZ K.b n z s := e2
  rw [e3]
  simp only [TKer.one, M3.Joint.restrZ, eq_comm (a := s), sub_self]

omit hc in
/-- `𝒟∘⁺𝒟_f(1 - Ĩ₀(·|_{ℤ⁴})) = 1 - Ĩ₀(·|_{ℤ⁴})`. -/
theorem Gap7.dp_df : (DcircPlus K X J.So).mul (Dker0 (fineX K.b X)) - (DcircPlus K X J.So).mul
    ((Dker0 (fineX K.b X)).mul ((Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b))) =
      TKer.one - (Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b) := by
  have hb := oneLeb K
  have hf : Gs X K.b .fineL .fineP (fineD K.b X) := ⟨gd_fineD hb, fineD_inv K.b X⟩
  have hW := (Gap7.i0 (h := h)).mul hb (gs_R (X := X) K)
  have h0 := one_sub_W (J := J) h.hJ.1
  have hd := gs_Df (X := X) K
  have e1 : (DcircPlus K X J.So).mul (Dker0 (fineX K.b X)) - (DcircPlus K X J.So).mul
      ((Dker0 (fineX K.b X)).mul ((Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b))) =
      (DcircPlus K X J.So).mul ((Dker0 (fineX K.b X)).mul
        (TKer.one - (Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b))) := by
    rw [YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (Dker0_mulSummable _ _) (Dker0_mulSummable _ _), YMFlow.Lib.Resolvent.mul_one',
      YMFlow.Lib.Resolvent.mul_sub_of _ _ _ ((Gd.nn (hF := (Gap7.dp (h := h)).d)) hb hd.d).mulSummable ((Gd.nn (hF := (Gap7.dp (h := h)).d)) hb (hd.mul hb hW).d).mulSummable]
  rw [e1, Df_mul_eq K.b X h0, ← assoc_ssp hb (Gap7.dp (h := h)) hf (((Gs.one hb .fineP).sub hW).gp hb), Dp_mul_D h.hJ.1,
    YMFlow.Lib.Resolvent.intOne_mul _ h0]

/-- **`𝒩₊𝒟 = 1`.** -/
theorem Gap7.plus_nd : (Nplus K X J.So J.Go J.I Nc).mul (jointDker K.b X (l := 0) ![]) = TKer.one := by
  have hb := oneLeb K
  have hd := gs_Df (X := X) K
  have hD : Gs X K.b .coarseL .coarseP (Dker0 X) := ⟨gd_Dc hb, Lib.Resolvent.D_inv X⟩
  have hR := gs_R (X := X) K
  have hDR := hD.mul hb hR
  have e2 : (Dker0 (fineX K.b X)).mul (Itilde0 K X J.So J.Go J.I) = (J.Itil K X).mul (Dker0 X) :=
    clause7_iv K W0 h.hJ.1 h.hJ.2.1 h.hJ.2.2 h.hX h.hKD
  have k1 : ((DcircPlus K X J.So).mul J.I).mul ((Dker0 X).mul (M3.Joint.restrZ K.b)) = (DcircPlus K X J.So).mul
      ((Dker0 (fineX K.b X)).mul ((Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b))) := by
    rw [← (Gap7.dp_it (h := h)), assoc_ssp hb (Gap7.dp (h := h)) (Gap7.it (h := h)) (hDR.gp hb), ← assoc_ssp hb (Gap7.it (h := h)) hD (hR.gp hb), ← e2,
      assoc_ssp hb hd (Gap7.i0 (h := h)) (hR.gp hb)]
  have k2 : ((Itilde0 K X J.So J.Go J.I).mul Nc).mul ((Dker0 X).mul (M3.Joint.restrZ K.b)) =
      (Itilde0 K X J.So J.Go J.I).mul (M3.Joint.restrZ K.b) := by
    rw [assoc_sps hb (Gap7.i0 (h := h)) hc.n hDR, ← assoc_pss hb hc.n hD hR, hc.e2, YMFlow.Lib.Resolvent.one_mul']
  have s1 := ((Gd.nn (hF := ((Gap7.dp (h := h)).mul hb (Gap7.interp (h := h))).d)) hb hDR.d).mulSummable
  have s2 := (((Gap7.i0 (h := h)).mul_gp hb hc.n).nn_gs hb hDR).mulSummable
  unfold Nplus
  rw [YMFlow.Lib.Ward.jointDker_eq, jrow_mul_jcol _ _ _ _ ((Gd.nn (hF := (Gap7.dp (h := h)).d)) hb hd.d).mulSummable
      (((Gap7.gp_Y (h := h)) hc).nn_gs hb hDR).mulSummable, YMFlow.Lib.Resolvent.add_mul_of _ _ _ (YMFlow.Lib.Resolvent.mulSummable_neg s1) s2, YMFlow.Lib.Resolvent.neg_mul', k1, k2,
    ← add_assoc, ← sub_eq_add_neg, (Gap7.dp_df (h := h)), sub_add_cancel]

omit h hc in
theorem gs_Dj (K : Construction N ε) : Gs X K.b .joint .fineP (jointDker K.b X (l := 0) ![]) := by
  rw [YMFlow.Lib.Ward.jointDker_eq]
  exact (gs_Df K).jcol ((⟨gd_Dc (oneLeb K), Lib.Resolvent.D_inv X⟩ : Gs X K.b .coarseL .coarseP (Dker0 X)).mul (oneLeb K) (gs_R K))

omit hc in
/-- **(e.plus) is a pair on the joint space.** -/
theorem Gap7.pair_plus (hF : IsFundSol W0.toLocalTerms X J.Gc J.Sc) {R : ℝ} (hR : 2 ≤ R) :
    IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b) (jointKker K W0 X)
      (jointDker K.b X (l := 0) ![]) TKer.one (J.pairPlus K X R).1 (J.pairPlus K X R).2 := by
  have hb := oneLeb K
  have hc := coarse_of K W0 hF hR
  have g := (Gap7.gp_G (h := h)) hc
  have n := (Gap7.gp_N (h := h)) hc
  have hD := gs_Dj (X := X) K
  refine ⟨fun n e e' => ?_, g.mag, g.col, g.inv, poly_of_gg g.gr, n.mag, n.col, n.inv, poly_of_gg n.gr,
    (g.nn_gs hb (Gap7.gs_Kj (h := h))).mulSummable, (hD.nn_gp hb n).mulSummable, (n.nn_gs hb hD).mulSummable,
    YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row, (Gap7.plus_one (h := h)) hc, (Gap7.plus_nd (h := h)) hc, YMFlow.Lib.Resolvent.one_mul' _⟩
  exact (congrFun (congrFun (congrFun ((Gap7.gplus_adj (h := h)) hc) n) e') e).symm

end YMFlow.M3.Proofs.Joint
