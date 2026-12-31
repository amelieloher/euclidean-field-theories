module

public import YMFlow.M3.Proofs.Joint.Sch
public import YMFlow.M3.Proofs.Joint.Gal5

/-!
# x.joint, helper: `Ξ_c*𝒦Ξ_c = 𝒦_c` (B:449)

`𝒥 = G̃q̃*` with `G̃ = I𝒞I*` (`Jop_eq`), and `(𝒦̃ + q̃*q̃)𝒥 = q̃*` on the free links. On the links the difference of the two sides is a
field on the tree, orthogonal to the internal gradients, so it is zero (`tree_ker`): `MZ = Q'*` for `Z` = `𝒥` in the transport
coordinates. Then `Q'𝒢∘Q'* = Q'𝒢∘MZ = Q'Z = 1 - 𝒦_c` by l.fixedfield (ii) (`clause7_v`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Misc YMFlow.Lib.SUChart YMFlow.Lib.Graphs

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The bounds of `I`, `I*` -/

theorem kbt_injI (b : ℕ) : KBt (injI b N).toC := fun n => by
  refine ⟨1, 1, 0, one_pos, zero_le_one, fun y y' i j => ?_⟩
  rw [TKernel.toC, KernelM.toC, Matrix.map_apply, Complex.norm_real, pow_zero, mul_one, one_mul, one_mul]
  unfold injI
  split_ifs with h
  · obtain ⟨-, rfl, -⟩ := h
    simp [YMFlow.Lib.LatticeSym.pdist_self']
  · simp [Real.exp_nonneg]

theorem kbt_injIstar (b : ℕ) : KBt (injIstar b N).toC := fun n => by
  refine ⟨1, 1, 0, one_pos, zero_le_one, fun y y' i j => ?_⟩
  rw [TKernel.toC, KernelM.toC, Matrix.map_apply, Complex.norm_real, pow_zero, mul_one, one_mul, one_mul]
  show ‖injI b N n y' y j i‖ ≤ _
  unfold injI
  split_ifs with h
  · obtain ⟨-, rfl, -⟩ := h
    simp [YMFlow.Lib.LatticeSym.pdist_self']
  · simp [Real.exp_nonneg]

/-! ## The operators of Section 11 -/

section Two
variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- `𝒦̃ + q̃*q̃`. -/
def P2 : TKernel (CellIdx K.b N) (CellIdx K.b N) := Ktilde K.b W0 X + (qPrime K X).adj.mul (qPrime K X)

/-- `I𝒞I*`. -/
def G2 : TKernel (CellIdx K.b N) (CellIdx K.b N) := (injI K.b N).mul ((Cop K W0 X).mul (injIstar K.b N))

theorem kbt_mul {ι κ μ : Type} [Fintype κ] {O : TKernel ι κ} {O' : TKernel κ μ} (h : KBt O.toC) (h' : KBt O'.toC) :
    KBt (O.mul O').toC := by
  rw [toC_mul h h']; exact KBt_cmul h h'

theorem cov_P2 (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) :
    M2.IsCov (M2.adCell X K.b) (M2.adCell X K.b) (P2 K W0 X) :=
  isCov_add (isCov_Ktilde K.b K.b_pos W0 X) (isCov_mul (isCov_adj (YMFlow.Lib.Taylor.adCell_transpose X 1)
    (YMFlow.Lib.Taylor.adCell_transpose X K.b) (isCov_qPrime K hI X hX)) (isCov_qPrime K hI X hX))

theorem rep_q : Rep 1 K.b (qtL K X) (qPrime K X) := fun _ _ _ _ _ => rfl

theorem rep_K : Rep K.b K.b (KtL K.b W0.toLocalTerms X) (Ktilde K.b W0 X) := fun _ _ _ _ _ => rfl

theorem rep_Kc : Rep 1 1 (KcL W0.toLocalTerms X) (Kcoarse W0 X) := fun _ _ _ _ _ => rfl

theorem kbt_q (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) : KBt (qPrime K X).toC ∧ KBt (qPrime K X).adj.toC :=
  ⟨isCov_kbt (isCov_qPrime K hI X hX), isCov_kbt (isCov_adj (YMFlow.Lib.Taylor.adCell_transpose X 1)
    (YMFlow.Lib.Taylor.adCell_transpose X K.b) (isCov_qPrime K hI X hX))⟩

theorem rep_P2 (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) :
    Rep K.b K.b (KtL K.b W0.toLocalTerms X + (qtL K X).adj.mul (qtL K X)) (P2 K W0 X) :=
  (rep_K K W0 X).add ((rep_q K X).adj.mul one_pos (rep_q K X) (kbt_q K X hI hX).2 (kbt_q K X hI hX).1)

variable {X}

/-- `𝒦̃ + q̃*q̃ = TMT*`. -/
theorem Pt_eq (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) :
    KtL K.b W0.toLocalTerms X + (qtL K X).adj.mul (qtL K X) =
      (rot X (rF K.b)).mul ((KfQ K W0 X).mul (rot X (-rF K.b))) := by
  have hw := YMFlow.Lib.Resolvent.wL (N := N) K
  have hl : IsWt (wS (N := N) linkSites) := isWt_link
  have hT := loc_rF K.b_pos X
  have hT' := loc_rot_neg hT
  have hc := loc_theta X
  have hc' := loc_rot_neg hc
  have hQ : YMFlow.Lib.Resolvent.Loc linkSites (fineLinkSites K.b) (QprimeKer K X) := (Gd.loc (h := (gd_Q K hX)))
  have hM : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) (KfQ K W0 X) := (Gd.loc (h := (gd_KfQ K W0 hX)))
  have hKf : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) (Kker W0.toLocalTerms (fineX K.b X)) := by
    have := (Loc.sub (hF := hM)) hw hw (YMFlow.Lib.Resolvent.Loc.mul hw hl hw hQ.adj hQ)
    unfold KfQ at this
    rwa [add_sub_cancel_right] at this
  have hQT := YMFlow.Lib.Resolvent.Loc.mul hl hw hw hQ hT'
  have e1 : (qtL K X).adj.mul (qtL K X) =
      (rot X (rF K.b)).mul (((QprimeKer K X).adj.mul (QprimeKer K X)).mul (rot X (-rF K.b))) := by
    rw [qtL_eq K X hX hI, adj_mul_Kernels, adj_mul_Kernels, rot_adj, rot_adj, neg_neg,
      lassoc hw hl hl hw (YMFlow.Lib.Resolvent.Loc.mul hw hw hl hT hQ.adj) hc' (YMFlow.Lib.Resolvent.Loc.mul hl hl hw hc hQT),
      ← lassoc hl hl hl hw hc' hc hQT, rot_neg_mul, YMFlow.Lib.Resolvent.one_mul', lassoc hw hw hl hw hT hQ.adj hQT,
      lassoc hw hl hw hw hQ.adj hQ hT']
  have nn : ∀ {F G : TKer N (Link ℤ) (Link ℤ)}, YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) F →
      YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) G → F.MulSummable G := fun hF hG =>
    (YMFlow.Lib.Resolvent.nn_dg hw (hF.rd hw) (hG.cd hw).cg).mulSummable
  rw [e1, KtL_eq K.b W0.toLocalTerms (YMFlow.Lib.Resolvent.norm_fineX_le_of (YMFlow.Lib.Resolvent.hb0 K) hX.le)]
  unfold KfQ
  rw [YMFlow.Lib.Resolvent.add_mul_of _ _ _ (nn hKf hT') (nn (YMFlow.Lib.Resolvent.Loc.mul hw hl hw hQ.adj hQ) hT'),
    YMFlow.Lib.Resolvent.mul_addF (nn hT (YMFlow.Lib.Resolvent.Loc.mul hw hw hw hKf hT')) (nn hT (YMFlow.Lib.Resolvent.Loc.mul hw hw hw (YMFlow.Lib.Resolvent.Loc.mul hw hl hw hQ.adj hQ) hT'))]

theorem P2_zero (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) (y y' : Pt ℤ) (a a' : CellIdx K.b N) :
    P2 K W0 X 0 y y' a a' = KfQ K W0 X 0 (a.link y) (a'.link y') a.2.2 a'.2.2 := by
  rw [← rep_P2 K W0 X hI hX 0 y y' a a', Pt_eq K W0 hI hX, rot_mul_apply]
  have h0 : ∀ r : ℝ, YMFlow.Lib.Taylor.tcM 0 (fun t => Ex X (r * t)) = 1 := fun r => by
    rw [YMFlow.Lib.Taylor.tcM_Ex]; simp
  have h1 : ∀ r : ℝ, YMFlow.Lib.Taylor.tcM 0 (fun t => Ex X (-(r * t))) = 1 := fun r => by
    simpa only [neg_mul] using h0 (-r)
  simp [Fin.sum_univ_three, mul_rot_apply, h0, h1]

/-- **`𝒞` is the inverse of `I*(𝒦̃ + q̃*q̃)I`.** -/
theorem cop_inv (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hH : M2.HessGe (hessExpZ K W0 1 0) c₀) : KBt (Cop K W0 X).toC ∧
      (M2.CinvOp K W0 X).mul (Cop K W0 X) = TKernel.one := by
  obtain ⟨Oz, hO⟩ := cov_P2 K W0 X hI hX
  have hC := cinv_cov K W0 X hO
  have hent : ∀ y y' (i j : FreeIdx K.b N), M2.CinvOp K W0 X 0 y y' i j =
      hessExpZ K W0 1 0 (freeOf K.b y i) (freeOf K.b y' j) := fun y y' i j => by
    rw [cinv_apply]
    refine (P2_zero K W0 hI hX y y' i.1 j.1).trans ?_
    exact KfQ0_eq_hess K W0 X hX (freeOf K.b y i) (freeOf K.b y' j)
  have hs : ∀ p p', hessExpZ K W0 1 0 p p' = hessExpZ K W0 1 0 p' p := fun p p' => by
    rw [← KfQ0_eq_hess K W0 X hX, ← KfQ0_eq_hess K W0 X hX]
    conv_lhs => rw [← YMFlow.Lib.Resolvent.M_adj K W0 hX.le]
    rfl
  obtain ⟨h1, h2, -⟩ := real_inv hC fun k => unit_symbol K.b_pos hC hc₀ hH hs hent k
  exact ⟨isCov_kbt h1, h2⟩

/-- `𝒥 = I𝒞I*q̃*`, and l.fixedfield (ii). -/
theorem jop_facts (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hH : M2.HessGe (hessExpZ K W0 1 0) c₀) : KBt (G2 K W0 X).toC ∧
      Jop K W0 X = (G2 K W0 X).mul (qPrime K X).adj ∧
      ∀ n y y' (a : CellIdx K.b N) (a' : CellIdx 1 N), ¬ inTree K.b (a.link 0) →
        ((P2 K W0 X).mul ((G2 K W0 X).mul (qPrime K X).adj)) n y y' a a' = (qPrime K X).adj n y y' a a' := by
  obtain ⟨kC, hinv⟩ := cop_inv K W0 hI hX hc₀ hH
  have kI := kbt_injI (N := N) K.b
  have kS := kbt_injIstar (N := N) K.b
  have kq := (kbt_q K X hI hX).2
  have kP := isCov_kbt (cov_P2 K W0 X hI hX)
  have kG : KBt (G2 K W0 X).toC := kbt_mul kI (kbt_mul kC kS)
  have kSq := kbt_mul kS kq
  have hJ : Jop K W0 X = (G2 K W0 X).mul (qPrime K X).adj := by
    unfold G2 Jop
    rw [rmul_assoc kI (kbt_mul kC kS) kq, rmul_assoc kC kS kq]
  refine ⟨kG, hJ, fun n y y' a a' ha => ?_⟩
  have h1 : (injIstar K.b N).mul ((P2 K W0 X).mul (Jop K W0 X)) = (injIstar K.b N).mul (qPrime K X).adj := by
    have e : (M2.CinvOp K W0 X).mul ((Cop K W0 X).mul ((injIstar K.b N).mul (qPrime K X).adj)) =
        (injIstar K.b N).mul (qPrime K X).adj := by
      have kO : KBt (M2.CinvOp K W0 X).toC := kbt_mul kS (kbt_mul kP kI)
      rw [← rmul_assoc kO kC kSq, hinv, rone_mul kSq]
    conv_rhs => rw [← e]
    have kR := kbt_mul kC kSq
    show _ = ((injIstar K.b N).mul ((P2 K W0 X).mul (injI K.b N))).mul _
    rw [rmul_assoc kS (kbt_mul kP kI) kR, rmul_assoc kP kI kR]
    rfl
  rw [← hJ]
  have h2 := congrFun (congrFun (congrFun (congrFun (congrFun h1 n) y) y') ⟨a, ha⟩) a'
  rwa [injIstar_mul_apply, injIstar_mul_apply] at h2

theorem wS_one : wS (N := N) (fineLinkSites 1) = wS linkSites := funext fun p => by
  have h : (((1 : ℕ) : ℝ)⁻¹ • midpt p.1 : Dir → ℝ) = midpt p.1 := by rw [Nat.cast_one, _root_.inv_one, one_smul]
  exact congrArg (fun v => 1 + enorm4 v) h

/-- **The operators of l.fixedfield on the links.** -/
theorem exists_Zt (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hH : M2.HessGe (hessExpZ K W0 1 0) c₀)
    (hP : TKernel.one - (qPrime K X).mul (Jop K W0 X) = Kcoarse W0 X) :
    ∃ Zt : TKer N (Link ℤ) (Link ℤ), YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) linkSites Zt ∧
      (∀ n e f, ¬ inTree K.b e → ((KtL K.b W0.toLocalTerms X + (qtL K X).adj.mul (qtL K X)).mul Zt) n e f =
        (qtL K X).adj n e f) ∧ TKer.one - (qtL K X).mul Zt = KcL W0.toLocalTerms X := by
  obtain ⟨kG, hJ, hfree⟩ := jop_facts K W0 hI hX hc₀ hH
  have hb := K.b_pos
  have kq := kbt_q K X hI hX
  have kP := isCov_kbt (cov_P2 K W0 X hI hX)
  have kZ := kbt_mul kG kq.2
  set Zt := ofCell K.b 1 hb one_pos ((G2 K W0 X).mul (qPrime K X).adj)
  have rZ : Rep K.b 1 Zt ((G2 K W0 X).mul (qPrime K X).adj) := rep_ofCell hb one_pos _
  refine ⟨Zt, ?_, fun n e f he => ?_, ?_⟩
  · have := rZ.loc hb one_pos kZ
    unfold YMFlow.Lib.Resolvent.Loc at this ⊢
    rwa [wS_one] at this
  · ext α β
    have r1 := (rep_P2 K W0 X hI hX).mul hb rZ kP kZ
    rw [r1.entry hb one_pos, (rep_q K X).adj.entry hb one_pos]
    refine hfree n _ _ _ _ fun h => he ?_
    have h1 := (inTree_link (N := N) K.b (M2.cellZ K.b e.1) (YMFlow.Lib.Graphs.cellOff K.b hb e.1, e.2, α)).2 h
    rwa [link_cell] at h1
  · refine ((rep_one one_pos).sub ((rep_q K X).mul hb rZ kq.1 kZ)).unique one_pos one_pos ?_
    rw [← hJ, hP]
    exact rep_Kc W0 X

/-- `𝒥` in the transport coordinates. -/
def Zj (Zt : TKer N (Link ℤ) (Link ℤ)) : TKer N (Link ℤ) (Link ℤ) :=
  (rot X (-rF K.b)).mul (Zt.mul (rot X YMFlow.Lib.Taylor.theta))

theorem loc_Zj {Zt : TKer N (Link ℤ) (Link ℤ)} (hZt : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) linkSites Zt) :
    YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) linkSites (Zj (X := X) K Zt) :=
  YMFlow.Lib.Resolvent.Loc.mul (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wL K) isWt_link (loc_rot_neg (loc_rF K.b_pos X)) (YMFlow.Lib.Resolvent.Loc.mul (YMFlow.Lib.Resolvent.wL K) isWt_link isWt_link hZt (loc_theta X))

theorem M_mul_Zj (hX : ‖X‖ = 1) {Zt : TKer N (Link ℤ) (Link ℤ)} (hZt : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) linkSites Zt) :
    (KfQ K W0 X).mul (Zj (X := X) K Zt) = (rot X (-rF K.b)).mul
      ((((rot X (rF K.b)).mul ((KfQ K W0 X).mul (rot X (-rF K.b)))).mul Zt).mul (rot X YMFlow.Lib.Taylor.theta)) := by
  have hw := YMFlow.Lib.Resolvent.wL (N := N) K
  have hl : IsWt (wS (N := N) linkSites) := isWt_link
  have hT := loc_rF K.b_pos X
  have hT' := loc_rot_neg hT
  have hc := loc_theta X
  have hM : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) (KfQ K W0 X) := (Gd.loc (h := (gd_KfQ K W0 hX)))
  have hMT := YMFlow.Lib.Resolvent.Loc.mul hw hw hw hM hT'
  have hTMT := YMFlow.Lib.Resolvent.Loc.mul hw hw hw hT hMT
  have hZc := YMFlow.Lib.Resolvent.Loc.mul hw hl hl hZt hc
  unfold Zj
  rw [lassoc hw hw hl hl hTMT hZt hc, ← lassoc hw hw hw hl hT' hTMT hZc, ← lassoc hw hw hw hw hT' hT hMT,
    rot_neg_mul, YMFlow.Lib.Resolvent.one_mul', lassoc hw hw hw hl hM hT' hZc]

theorem Qadj_eq (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) : (QprimeKer K X).adj =
    (rot X (-rF K.b)).mul ((qtL K X).adj.mul (rot X YMFlow.Lib.Taylor.theta)) := by
  have hw := YMFlow.Lib.Resolvent.wL (N := N) K
  have hl : IsWt (wS (N := N) linkSites) := isWt_link
  have hT := loc_rF K.b_pos X
  have hT' := loc_rot_neg hT
  have hc := loc_theta X
  have hc' := loc_rot_neg hc
  have hQ : YMFlow.Lib.Resolvent.Loc linkSites (fineLinkSites K.b) (QprimeKer K X) := (Gd.loc (h := (gd_Q K hX)))
  rw [qtL_eq K X hX hI, adj_mul_Kernels, adj_mul_Kernels, rot_adj, rot_adj, neg_neg,
    lassoc hw hl hl hl (YMFlow.Lib.Resolvent.Loc.mul hw hw hl hT hQ.adj) hc' hc, rot_neg_mul, YMFlow.Lib.Resolvent.mul_one',
    ← lassoc hw hw hw hl hT' hT hQ.adj, rot_neg_mul, YMFlow.Lib.Resolvent.one_mul']

/-- `MZ = Q'*`. -/
theorem MZ_eq (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1)
    (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0) {Zt : TKer N (Link ℤ) (Link ℤ)}
    (hZt : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) linkSites Zt)
    (h1 : ∀ n e f, ¬ inTree K.b e →
      (((rot X (rF K.b)).mul ((KfQ K W0 X).mul (rot X (-rF K.b)))).mul Zt) n e f = (qtL K X).adj n e f) :
    (KfQ K W0 X).mul (Zj (X := X) K Zt) = (QprimeKer K X).adj := by
  have hw := YMFlow.Lib.Resolvent.wL (N := N) K
  have hp := YMFlow.Lib.Resolvent.wP (N := N) K
  have hl : IsWt (wS (N := N) linkSites) := isWt_link
  have hQ : YMFlow.Lib.Resolvent.Loc linkSites (fineLinkSites K.b) (QprimeKer K X) := (Gd.loc (h := (gd_Q K hX)))
  have hM : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) (KfQ K W0 X) := (Gd.loc (h := (gd_KfQ K W0 hX)))
  have hZ := loc_Zj (X := X) K hZt
  have hMZl := YMFlow.Lib.Resolvent.Loc.mul hw hw hl hM hZ
  have hDM : (fineD K.b X).adj.mul (KfQ K W0 X) = 0 := by
    have h := congrArg TKer.adj (YMFlow.Lib.Resolvent.KfQ_mul_fineD K W0 X hX hKD)
    rwa [adj_mul_Kernels, YMFlow.Lib.Resolvent.M_adj K W0 hX.le, YMFlow.Lib.Resolvent.adj_zero'] at h
  have hDQ : (fineD K.b X).adj.mul (QprimeKer K X).adj = 0 := by
    have h := congrArg TKer.adj (YMFlow.Lib.Resolvent.Q_mul_fineD K X hX)
    rwa [adj_mul_Kernels, YMFlow.Lib.Resolvent.adj_zero'] at h
  refine sub_eq_zero.1 (tree_ker (oneLeb K) (X := X) (fun n e f he => ?_) ?_)
  · show ((KfQ K W0 X).mul (Zj (X := X) K Zt)) n e f - (QprimeKer K X).adj n e f = 0
    rw [Qadj_eq K hI hX, M_mul_Zj K W0 hX hZt, rot_mul_apply, rot_mul_apply, sub_eq_zero]
    simp only [mul_rot_apply, h1 _ e f he]
  · rw [YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (YMFlow.Lib.Resolvent.nn_dg hw ((YMFlow.Lib.Resolvent.locD K X).adj.rd hp) (hMZl.cd hl).cg).mulSummable
        (YMFlow.Lib.Resolvent.nn_dg hw ((YMFlow.Lib.Resolvent.locD K X).adj.rd hp) (hQ.adj.cd hl).cg).mulSummable,
      ← lassoc hp hw hw hl (YMFlow.Lib.Resolvent.locD K X).adj hM hZ, hDM, hDQ, YMFlow.Lib.Resolvent.zero_mul', sub_zero]

/-- `Q'Z = 1 - 𝒦_c`. -/
theorem QZ_eq (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1) {Zt : TKer N (Link ℤ) (Link ℤ)}
    (hZt : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) linkSites Zt)
    (h2 : TKer.one - (qtL K X).mul Zt = KcL W0.toLocalTerms X) :
    (QprimeKer K X).mul (Zj (X := X) K Zt) = TKer.one - Kker W0.toLocalTerms X := by
  have hw := YMFlow.Lib.Resolvent.wL (N := N) K
  have hl : IsWt (wS (N := N) linkSites) := isWt_link
  have hT' := loc_rot_neg (loc_rF K.b_pos X)
  have hc := loc_theta X
  have hc' := loc_rot_neg hc
  have hQ : YMFlow.Lib.Resolvent.Loc linkSites (fineLinkSites K.b) (QprimeKer K X) := (Gd.loc (h := (gd_Q K hX)))
  have hZc := YMFlow.Lib.Resolvent.Loc.mul hw hl hl hZt hc
  have hQT : (QprimeKer K X).mul (rot X (-rF K.b)) = (rot X (-YMFlow.Lib.Taylor.theta)).mul (qtL K X) := by
    rw [qtL_eq K X hX hI, ← lassoc hl hl hl hw hc' hc (YMFlow.Lib.Resolvent.Loc.mul hl hw hw hQ hT'), rot_neg_mul, YMFlow.Lib.Resolvent.one_mul']
  have hq : YMFlow.Lib.Resolvent.Loc linkSites (fineLinkSites K.b) (qtL K X) := by
    rw [qtL_eq K X hX hI]
    exact YMFlow.Lib.Resolvent.Loc.mul hl hl hw hc (YMFlow.Lib.Resolvent.Loc.mul hl hw hw hQ hT')
  have h3 : (qtL K X).mul Zt = TKer.one - KcL W0.toLocalTerms X := by rw [← h2, sub_sub_cancel]
  have hKc : YMFlow.Lib.Resolvent.Loc linkSites linkSites (Kker W0.toLocalTerms X) := (Gd.loc (h := (gd_Kc W0.toLocalTerms hX.le (b := 1))))
  have hKcT := YMFlow.Lib.Resolvent.Loc.mul hl hl hl hKc hc'
  have hKL : YMFlow.Lib.Resolvent.Loc linkSites linkSites (KcL W0.toLocalTerms X) := by
    rw [KcL_eq W0.toLocalTerms hX.le]
    exact YMFlow.Lib.Resolvent.Loc.mul hl hl hl hc hKcT
  have nn : ∀ {F G : TKer N (Link ℤ) (Link ℤ)}, YMFlow.Lib.Resolvent.Loc linkSites linkSites F → YMFlow.Lib.Resolvent.Loc linkSites linkSites G →
      F.MulSummable G := fun hF hG => (YMFlow.Lib.Resolvent.nn_dg hl (hF.rd hl) (hG.cd hl).cg).mulSummable
  unfold Zj
  rw [← lassoc hl hw hw hl hQ hT' hZc, hQT, lassoc hl hl hw hl hc' hq hZc, ← lassoc hl hw hl hl hq hZt hc, h3,
    YMFlow.Lib.Resolvent.sub_mul_of _ _ _ (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row) (nn hKL hc), YMFlow.Lib.Resolvent.one_mul',
    YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (nn hc' hc) (nn hc' (YMFlow.Lib.Resolvent.Loc.mul hl hl hl hKL hc)), rot_neg_mul,
    KcL_eq W0.toLocalTerms hX.le, lassoc hl hl hl hl hc hKcT hc, ← lassoc hl hl hl hl hc' hc (YMFlow.Lib.Resolvent.Loc.mul hl hl hl hKcT hc),
    rot_neg_mul, YMFlow.Lib.Resolvent.one_mul', lassoc hl hl hl hl hKc hc' hc, rot_neg_mul, YMFlow.Lib.Resolvent.mul_one']

/-- **`Ξ_c*𝒦Ξ_c = 𝒦_c`** in the form `1 - Q'𝒢∘Q'* = 𝒦_c`. -/
theorem clause7_v (hI : M2.Image.Stmt N ε K) (hX : ‖X‖ = 1)
    (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0) {S : TKer N (Pt ℤ) (Pt ℤ)}
    (hS : IsGappedLapInv K X S) {Go : TKer N (Link ℤ) (Link ℤ)} (hG : IsGcirc K W0 X S Go) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hH : M2.HessGe (hessExpZ K W0 1 0) c₀)
    (hP : TKernel.one - (qPrime K X).mul (Jop K W0 X) = Kcoarse W0 X) :
    TKer.one - (QprimeKer K X).mul (Go.mul (QprimeKer K X).adj) = Kker W0.toLocalTerms X := by
  obtain ⟨Zt, hZt, h1, h2⟩ := exists_Zt K W0 hI hX hc₀ hH hP
  rw [Pt_eq K W0 hI hX] at h1
  have hw := YMFlow.Lib.Resolvent.wL (N := N) K
  have hl : IsWt (wS (N := N) linkSites) := isWt_link
  have hQ : YMFlow.Lib.Resolvent.Loc linkSites (fineLinkSites K.b) (QprimeKer K X) := (Gd.loc (h := (gd_Q K hX)))
  have hM : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) (KfQ K W0 X) := (Gd.loc (h := (gd_KfQ K W0 hX)))
  have hGo := YMFlow.Lib.Resolvent.locGo K W0 hG
  have hZ := loc_Zj (X := X) K hZt
  have hPi : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) (PiCirc K X S) := by
    rw [← YMFlow.Lib.Resolvent.Go_mul_M K W0 hX hKD hS hG]
    exact YMFlow.Lib.Resolvent.Loc.mul hw hw hw hGo hM
  rw [← MZ_eq K W0 hI hX hKD hZt h1, ← lassoc hw hw hw hl hGo hM hZ, YMFlow.Lib.Resolvent.Go_mul_M K W0 hX hKD hS hG,
    ← lassoc hl hw hw hl hQ hPi hZ, Q_mul_Pi K hS hX, QZ_eq K W0 hI hX hZt h2, sub_sub_cancel]

end Two

end YMFlow.M3.Proofs.Joint
