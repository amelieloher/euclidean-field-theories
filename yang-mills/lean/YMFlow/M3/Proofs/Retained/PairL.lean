module

public import YMFlow.M3.Proofs.Retained.PairK

/-!
# x.retained, stage B10: the kernels of the statement

`(𝒢∘, 𝒟∘⁺)` is a pair (`lpJ`) for the vertices of the joint space.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N}

theorem one_J1 {S : Type} [DecidableEq S] : tl (TKer.one : TKer N S S).lab = J1 := by classical rw [one_lab, J1_eq]

/-- The fine block of the second derivative. -/
theorem KfQ_lab {Q : TKer N (Link ℤ) (Link ℤ)} (hK : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-Q.adj) (-Q) TKer.one) :
    tl (KfQ K W0 X).lab = rF fl (vJS K W0 W1 H X).K := by
  funext a b
  refine T3.ext fun n => ?_
  have e := congrFun (congrFun (congrFun (congrFun (congrFun hK n) (.inl a.1)) (.inl b.1)) a.2) b.2
  exact e.symm

/-- The columns of `𝒟` on the fine links. -/
theorem D_lab (a : FLab N) (φ : GLab N) : (vJS K W0 W1 H X).D (fl a) φ = tl (Dker0 (fineX K.b X)).lab a φ := by
  refine T3.ext fun n => ?_
  exact congrFun (congrFun (congrFun (congrFun (congrFun (jointDker_eq K X) n) (.inl a.1)) φ.1) a.2) φ.2

theorem fineD_in (a : FLab N) {φ : GLab N} (h : inn K.b φ) : tl (fineD K.b X).lab a φ = (vJS K W0 W1 H X).D (fl a) φ := by
  rw [D_lab]
  refine T3.ext fun n => ?_
  show (fineD K.b X n a.1 φ.1) a.2 φ.2 = Dker0 (fineX K.b X) n a.1 φ.1 a.2 φ.2
  unfold fineD; rw [if_neg fun q => h ((coP_iff _ _).2 q)]

theorem fineD_out (a : FLab N) {φ : GLab N} (h : ¬ inn K.b φ) : tl (fineD K.b X).lab a φ = 0 := by
  refine T3.ext fun n => ?_
  show (fineD K.b X n a.1 φ.1) a.2 φ.2 = 0
  unfold fineD; rw [if_pos ((coP_iff _ _).1 (not_not.1 h))]; rfl

theorem intOne_lab {φ ψ : GLab N} (h : inn K.b φ) : tl (intOne K.b : TKer N (Pt ℤ) (Pt ℤ)).lab φ ψ = J1 φ ψ := by
  classical
  rw [← one_J1]
  refine T3.ext fun n => ?_
  have q : ¬ InCoarseZ K.b φ.1 := fun q => h ((coP_iff _ _).2 q)
  show (intOne K.b n φ.1 ψ.1 : LieEnd N) φ.2 ψ.2 = (TKer.one n φ.1 ψ.1 : LieEnd N) φ.2 ψ.2
  unfold intOne TKer.one
  simp only [q, not_false_eq_true, and_true]

theorem wF_wt (j : JB K W0 W1 H X) : IsWt (wS (N := N) (fineLinkSites K.b)) := Lib.Ward.IsWt.comp j.loc.ok.hF j.loc.inj

theorem lD_of (j : JB K W0 W1 H X) : LL (wS (fineLinkSites K.b)) (wS (finePtSites K.b)) (tl (fineD (N := N) K.b X).lab) := by
  refine ll_mono (wF_wt j) j.loc.ok.hG (LL.res j.loc.ok.D_ll fl id) fun a φ => ?_
  by_cases q : inn K.b φ
  · rw [fineD_in (W0 := W0) (W1 := W1) (H := H) a q]; exact le_rfl
  · rw [fineD_out a q, n3_zero]; exact n3_nonneg _

theorem lK_of (j : JB K W0 W1 H X) {Q : TKer N (Link ℤ) (Link ℤ)}
    (hK : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-Q.adj) (-Q) TKer.one) :
    LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (KfQ K W0 X).lab) := by
  rw [KfQ_lab (W1 := W1) (H := H) hK]; exact LL.res j.loc.ok.K_ll fl fl

/-- **The pair `(𝒢∘, 𝒟∘⁺)`.** -/
theorem lpJ {J : JointData N} (j : JB K W0 W1 H X) (hJ : J.ValidGap K W0 X) {Q : TKer N (Link ℤ) (Link ℤ)}
    (hK : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-Q.adj) (-Q) TKer.one) :
    LP (vJS K W0 W1 H X) fl (inn K.b) (tl J.Go.lab) fun ψ a => tl (DcircPlus K X J.So).lab ψ.1 a := by
  obtain ⟨⟨-, hSd, -, -, hSL, -⟩, ⟨hGs, hGd, -, -, -, -, hGP, hGK⟩, -⟩ := hJ
  have hw : IsWt (wS (N := N) (fineLinkSites K.b)) := wF_wt j
  have hz : IsWt (wS (N := N) (finePtSites K.b)) := j.loc.ok.hG
  have lG : LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl J.Go.lab) := ll_of_line (line_of_decay hGd)
  have lS : LL (wS (finePtSites K.b)) (wS (finePtSites K.b)) (tl J.So.lab) := ll_of_line (line_of_decay hSd)
  have lN : LL (wS (finePtSites K.b)) (wS (fineLinkSites K.b)) (tl (DcircPlus K X J.So).lab) := ll_of_line (line_gN K X J W0 hSd)
  have lD := lD_of j
  have lDt : LL (wS (finePtSites K.b)) (wS (fineLinkSites K.b)) (tl (fineD K.b X).adj.lab) := ⟨lD.2, lD.1⟩
  have lK := lK_of j hK
  obtain ⟨eDN, lDN⟩ := mul_ll hw hz hw lD lN
  have eP : tl (PiCirc K X J.So).lab = fun a b => J1 a b - mm (tl (fineD K.b X).lab) (tl (DcircPlus K X J.So).lab) a b := by
    rw [← eDN, ← one_J1]; rfl
  have lP : LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (PiCirc K X J.So).lab) := by
    have e : tl (PiCirc K X J.So).lab = fun a b => J1 a b + -tl ((fineD K.b X).mul (DcircPlus K X J.So)).lab a b := by
      rw [eP, eDN]; funext a b; exact sub_eq_add_neg _ _
    rw [e]
    exact (J1_ll hw).add hw hw (Lib.Ward.LL.neg lDN)
  obtain ⟨e1, l1⟩ := mul_ll hw hw hw lK lP
  obtain ⟨e2, l2⟩ := mul_ll hw hw hw lP l1
  obtain ⟨e3, -⟩ := mul_ll hw hw hw lG l2
  obtain ⟨e4, -⟩ := mul_ll hw hw hw lG lP
  refine lp_mk j.loc (D := tl (fineD K.b X).lab) (M := tl (DcircPlus K X J.So).lab) lG lN (fun a b => ?_)
    (fun a φ h => fineD_in a h) (fun a φ h => fineD_out a h) j.kd ?_ ?_ fun φ ψ h _ => ?_
  · refine T3.ext fun n => ?_
    exact congrFun (congrFun (hGs n b.1 a.1) a.2) b.2
  · rw [← eP, ← e4, hGP]
  · rw [← eP, ← KfQ_lab hK, ← e1, ← e2, ← e3]
    exact congrArg (fun A : TKer N (Link ℤ) (Link ℤ) => tl A.lab) hGK
  · obtain ⟨e5, l5⟩ := mul_ll hz hw hz lDt lD
    obtain ⟨e6, -⟩ := mul_ll hz hz hz lS l5
    obtain ⟨e7, -⟩ := mul_ll hz hz hw lS lDt
    rw [show tl (DcircPlus K X J.So).lab = mm (tl J.So.lab) (tl (fineD K.b X).adj.lab) from e7,
      assoc_dlg hz hz hw hz lS lDt (lD.gg hw hz), ← e5, ← e6, hSL]
    exact intOne_lab h

end YMFlow.M3.Proofs.Retained
