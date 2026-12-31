module

public import YMFlow.M3.Proofs.Retained.PairL
public import YMFlow.M3.Proofs.Retained.Cls3

/-!
# x.retained, stage B11: the columns of `Ξ_c` are on shell

`(𝒦_f + Q'*Q')Ĩ = Q'*` (`Kf_It`), because `𝒟∘*(𝒦_f + Q'*Q') = 0`; with the coarse part `1` of `Ξ_c` this is `𝒦Ξ_c = 0` on the fine rows
(`on_xi`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀} {W1 : LocalAction N c₁ Cj₁}
  {H : HaarChart N} {X : Lie N}

/-- A coarse label as a joint label. -/
def cl (e : FLab N) : JLab N := (Sum.inr e.1, e.2)

/-- A label which is not fine is coarse. -/
theorem off_cl {k : JLab N} (h : ∀ g, fl g ≠ k) : ∃ e, cl e = k := by
  rcases k with ⟨k | k, α⟩
  · exact absurd rfl (h (k, α))
  · exact ⟨(k, α), rfl⟩

/-- The sum over the joint labels. -/
theorem tsum_joint {u : JLab N → T3} (h : Sm u) : ∑' k, u k = ∑' a, u (fl a) + ∑' e, u (cl e) := by
  rw [← (Equiv.sumProdDistrib (Link ℤ) (Link ℤ) (LieIdx N)).symm.tsum_eq u]
  have h1 : Sm fun a : FLab N => u (fl a) := h.comp_injective fl_inj'
  have h2 : Sm fun e : FLab N => u (cl e) := h.comp_injective fun a b q =>
    Prod.ext (Sum.inr_injective (Prod.mk.inj q).1) (Prod.mk.inj q).2
  exact Summable.tsum_sum h1.summable h2.summable

/-- `𝒟∘*(𝒦_f + Q'*Q') = 0`. -/
theorem Dt_Kf (j : JB K W0 W1 H X) {Q : TKer N (Link ℤ) (Link ℤ)}
    (hK : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-Q.adj) (-Q) TKer.one) :
    mm (tl (fineD K.b X).adj.lab) (tl (KfQ K W0 X).lab) = fun _ _ => 0 := by
  funext φ b
  by_cases q : inn K.b φ
  · have e := congrFun (congrFun (j.loc.rF_rH (vJS K W0 W1 H X).K j.loc.ok.D_supp) b) ⟨φ, q⟩
    refine Eq.trans (tsum_congr fun k => ?_) (e.trans (j.kd (fl b) φ))
    rw [KfQ_lab (W1 := W1) (H := H) hK, mul_comm]
    exact congrArg₂ (· * ·) (j.loc.ok.K_symm _ _) (fineD_in k q)
  · refine (tsum_congr fun k => ?_).trans tsum_zero
    rw [show tl (fineD K.b X).adj.lab φ k = tl (fineD K.b X).lab k φ from rfl, fineD_out k q, zero_mul]

theorem zero_mm {α β γ : Type} (B : β → γ → T3) : mm (fun (_ : α) (_ : β) => (0 : T3)) B = fun _ _ => 0 :=
  funext fun _ => funext fun _ => (tsum_congr fun _ => zero_mul _).trans tsum_zero

theorem mm_zero {α β γ : Type} (A : α → β → T3) : mm A (fun (_ : β) (_ : γ) => (0 : T3)) = fun _ _ => 0 :=
  funext fun _ => funext fun _ => (tsum_congr fun _ => mul_zero _).trans tsum_zero

variable {J : JointData N}

/-- `(𝒦_f + Q'*Q')Ĩ = Q'*`. -/
theorem Kf_It (j : JB K W0 W1 H X) (hJ : J.ValidGap K W0 X) {Q It : TKer N (Link ℤ) (Link ℤ)}
    (hK : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-Q.adj) (-Q) TKer.one)
    (hI : LL (wS (fineLinkSites K.b)) (wS linkSites) (tl It.lab)) (hc : IsWt (wS (N := N) linkSites))
    (h7 : (PiCirc K X J.So).mul ((KfQ K W0 X).mul It) = Q.adj) : mm (tl (KfQ K W0 X).lab) (tl It.lab) = tl Q.adj.lab := by
  have hw := wF_wt j
  have hz : IsWt (wS (N := N) (finePtSites K.b)) := j.loc.ok.hG
  have lD := lD_of j
  have lK := lK_of j hK
  have lS : LL (wS (finePtSites K.b)) (wS (finePtSites K.b)) (tl J.So.lab) := ll_of_line (line_of_decay hJ.1.2.1)
  have lDt : LL (wS (finePtSites K.b)) (wS (fineLinkSites K.b)) (tl (fineD K.b X).adj.lab) := ⟨lD.2, lD.1⟩
  obtain ⟨e1, l1⟩ := mul_ll hw hw hc lK hI
  obtain ⟨e7, lN⟩ := mul_ll hz hz hw lS lDt
  obtain ⟨e2, l2⟩ := mul_ll hw hz hw lD lN
  have eP : tl (PiCirc K X J.So).lab = fun a b => J1 a b + -tl ((fineD K.b X).mul (J.So.mul (fineD K.b X).adj)).lab a b := by
    rw [← one_J1]; funext a b; exact T3.ext fun n => sub_eq_add_neg _ _
  have lP : LL (wS (fineLinkSites K.b)) (wS (fineLinkSites K.b)) (tl (PiCirc K X J.So).lab) := by
    rw [eP]; exact (J1_ll hw).add hw hw (Lib.Ward.LL.neg l2)
  obtain ⟨e3, -⟩ := mul_ll hw hw hc lP l1
  have e4 : mm (tl ((fineD K.b X).mul (J.So.mul (fineD K.b X).adj)).lab) (mm (tl (KfQ K W0 X).lab) (tl It.lab)) = fun _ _ => 0 := by
    rw [← assoc_dlg hw hw hw hc l2 lK (hI.gg hw hc), e2, e7, assoc_dlg hw hz hw hw lD (by rw [← e7]; exact lN) (lK.gg hw hw),
      assoc_dlg hz hz hw hw lS lDt (lK.gg hw hw), Dt_Kf j hK, mm_zero, mm_zero, zero_mm]
  rw [← h7, e3, e1, eP, mm_add_left (sm_ll hw hw hc (J1_ll hw) (by rw [← e1]; exact l1))
    (sm_ll hw hw hc (Lib.Ward.LL.neg l2) (by rw [← e1]; exact l1)), J1_mm, mm_neg_left, e4]
  funext a b; exact ((congrArg (_ + ·) neg_zero).trans (add_zero _)).symm

/-- **The columns of `Ξ_c` are on shell.** -/
theorem on_xi (j : JB K W0 W1 H X) (hJ : J.ValidGap K W0 X) {Q : TKer N (Link ℤ) (Link ℤ)}
    (hK : jointKker K W0 X = TKer.jblock (KfQ K W0 X) (-Q.adj) (-Q) TKer.one) (hc : IsWt (wS (N := N) linkSites))
    (hx : (XiC (J.Itil K X)).ExpDecay X (jointLinkSites K.b) linkSites)
    (h7 : (PiCirc K X J.So).mul ((KfQ K W0 X).mul (J.Itil K X)) = Q.adj) (e : FLab N) :
    On (vJS K W0 W1 H X) fl fun i => tl (XiC (J.Itil K X)).lab i e := by
  have lX : LL (wS (jointLinkSites K.b)) (wS linkSites) (tl (XiC (J.Itil K X)).lab) := ll_of_line (line_of_decay hx)
  have hF : IsWt (wS (N := N) (jointLinkSites K.b)) := j.loc.ok.hF
  refine ⟨lX.col hc e, fun g => ?_⟩
  have s := sm_ll hF hF hc j.loc.ok.K_ll lX (fl g) e
  refine (tsum_joint s).trans ?_
  have e1 : ∑' a, (vJS K W0 W1 H X).K (fl g) (fl a) * tl (XiC (J.Itil K X)).lab (fl a) e = tl Q.adj.lab g e := by
    rw [← Kf_It (It := J.Itil K X) j hJ hK (LL.res lX fl id) hc h7, KfQ_lab (W1 := W1) (H := H) hK]; rfl
  have e2 : ∑' c, (vJS K W0 W1 H X).K (fl g) (cl c) * tl (XiC (J.Itil K X)).lab (cl c) e = -tl Q.adj.lab g e := by
    have q : mm (fun (g c : FLab N) => -tl Q.adj.lab g c) J1 g e = -tl Q.adj.lab g e := by rw [mm_J1]
    rw [← q]
    refine tsum_congr fun c => congrArg₂ (· * ·) ?_ ?_
    · refine T3.ext fun n => ?_
      exact congrFun (congrFun (congrFun (congrFun (congrFun hK n) (.inl g.1)) (.inr c.1)) g.2) c.2
    · exact congrFun (congrFun one_J1 c) e
  rw [e1, e2, add_neg_cancel]

end YMFlow.M3.Proofs.Retained
