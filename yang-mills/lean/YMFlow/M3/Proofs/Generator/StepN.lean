module

public import YMFlow.M3.Proofs.Generator.Step

/-!
# l.generator, helper: one step of the induction over the orders in `t`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N b : ℕ} {X : Lie N} {Kc : TKer N (Link ℤ) (Link ℤ)} {G c : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {Nk h : ℝ → TKer N (Pt ℤ) (Link ℤ)}

/-- The functions of the kernel `M_n` on the labels of `JSpace`. -/
def psM (m : Rg → Fam N Unit Dir) : ℝ → Fam N (Option Dir) (Option Dir) := fun R _ o' α β x =>
  if hR : 2 ≤ R then m ⟨R, hR⟩ () (o'.getD 0) α β x else 0

theorem psM_kd (m : Rg → Fam N Unit Dir) (R : Rg) : kd b .coarseP .coarseL (psM m R.1) = kk lkP lkL (m R) := by
  funext x e α β
  show (if hR : 2 ≤ R.1 then _ else _) = m R () e.2 α β (lkP.pos x - lkL.pos e)
  rw [dif_pos R.2, pos_P]; rfl

theorem psM_sym {m : Rg → Fam N Unit Dir} {e : ℝ} {c : ℕ} (h : SymF lr e c m) : SymF lr e c fun R : Rg => psM m R.1 := by
  have h1 : (fun R : Rg => psM m R.1) = fun R (_ o' : Option Dir) => m R () (o'.getD 0) := by
    funext R o o' α β x; exact dif_pos R.2
  rw [h1]
  exact h.comp fun p : Rg × Option Dir × Option Dir × LieIdx N × LieIdx N => (p.1, (), p.2.2.1.getD 0, p.2.2.2)

theorem psM_comm {m : Rg → Fam N Unit Dir} (hm : ∀ R τ τ' x, Commute (Matrix.of fun α β => m R τ τ' α β x) (adMat X))
    (R : ℝ) (o o' : Option Dir) (x : Dir → ℝ) : Commute (Matrix.of fun α β => psM m R o o' α β x) (adMat X) := by
  unfold psM
  split_ifs with hR
  · exact hm ⟨R, hR⟩ () _ x
  · exact Commute.zero_left _

/-- The problem at `t = 0` for the lowest coefficients. -/
theorem sol0 (ck : CK X b Kc) (cp : CP X b Kc G Nk) (n : Fin 3) (st : St X b Kc n c h) :
    ∃ (m : Rg → Fam N Unit Dir) (c' : ℕ), SymF lr (((1 : ℤ) : ℝ) - 4 + 2 * (n : ℕ)) c' m ∧
      (∀ R τ τ' x, Commute (Matrix.of fun α β => m R τ τ' α β x) (adMat X)) ∧ ∀ R : Rg,
      ivP (kk lkP lkL (m R)) = kk lkP lkL (m R) ∧ Lib.Resolvent.pp (kk lkP lkL (m R)) (Kc 0) = h R.1 n ∧
      Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m R)) + aj (Lib.Resolvent.pp (DD0 N) (kk lkP lkL (m R))) = c R.1 n := by
  obtain ⟨c₁, g, sg, eg⟩ := cp.rG.coefL 0 fun R _ => van_zero _
  obtain ⟨c₂, nn, sn, en⟩ := cp.rN.coefP 0 fun R _ => van_zero _
  obtain ⟨c₃, cf, sc, ec⟩ := st.rc.coefL n st.vc
  obtain ⟨c₄, hf, sh, eh⟩ := st.rh.coefP n st.vh
  set C := max (max c₁ c₂) (max c₃ c₄)
  have e1 : ((2 : ℤ) : ℝ) - 4 + 2 * ((0 : Fin 3) : ℕ) = -2 := by norm_num
  have e2 : ((1 : ℤ) : ℝ) - 4 + 2 * ((0 : Fin 3) : ℕ) = -3 := by norm_num
  rw [e1] at sg
  rw [e2] at sn
  have D0 : Dker0 X 0 = DD0 N := Dker0_zero X
  have key := level0c (ι := Rg) (ℓ := lr) (cc := C) (eh := ((-1 : ℤ) : ℝ) - 4 + 2 * (n : ℕ)) (G := g) (c := cf) (n := nn)
    (h := hf) (K0 := Kc 0) lr_half ck.kz (symF_mono sg le_rfl ((le_max_left _ _).trans (le_max_left _ _)))
    (symF_mono sn le_rfl ((le_max_right _ _).trans (le_max_left _ _)))
    (symF_mono sc (by push_cast; linarith) ((le_max_left _ _).trans (le_max_right _ _)))
    (symF_mono sh le_rfl ((le_max_right _ _).trans (le_max_right _ _))) (by fin_cases n <;> norm_num)
    (fun R => by
      have h1 := congrFun (cp.gk R.1 R.2) 0
      change (G R.1).mul Kc 0 + (Dker0 X).mul (Nk R.1) 0 = _ at h1
      rw [Lib.Resolvent.mul_at_zero, Lib.Resolvent.mul_at_zero, eg, en, D0, add_comm] at h1
      rw [h1, ← z0_one, z0_zero]; rfl)
    (fun R => by
      have h1 := congrFun (cp.nd R.1 R.2) 0
      rw [Lib.Resolvent.mul_at_zero, en, D0] at h1
      rw [h1, ← z0_one, z0_zero]; rfl)
    (fun R => by
      have h1 := congrFun (st.ck R.1 R.2) n
      rw [((st.vc R.1 R.2).mul_l Kc).2, ((st.vh R.1 R.2).mul_r (Dker0 X)).2, ec, eh, D0] at h1
      exact h1)
    (fun R => by
      have h1 := congrFun (st.hd R.1 R.2) n
      rw [((st.vh R.1 R.2).mul_l (Dker0 X)).2, eh, D0] at h1
      exact h1)
    (fun R => by rw [← eg]; exact congrFun (cp.sym R.1 R.2) 0)
    (fun R => by rw [← ec]; exact congrFun (st.sym R.1 R.2) n)
    ck.sc (by
      funext e e'
      have h1 := ck.inv 0 e e'
      change ((-1 : ℝ) * -1) • Kc 0 (ivE e) (ivE e') = _ at h1
      rw [neg_one_mul, neg_neg, one_smul] at h1
      exact h1)
    (YMFlow.Lib.SUChart.adMat_transpose X) (fun R e e' => by rw [← ec]; exact ((st.rc.comm R.1 R.2).2 n e e').symm)
    (fun R x e => by rw [← eh]; exact ((st.rh.comm R.1 R.2).2 n x e).symm)
    (fun R => by
      rw [← ec]; funext e e'
      have h1 := st.ic R.1 R.2 n e e'
      change ((-1 : ℝ) * -1) • c R.1 n (ivE e) (ivE e') = _ at h1
      rw [neg_one_mul, neg_neg, one_smul] at h1
      exact h1)
    (fun R => by
      rw [← eh]; funext x e
      have h1 := st.ih R.1 R.2 n x e
      change ((1 : ℝ) * -1) • h R.1 n (-x) (ivE e) = _ at h1
      rw [one_mul, neg_one_smul] at h1
      exact h1)
  obtain ⟨m, c', sm, hm⟩ := key
  refine ⟨m, c', symF_mono sm (by push_cast; linarith) le_rfl, fun R τ τ' x => (hm R).2.2.1 τ τ' x, fun R => ?_⟩
  obtain ⟨k1, k2, -, k4⟩ := hm R
  rw [ec, eh]
  exact ⟨k4, k1, k2⟩

/-- **The kernel `M_n`.** -/
theorem sol_n (hC : Compositions.Stmt N) (hX : ‖X‖ = 1) (hb : 1 ≤ b) (ck : CK X b Kc) (cp : CP X b Kc G Nk) (n : Fin 3)
    (st : St X b Kc n c h) : ∃ M : ℝ → TKer N (Pt ℤ) (Link ℤ), Rep X b .coarseP .coarseL 1 M ∧
      Rep X b .coarseL .coarseL 0 (fun R => (Dker0 X).mul (M R)) ∧ Rep X b .coarseP .coarseL (-1) (fun R => (M R).mul Kc) ∧
      ∀ R : ℝ, 2 ≤ R → (M R).CommInversion ptSites linkSites ∧ Van n (M R) ∧ Lib.Resolvent.pp (M R n) (Kc 0) = h R n ∧
        Lib.Resolvent.pp (DD0 N) (M R n) + aj (Lib.Resolvent.pp (DD0 N) (M R n)) = c R n := by
  obtain ⟨m, c', sm, cm, hm⟩ := sol0 ck cp n st
  have s1 := psM_sym sm
  have c1 := psM_comm (X := X) cm
  have rM : Rep X b .coarseP .coarseL 1 (Mn X b .coarseP .coarseL n (psM m)) := Mn_rep (cs_P b) (cs_L b) s1 c1
  have vM := fun R : ℝ => van_oF X (JSpace.coarseP.sites b) (JSpace.coarseL.sites b) n (kd b .coarseP .coarseL (psM m R))
  have z : ∀ {κ κ' : JSpace} {a : ℤ} {F F' : ℝ → TKer N κ.Ty κ'.Ty}, (∀ R, F' R = F R) →
      IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) a (fun R => F R - F' R) := fun hF =>
    (Rep.zero.congr fun R _ => by rw [hF R, sub_self]).toClass
  refine ⟨Mn X b .coarseP .coarseL n (psM m), rM, ?_, ?_, fun R hR => ?_⟩
  · have h1 := (hC b hb X hX .coarseL .coarseP .coarseL 1 (Dker0 X) (D_exp X) (YMFlow.Lib.Resolvent.D_mag X) (YMFlow.Lib.Resolvent.D_col X)).2.2.1
      (Mn X b .coarseP .coarseL n (psM m)) (lfN n (psM m)) (lfN_lead s1 c1) rM.toClass (z fun R => Mn_leadL (cs_P b) (cs_L b) R)
    exact Rep.ofClass hb (h1.2.1 (D_const X b))
  · have h1 := (hC b hb X hX .coarseL .coarseL .coarseP 1 Kc ck.jk.exp ck.jk.mag ck.jk.col).2.2.2
      (Mn X b .coarseP .coarseL n (psM m)) (lfN n (swp (psM m))) (lfN_lead (s1.comp fun p : Rg × Option Dir × Option Dir ×
        LieIdx N × LieIdx N => (p.1, p.2.2.1, p.2.1, p.2.2.2)) fun R o o' x => c1 R o' o x) rM.toClass
      (z fun R => Mn_leadR (cs_P b) (cs_L b) R)
    have h2 := Rep.ofClass hb (h1.2.2.1 ck.aff)
    exact h2.congr fun R _ => by rw [ck.sy]
  · have e1 : Mn X b .coarseP .coarseL n (psM m) R n = kk lkP lkL (m ⟨R, hR⟩) := (vM R).2.trans (psM_kd m ⟨R, hR⟩)
    refine ⟨?_, (vM R).1, ?_, ?_⟩
    · refine inv_oF X iok_pt iok_link fun k x e => ?_
      rw [psM_kd m ⟨R, hR⟩]
      show ((1 : ℝ) * -1) • (if k = n then _ else 0 : LieEnd N) = if k = n then _ else 0
      split_ifs
      · rw [one_mul, neg_one_smul]
        exact congrFun (congrFun (hm ⟨R, hR⟩).1 x) e
      · exact smul_zero _
    · rw [e1]; exact (hm ⟨R, hR⟩).2.1
    · rw [e1]; exact (hm ⟨R, hR⟩).2.2

/-- The residual after the step. -/
theorem next (hb : 1 ≤ b) (ck : CK X b Kc) (n : Fin 3) (st : St X b Kc n c h) {M : ℝ → TKer N (Pt ℤ) (Link ℤ)}
    (rM : Rep X b .coarseP .coarseL 1 M) (r1 : Rep X b .coarseL .coarseL 0 (fun R => (Dker0 X).mul (M R)))
    (r2 : Rep X b .coarseP .coarseL (-1) (fun R => (M R).mul Kc))
    (hM : ∀ R : ℝ, 2 ≤ R → (M R).CommInversion ptSites linkSites ∧ Van n (M R) ∧ Lib.Resolvent.pp (M R n) (Kc 0) = h R n ∧
        Lib.Resolvent.pp (DD0 N) (M R n) + aj (Lib.Resolvent.pp (DD0 N) (M R n)) = c R n) :
    St X b Kc (n + 1) (fun R => c R - ((Dker0 X).mul (M R) + ((Dker0 X).mul (M R)).adj)) (fun R => h R - (M R).mul Kc) := by
  have D0 : Dker0 X 0 = DD0 N := Dker0_zero X
  haveI : Fact (1 ≤ b) := ⟨hb⟩
  have lD : LT b .coarseL .coarseP (Dker0 X) := (D_jk X b).lt
  have lK : LT b .coarseL .coarseL Kc := ck.jk.lt
  have e0 : ∀ R : ℝ, 2 ≤ R → ((Dker0 X).mul (M R)).adj = (M R).adj.mul (Dker0 X).adj := fun R hR => mul_adj_lg lD (rM.gt hR)
  have dk : (Dker0 X).adj.mul Kc = 0 := by
    have h1 := congrArg TKer.adj ck.kd
    rw [mul_adj_lg lK lD.gt, ck.sy] at h1
    exact h1
  refine ⟨st.rc.sub (r1.add (r1.adj hb)), st.rh.sub r2, fun R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun R hR => ?_,
    fun R hR => ?_, fun R hR => ?_, fun R hR => ?_⟩
  · obtain ⟨-, m1, -, m3⟩ := hM R hR
    have v1 := m1.mul_r (Dker0 X)
    have v2 : Van n ((Dker0 X).mul (M R) + ((Dker0 X).mul (M R)).adj) := fun k hk => by
      show (Dker0 X).mul (M R) k + ((Dker0 X).mul (M R)).adj k = 0
      rw [v1.1 k hk, v1.1.adj k hk, add_zero]
    refine ((st.vc R hR).sub v2).succ ?_
    show c R n - ((Dker0 X).mul (M R) n + aj ((Dker0 X).mul (M R) n)) = 0
    rw [v1.2, D0, m3, sub_self]
  · obtain ⟨-, m1, m2, -⟩ := hM R hR
    have v1 := m1.mul_l Kc
    refine ((st.vh R hR).sub v1.1).succ ?_
    show h R n - (M R).mul Kc n = 0
    rw [v1.2, m2, sub_self]
  · show (c R).adj - (((Dker0 X).mul (M R)).adj + (Dker0 X).mul (M R)) = _
    rw [st.sym R hR, add_comm]
  · have gM := rM.gt hR
    have gc := st.rc.gt hR
    have gh := st.rh.gt hR
    have g1 := lD.mul_gt gM
    refine oG_inj (b := b) (κ := .coarseL) (κ' := .coarseL) ((gc.sub (g1.add g1.adj)).mul_lt lK) (lD.mul_gt (gh.sub (gM.mul_lt lK))) ?_
    rw [← oGL_mul (gc.sub (g1.add g1.adj)) lK, ← oLG_mul lD (gh.sub (gM.mul_lt lK)), oG_sub gc (g1.add g1.adj), oG_add g1 g1.adj,
      oG_sub gh (gM.mul_lt lK), ← oLG_mul lD gM, e0 R hR, ← oGL_mul gM.adj lD.adj, ← oGL_mul gM lK, sub_mul, add_mul, mul_sub,
      oGL_mul gc lK, oLG_mul lD gh, st.ck R hR, mul_assoc (oG b .coarseL .coarseP (M R).adj), oL_mul lD.adj lK, dk, oL_zero, mul_zero, add_zero,
      mul_assoc]
  · have gM := rM.gt hR
    have gh := st.rh.gt hR
    refine oG_inj (b := b) (κ := .coarseP) (κ' := .coarseP) ((gh.sub (gM.mul_lt lK)).mul_lt lD) gt_zero ?_
    rw [← oGL_mul (gh.sub (gM.mul_lt lK)) lD, oG_sub gh (gM.mul_lt lK), ← oGL_mul gM lK, sub_mul, oGL_mul gh lD, st.hd R hR,
      mul_assoc, oL_mul lK lD, ck.kd, oL_zero, mul_zero, oG_zero, sub_zero]
  · have i1 := inv_mul iok_pt (YMFlow.Lib.Resolvent.D_inv X) (hM R hR).1
    exact YMFlow.Lib.Resolvent.ci_sub (st.ic R hR) (YMFlow.Lib.Resolvent.ci_add i1 (YMFlow.Lib.Resolvent.ci_adj i1))
  · exact YMFlow.Lib.Resolvent.ci_sub (st.ih R hR) (inv_mul iok_link (hM R hR).1 ck.inv)

/-- **The equations on the coarse lattice.** -/
theorem solve (hC : Compositions.Stmt N) (hX : ‖X‖ = 1) (hb : 1 ≤ b) (ck : CK X b Kc) (cp : CP X b Kc G Nk)
    (st : St X b Kc 0 c h) : ∃ M : ℝ → TKer N (Pt ℤ) (Link ℤ), Rep X b .coarseP .coarseL 1 M ∧
      ∀ R : ℝ, 2 ≤ R → (M R).CommInversion ptSites linkSites ∧ (M R).mul Kc = h R ∧
        (Dker0 X).mul (M R) + (M R).adj.mul (Dker0 X).adj = c R := by
  haveI : Fact (1 ≤ b) := ⟨hb⟩
  have lD : LT b .coarseL .coarseP (Dker0 X) := (D_jk X b).lt
  have lK : LT b .coarseL .coarseL Kc := ck.jk.lt
  obtain ⟨M0, a0, b0, c0, d0⟩ := sol_n hC hX hb ck cp 0 st
  have s1 := next hb ck 0 st a0 b0 c0 d0
  obtain ⟨M1, a1, b1, c1, d1⟩ := sol_n hC hX hb ck cp 1 s1
  have s2 := next hb ck 1 s1 a1 b1 c1 d1
  obtain ⟨M2, a2, b2, c2, d2⟩ := sol_n hC hX hb ck cp 2 s2
  have s3 := next hb ck 2 s2 a2 b2 c2 d2
  refine ⟨fun R => M0 R + M1 R + M2 R, (a0.add a1).add a2, fun R hR => ⟨YMFlow.Lib.Resolvent.ci_add (YMFlow.Lib.Resolvent.ci_add (d0 R hR).1 (d1 R hR).1) (d2 R hR).1, ?_, ?_⟩⟩
  · have e1 := (s3.vh R hR).zero
    have e2 : h R = (M0 R).mul Kc + (M1 R).mul Kc + (M2 R).mul Kc := by
      rw [← sub_eq_zero, ← e1]; abel
    rw [e2]
    have g0 := a0.gt hR; have g1 := a1.gt hR; have g2 := a2.gt hR
    refine oG_inj (b := b) (κ := .coarseP) (κ' := .coarseL) (((g0.add g1).add g2).mul_lt lK)
      (((g0.mul_lt lK).add (g1.mul_lt lK)).add (g2.mul_lt lK)) ?_
    rw [← oGL_mul ((g0.add g1).add g2) lK, oG_add (g0.add g1) g2, oG_add g0 g1, oG_add ((g0.mul_lt lK).add (g1.mul_lt lK)) (g2.mul_lt lK),
      oG_add (g0.mul_lt lK) (g1.mul_lt lK), ← oGL_mul g0 lK, ← oGL_mul g1 lK, ← oGL_mul g2 lK, add_mul, add_mul]
  · have e1 := (s3.vc R hR).zero
    have g0 := a0.gt hR; have g1 := a1.gt hR; have g2 := a2.gt hR
    have e3 : (Dker0 X).mul (M0 R + M1 R + M2 R) = (Dker0 X).mul (M0 R) + (Dker0 X).mul (M1 R) + (Dker0 X).mul (M2 R) := by
      refine oG_inj (b := b) (κ := .coarseL) (κ' := .coarseL) (lD.mul_gt ((g0.add g1).add g2))
        (((lD.mul_gt g0).add (lD.mul_gt g1)).add (lD.mul_gt g2)) ?_
      rw [← oLG_mul lD ((g0.add g1).add g2), oG_add (g0.add g1) g2, oG_add g0 g1, oG_add ((lD.mul_gt g0).add (lD.mul_gt g1)) (lD.mul_gt g2),
        oG_add (lD.mul_gt g0) (lD.mul_gt g1), ← oLG_mul lD g0, ← oLG_mul lD g1, ← oLG_mul lD g2, mul_add, mul_add]
    rw [← mul_adj_lg (κ := .coarseL) (κ' := .coarseP) (κ'' := .coarseL) lD ((g0.add g1).add g2), e3, Lib.Resolvent.adj_add', Lib.Resolvent.adj_add', ← sub_eq_zero]
    refine Eq.trans ?_ (neg_eq_zero.2 e1)
    abel

end YMFlow.M3.Proofs.Generator
