module

public import YMFlow.M3.Proofs.Ends.RetTwo

/-!
# l.ends, helper: the retained theory at `ϑ = 1` is that of one lattice

`ret2`: the effective second derivative. `low_one`: the graphs `low` of the effective vertices with the line `𝒢_R` are those of one lattice, at the order `t²`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {X : Lie N} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} {W0 : LocalAction N c₀ Cj₀}
  {W1 : LocalAction N c₁ Cj₁} {H : HaarChart N} {J : JointData N}

theorem gt_sm {b : ℕ} (hb : 0 < b) (M : GLab N → JLab N → T3) (i : JLab N) : Sm fun p : GLab N × JLab N => M p.1 p.2 * jD1 b X i p.2 p.1 :=
  sm_fin ((sJ_fin hb i.1).prod (lab_fin i.1)) fun p hp => by
    obtain ⟨h1, h2⟩ := dker_supp hb _ _ _ (right_ne_zero_of_mul hp)
    have a0 : i.1 = p.2.1 := h1 0
    exact ⟨show i.1 ∈ sJ b p.1.1 from a0 ▸ h2, a0.symm⟩

/-- The tadpole of the gapped pair, in its three parts. -/
theorem pG_eq {Gg : TKer N JLink JLink} {No : TKer N (Pt ℤ) JLink} (h : GKer K.b X Gg No) (i : JLab N) :
    pG W0 W1 H K X Gg No i = wV K X W1 H ![i] + (1 / 2 : ℝ) • tad (phV K X W0) (kf Gg) i + (-1 : ℝ) • gt (jD1 K.b X) (tl No.lab) i := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  have vg := ker_vx (sok_jointLink hb) (finCell_jointLink hb) h.gm h.gc h.ge
  have e := tdp_eq (Sp := jointSpace K W0 X W1 H) (G := Gg.lab) (Nk := No.lab) h.gs i
    ((tad_fold (cp := jCellPt K.b) (stOk_joint hb) vV vg.tp).1 i) (gt_sm hb _ i)
  have k : ∀ a b : T3, a - b = a + (-1 : ℝ) • b := fun a b => by rw [neg_one_smul, sub_eq_add_neg]
  exact e.trans (k _ _)

theorem wV_one_vx : Vx X (jointLinkSites K.b) fun x : Fin 1 → JLab N => wV K X W1 H ![x 0] := by
  have e : (fun x : Fin 1 → JLab N => wV K X W1 H ![x 0]) = fun x : Fin 1 → JLab N => wV K X W1 H x :=
    funext fun x => congrArg _ (funext fun r => by fin_cases r; rfl)
  rw [e]
  exact wV_vx W1 H 0

theorem gt_vx {Gg : TKer N JLink JLink} {No : TKer N (Pt ℤ) JLink} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)
    (h : GKer K.b X Gg No) : Vx X (jointLinkSites K.b) fun x : Fin 1 → JLab N => gt (jD1 K.b X) (tl No.lab) (x 0) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  have vg := ker_vx (sok_jointLink hb) (finCell_jointLink hb) h.gm h.gc h.ge
  have t2 := (tad_fold (cp := jCellPt K.b) (stOk_joint hb) vV vg.tp).2
  have e : (fun x : Fin 1 → JLab N => gt (jD1 K.b X) (tl No.lab) (x 0)) = fun x : Fin 1 → JLab N =>
      (wV K X W1 H ![x 0] + (1 / 2 : ℝ) • tad (phV K X W0) (kf Gg) (x 0)) + (-1 : ℝ) • pG W0 W1 H K X Gg No (x 0) := funext fun x => by
    have k : ∀ a b : T3, b = a + (-1 : ℝ) • (a + (-1 : ℝ) • b) := fun a b => by module
    rw [pG_eq h]
    exact k _ _
  rw [e]
  exact (wV_one_vx.add (t2.const (1 / 2))).add ((pG_vx W0 W1 H h).const (-1))

/-- **The retained second derivative.** -/
theorem ret2 {τ a₁ : ℝ} (hτ : CpTau K X τ) (h : Retained.EnergyTwo K W0 W1 H X J a₁)
    (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (a : Fin 2 → FLab N) :
    app (fun _ => tr (LP (J.Itil K X))) (W2r (phV K X W0) (phQ K X W0) (wG W1 H K X (TKer.jrow (DcircPlus K X J.So) 0)) (gg1 (jD1 K.b X) (nJ K X J))
      (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (gJ J)) (lz Sum.inr a) =
      oW W1.toLocalTerms H X a + a₁ • oK W0.toLocalTerms X a := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have vV : Vx X (jointLinkSites K.b) (phV K X W0 : (Fin 3 → JLab N) → T3) := phV_vx W0 2
  have vg : Vx X (jointLinkSites K.b) (gJ J) := ker_vx (sok_jointLink hb) (finCell_jointLink hb) hg.gm hg.gc hg.ge
  have v1 : Vx X (jointLinkSites K.b) fun x : Fin 1 → JLab N => wV K X W1 H ![x 0] := wV_one_vx
  have v3 := gt_vx W0 W1 H hg
  have v2 := (tad_fold (cp := jCellPt K.b) (stOk_joint hb) vV vg.tp).2
  have hq := fun n => h a n
  obtain ⟨s1, a1, b1⟩ := ho_W (W1 := W1) (H := H) fun n => (hq n).1
  obtain ⟨s2, a2, b2⟩ := ho_G2 fun n => (hq n).2.1
  obtain ⟨s3, a3, b3⟩ := ho_G1 fun n => (hq n).2.2.1
  obtain ⟨s4, a4, b4⟩ := ho_Q (W0 := W0) vg fun n => (hq n).2.2.2.1
  obtain ⟨s5, a5, b5⟩ := ho_L (W0 := W0) vg hτ hg.gs fun n => (hq n).2.2.2.2.1
  obtain ⟨s6, a6, b6⟩ := ho_TW (W0 := W0) (W1 := W1) (H := H) vg v1 fun n => (hq n).2.2.2.2.2.1
  obtain ⟨s7, a7, b7⟩ := ho_TG (W0 := W0) vg v3 (gt_sm hb _) fun n => (hq n).2.2.2.2.2.2.1
  obtain ⟨s8, a8, b8⟩ := ho_TL (W0 := W0) vg hg.gs fun n => (hq n).2.2.2.2.2.2.2.1
  have hT := ((((a1.add (a2.const_smul (-1 : ℝ))).add a3).add (a4.const_smul (1 / 2 : ℝ))).add (a5.const_smul (-(1 / 2) : ℝ))).add
    (((a6.add (a8.const_smul (1 / 2 : ℝ))).add (a7.const_smul (-1 : ℝ))).const_smul (-1 : ℝ))
  have hU : ∀ z, U6 (phV K X W0) (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (gJ J) z =
      U6 (phV K X W0) (fun i => wV K X W1 H ![i]) (gJ J) z + (1 / 2 : ℝ) • U6 (phV K X W0) (tad (phV K X W0) (gJ J)) (gJ J) z +
        (-1 : ℝ) • U6 (phV K X W0) (gt (jD1 K.b X) (nJ K X J)) (gJ J) z := fun z => by
    rw [← U6_lin (p₁ := fun i => wV K X W1 H ![i]) (p₂ := tad (phV K X W0) (gJ J)) (p₃ := gt (jD1 K.b X) (nJ K X J)) (stJ K) vV vg v1 v2 v3 z]
    exact congrArg (fun p => U6 (phV K X W0) p (gJ J) z) (funext fun i => pG_eq hg i)
  rw [app_xi]
  refine Eq.trans (tsum_congr fun z => ?_) (hT.tsum_eq.trans (T3.ext fun n => ?_))
  · have e : W2r (phV K X W0) (phQ K X W0) (wG W1 H K X (TKer.jrow (DcircPlus K X J.So) 0)) (gg1 (jD1 K.b X) (nJ K X J))
        (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (gJ J) z =
        wV K X W1 H z + (-1 : ℝ) • gg2 (jD2 K.b X) (nJ K X J) z + gg1 (jD1 K.b X) (nJ K X J) z + (1 / 2 : ℝ) • U2 (phQ K X W0) (gJ J) z +
          (-(1 / 2) : ℝ) • U4 (phV K X W0) (gJ J) z + (-1 : ℝ) • (U6 (phV K X W0) (fun i => wV K X W1 H ![i]) (gJ J) z +
            (1 / 2 : ℝ) • U6 (phV K X W0) (tad (phV K X W0) (gJ J)) (gJ J) z + (-1 : ℝ) • U6 (phV K X W0) (gt (jD1 K.b X) (nJ K X J)) (gJ J) z) := by
      rw [← hU z]; rfl
    rw [e]
    simp only [mul_add, mTs]
  · have := (hq n).2.2.2.2.2.2.2.2
    rw [b1 n, b2 n, b3 n, b4 n, b5 n, b6 n, b7 n, b8 n] at this
    have k : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : ℝ, x1 + -1 * x2 + x3 + 1 / 2 * x4 + -(1 / 2) * x5 + -1 * (x6 + 1 / 2 * x8 + -1 * x7) =
        x1 - x2 + x3 + 1 / 2 * x4 - 1 / 2 * x5 - (x6 - x7 + 1 / 2 * x8) := fun _ _ _ _ _ _ _ _ => by ring
    simp only [T3.add_apply, T3.smul_apply]
    exact (k _ _ _ _ _ _ _ _).trans this

/-- **The retained graphs at `ϑ = 1`** are those of one lattice, at the order `t²`. -/
theorem low_one {τ a₁ : ℝ} (hτ : CpTau K X τ) (h3 : Retained.Cubic K W0 X J) (h4 : Retained.Quartic K W0 X J) (h2 : Retained.EnergyTwo K W0 W1 H X J a₁)
    (hg : GKer K.b X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) {Gc : TKer N (Link ℤ) (Link ℤ)} {Nc : TKer N (Pt ℤ) (Link ℤ)}
    (hP : IsPair W0.toLocalTerms X Gc Nc) (χ : ℝ → ℝ) (R : ℝ) :
    (low (jCellPt K.b) (app (fun _ => tr (LP (J.Itil K X))) (phV K X W0)) (app (fun _ => tr (LP (J.Itil K X))) (F4r (phV K X W0) (phQ K X W0) (gJ J)))
      (app (fun _ => tr (LP (J.Itil K X))) (W2r (phV K X W0) (phQ K X W0) (wG W1 H K X (TKer.jrow (DcircPlus K X J.So) 0)) (gg1 (jD1 K.b X) (nJ K X J))
        (pG W0 W1 H K X (TKer.jblock J.Go 0 0 0) (TKer.jrow (DcircPlus K X J.So) 0)) (gJ J))) (psi3 (jointLinkSites K.b) χ R) (GP Gc)) 2 =
      (low (fun e : Link ℤ => e.1) (oV W0.toLocalTerms X) (oQ W0.toLocalTerms X) (oW W1.toLocalTerms H X) (psi3 linkSites χ R) (ln Gc.lab)) 2 := by
  rw [fC_ret Sum.inr_injective (GP_supp Gc), ← low_shift W0.toLocalTerms W1.toLocalTerms H hP a₁]
  have e3 := funext fun z => ret3 h3 z
  have e4 := funext fun z => ret4 h4 hg z
  have e2 := funext fun z => ret2 (H := H) hτ h2 hg z
  rw [e3, e4, e2]
  rfl

end YMFlow.M3.Proofs.Ends
