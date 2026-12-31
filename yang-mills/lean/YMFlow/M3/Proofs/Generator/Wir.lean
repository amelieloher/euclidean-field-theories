module

public import YMFlow.M3.Proofs.Generator.Jkl
public import YMFlow.M3.Proofs.Generator.RedM
public import YMFlow.M3.Proofs.Generator.Aff
public import YMFlow.M3.Proofs.Generator.Inv
public import YMFlow.M3.Proofs.Generator.Ldp
public import YMFlow.Lib.Ward.PK4
public import YMFlow.Lib.Resolvent.RJ2

/-!
# l.generator, helper: the facts of x.joint

The hypotheses `PF`, `PairF` of the reduction, `CK`, `CP` of the problem on the coarse lattice, and the local covariant
kernels of the joint construction, from x.joint, x.scaling and the validity of the joint data. The covariance of `𝒟∘⁺`
and of `𝒢∘` is read off the pair `(𝒢₊,𝒩₊)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Taylor YMFlow.Lib.Resolvent

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : M2.PertFlow K q} {J : JointData N} {X : Lie N}

theorem fc_van {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'} {s : S} {s' : S'}
    (h : ∀ n, F n s s' = 0) (j : Fin 3) (α β : LieIdx N) : taylorCoeff j (fun t => F.frame X dS dS' t s s' α β) = 0 := by
  have e : (fun t => F.frame X dS dS' t s s' α β) = fun _ => 0 := by
    funext t
    unfold TKer.frame TKer.eval
    rw [Finset.sum_eq_zero fun n _ => by rw [h n, smul_zero], mul_zero]; rfl
  rw [e]; exact taylorCoeff_zero_fun _

/-- The kernel at the flux `b⁻²t` on the fine sites. -/
theorem exp_fine {S S' : Type} {b : ℕ} (hb : 1 ≤ b) {dS dSf : SiteData S} {dS' dS'f : SiteData S'} (hf : IsFine b dS dSf)
    (hf' : IsFine b dS' dS'f) {F : TKer N S S'} (h : F.ExpDecay X dS dS') : (F.fluxScale b).ExpDecay X dSf dS'f := by
  obtain ⟨C, c, hc, h1⟩ := h
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨|C|, c, hc, fun j s s' α β => ?_⟩
  have e1 := congrFun (congrFun (tcM_frame_fine hf hf' X F j s s') α) β
  refine (le_of_eq (congrArg abs e1)).trans ?_
  show |YMFlow.Lib.Gaussian.cb b ^ (j : ℕ) * taylorCoeff j (fun t => F.frame X dS dS' t s s' α β)| ≤ _
  have h2 : |YMFlow.Lib.Gaussian.cb b ^ (j : ℕ)| ≤ 1 := by
    rw [cb_eq, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb1))
  have h3 : enorm4 (dSf.pos s - dS'f.pos s') ≤ enorm4 (dS.pos s - dS'.pos s') := by
    rw [hf.pos, hf'.pos, ← smul_sub, YMFlow.Lib.Misc.enorm4_smul (by positivity)]
    exact mul_le_of_le_one_left (YMFlow.Lib.Misc.enorm4_nonneg _) (inv_le_one_of_one_le₀ hb1)
  rw [abs_mul]
  calc _ ≤ 1 * (C * Real.exp (-(c * enorm4 (dS.pos s - dS'.pos s')))) := mul_le_mul h2 (h1 j s s' α β) (abs_nonneg _) zero_le_one
    _ ≤ |C| * Real.exp (-(c * enorm4 (dS.pos s - dS'.pos s'))) := by
      rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ _ := by gcongr

theorem jk_Df (hb : 1 ≤ K.b) : Jk X K.b .fineL .fineP (Dker0 (fineX K.b X)) := by
  rw [YMFlow.Lib.Gaussian.Dker0_fineX]
  exact ⟨exp_fine hb (isFine_link _) (isFine_pt _) (D_exp X), commMagnetic_fine hb (isFine_link _) (isFine_pt _) (YMFlow.Lib.Resolvent.D_mag X),
    commColourX_fluxScale (YMFlow.Lib.Resolvent.D_col X) _⟩

theorem oL_inj {b : ℕ} [Fact (1 ≤ b)] {κ κ' : JSpace} {F G : TKer N κ.Ty κ'.Ty} (hF : LT b κ κ' F) (hG : LT b κ κ' G)
    (h : oL b κ κ' F = oL b κ κ' G) : F = G := YMFlow.Lib.Resolvent.ext_lab (bl_inj (by rw [← oL_l hF, h, oL_l hG]))

theorem jk_I (hb : 1 ≤ K.b) (hV : J.ValidGap K (Fd.Winf 0) X) : Jk X K.b .fineL .coarseL J.I := by
  obtain ⟨-, -, ⟨r, hr⟩, h2, h3, -, -⟩ := hV
  exact jk_range hb h2 h3 (r := r) hr

section Facts

variable (hJo : Joint.Stmt N ε K) (hS : Scaling.Stmt N ε K) (hq : 2 ≤ q) (hX : ‖X‖ = 1) (hV : J.Valid K (Fd.Winf 0) X)
include hJo hq hX hV

theorem jk_XiF : Jk X K.b .joint .fineL (XiF K X) ∧ (XiF K X).CommInversion (jointLinkSites K.b) (fineLinkSites K.b) := by
  obtain ⟨cg, -, h⟩ := hJo q hq Fd
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, p, e, -⟩ := h7 J hV.2
  exact ⟨⟨e, p.1, p.2.1⟩, p.2.2.1⟩

theorem jk_Xc : Jk X K.b .joint .coarseL (XiC (J.Itil K X)) ∧
    (XiC (J.Itil K X)).CommInversion (jointLinkSites K.b) linkSites := by
  obtain ⟨cg, -, h⟩ := hJo q hq Fd
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, p, e, -⟩ := h7 J hV.2
  exact ⟨⟨e, p.1, p.2.1⟩, p.2.2.1⟩

theorem jk_I0 : Jk X K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I) ∧
    (Itilde0 K X J.So J.Go J.I).CommInversion (finePtSites K.b) ptSites := by
  obtain ⟨cg, -, h⟩ := hJo q hq Fd
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, p, e, -⟩ := h7 J hV.2
  exact ⟨⟨e, p.1, p.2.1⟩, p.2.2.1⟩

include hS in
/-- The facts of the reduction. -/
theorem mk_PF : PF K (Fd.Winf 0) X J := by
  have hb : 1 ≤ K.b := (fact_b K).1
  have hfs := ((hS q (by omega) Fd X hX.le K.b hb).1 J.Gc J.Sc hV.1).1
  obtain ⟨kd, ks⟩ := fund_KD hfs
  have jF := (jk_XiF hJo hq hX hV).1.exp
  have lQ : LT K.b .coarseL .fineL (QprimeKer K X) := by
    obtain ⟨C, c, hc, h1⟩ := jF
    exact lt_exp ⟨C, c, hc, fun j s s' α β => h1 j (Sum.inr s) s' α β⟩
  obtain ⟨cg, -, h⟩ := hJo q hq Fd
  obtain ⟨⟨-, hKj⟩, ⟨-, -, hQD⟩, -, -, -, -, h7, -⟩ := h X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r1, r2, r3, r4⟩ := h7 J hV.2
  rw [hKj] at r3 r4
  exact
  { lf :=
    { Q := lQ
      Kf := ll_fine (d := linkSites) (d' := linkSites) hb (fun _ => rfl) (fun _ => rfl) (YMFlow.Lib.Ward.ll_Kker _ _)
      Df := (jk_Df hb).lt
      Dc := ll_Dker X
      Kc := YMFlow.Lib.Ward.ll_Kker _ _
      So := lt_exp hV.2.1.2.1
      Go := lt_exp hV.2.2.1.2.1
      I := (jk_I hb hV.2).lt
      I0 := (jk_I0 hJo hq hX hV).1.lt }
    gap := hV.2
    kd := kd
    ks := ks
    qd := hQD
    ri := r1
    di := r2
    xkx := r3
    xkp := r4 }

/-- The two pairs. -/
theorem mk_pairs {R : ℝ} (hR : 2 ≤ R) : PairF K (Fd.Winf 0) X (J.pairMinus K X R).1 (J.pairMinus K X R).2 ∧
    PairF K (Fd.Winf 0) X (J.pairPlus K X R).1 (J.pairPlus K X R).2 := by
  obtain ⟨cg, -, h⟩ := hJo q hq Fd
  obtain ⟨⟨-, hKj⟩, -, -, -, -, -, -, h8⟩ := h X hX
  obtain ⟨-, -, -, -, -, -, -, -, p, p'⟩ := h8 J hV R hR
  rw [hKj, jointDker_eq] at p p'
  have key : ∀ {G : TKer N JLink JLink} {Nk : TKer N (Pt ℤ) JLink}, IsPairS X (fun _ => True) (jointLinkSites K.b)
      (finePtSites K.b) (Kb K (Fd.Winf 0) X) (Db K X) TKer.one G Nk → PairF K (Fd.Winf 0) X G Nk := by
    rintro G Nk ⟨s, -, -, -, g, -, -, -, n, -, -, -, -, e1, e2, -⟩
    exact ⟨gt_poly g, gt_poly n, by funext n e e'; exact (s n e' e).symm, e1, e2⟩
  exact ⟨key p, key p'⟩

/-- The symmetries of the two pairs. -/
theorem pair_sym {R : ℝ} (hR : 2 ≤ R) :
    ((J.pairMinus K X R).1.CommInversion (jointLinkSites K.b) (jointLinkSites K.b) ∧
      (J.pairMinus K X R).2.CommInversion (finePtSites K.b) (jointLinkSites K.b)) ∧
    ((J.pairPlus K X R).1.CommMagnetic X (jointLinkSites K.b) (jointLinkSites K.b) ∧ (J.pairPlus K X R).1.CommColourX X ∧
      (J.pairPlus K X R).1.CommInversion (jointLinkSites K.b) (jointLinkSites K.b)) ∧
    (J.pairPlus K X R).2.CommMagnetic X (finePtSites K.b) (jointLinkSites K.b) ∧ (J.pairPlus K X R).2.CommColourX X ∧
      (J.pairPlus K X R).2.CommInversion (finePtSites K.b) (jointLinkSites K.b) := by
  obtain ⟨cg, -, h⟩ := hJo q hq Fd
  obtain ⟨-, -, -, -, -, -, -, h8⟩ := h X hX
  obtain ⟨-, -, -, -, -, -, -, -, p, p'⟩ := h8 J hV R hR
  exact ⟨⟨p.2.2.2.1, p.2.2.2.2.2.2.2.1⟩, ⟨p'.2.1, p'.2.2.1, p'.2.2.2.1⟩, p'.2.2.2.2.2.1, p'.2.2.2.2.2.2.1, p'.2.2.2.2.2.2.2.1⟩

end Facts

end YMFlow.M3.Proofs.Generator
