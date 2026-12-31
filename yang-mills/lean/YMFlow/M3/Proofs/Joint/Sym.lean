module

public import YMFlow.M3.Proofs.Joint.Gop
public import YMFlow.Lib.Resolvent.RX3

/-!
# x.joint, clause (7): the symmetries and the decay of `Ξ_f`, `Ξ_c`, `Ĩ₀`

The kernels are in `YMFlow.Lib.Resolvent.Gd` by closure, and commute with the inversion: `Ĩ₀` because the image of `𝓘₀` under the inversion is
another extension (B:439), on which `Ĩ₀` does not depend.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward YMFlow.Lib.Taylor

variable {N : ℕ} {X : Lie N} {b : ℕ} {κ κ' : JSpace}

/-! ## Columns on the joint space -/

theorem gd_jcol {A : TKer N JSpace.fineL.Ty κ'.Ty} {B : TKer N JSpace.coarseL.Ty κ'.Ty}
    (hA : YMFlow.Lib.Resolvent.Gd X b .fineL κ' A) (hB : YMFlow.Lib.Resolvent.Gd X b .coarseL κ' B) : YMFlow.Lib.Resolvent.Gd X b .joint κ' (TKer.jcol A B) := by
  obtain ⟨C, c, hC, hc, h⟩ := expDecay_iff.1 hA.dec
  obtain ⟨C', c', hC', hc', h'⟩ := expDecay_iff.1 hB.dec
  refine ⟨fun u hu n s s' α β => ?_, fun n s s' => ?_, expDecay_iff.2 ⟨max C C', min c c', le_max_of_le_left hC,
    lt_min hc hc', fun j s s' => ?_⟩⟩
  · rcases s with e | e
    · exact hA.mag u hu n e s' α β
    · exact hB.mag u hu n e s' α β
  · rcases s with e | e
    · exact hA.col n e s'
    · exact hB.col n e s'
  · have hm : ∀ {C₁ c₁ : ℝ} (v : Dir → ℝ), 0 ≤ C₁ → C₁ ≤ max C C' → min c c' ≤ c₁ →
        C₁ * Real.exp (-(c₁ * enorm4 v)) ≤ max C C' * Real.exp (-(min c c' * enorm4 v)) := fun v h0 h1 h2 =>
      mul_le_mul h1 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h2 (YMFlow.Lib.Misc.enorm4_nonneg v))))
        (Real.exp_pos _).le (h0.trans h1)
    rcases s with e | e
    · exact (h j e s').trans (hm _ hC (le_max_left _ _) (min_le_left _ _))
    · exact (h' j e s').trans (hm _ hC' (le_max_right _ _) (min_le_right _ _))

theorem ci_jcol {S' : Type} {dS' : SiteData S'} {A B : TKer N (Link ℤ) S'}
    (hA : A.CommInversion (fineLinkSites b) dS') (hB : B.CommInversion linkSites dS') :
    (TKer.jcol A B).CommInversion (jointLinkSites b) dS' := fun n s s' => by
  rcases s with e | e
  · exact hA n e s'
  · exact hB n e s'

/-- The symmetries of a pair from the class `YMFlow.Lib.Resolvent.Gd`. -/
theorem Gd.pairSymm (hb : 1 ≤ b) {F : TKer N κ.Ty κ'.Ty} (h : YMFlow.Lib.Resolvent.Gd X b κ κ' F)
    (hi : F.CommInversion (κ.sites b) (κ'.sites b)) : F.PairSymm X (κ.sites b) (κ'.sites b) :=
  ⟨h.mag, h.col, hi, poly_of_gg ((Gd.loc (h := h)).gg (isWt_sites hb κ) (isWt_sites hb κ'))⟩

/-! ## The inversion and the decay -/

theorem expDecay_conjI {F : TKer N κ.Ty κ'.Ty} (h : F.ExpDecay X (κ.sites b) (κ'.sites b)) :
    (conjI κ κ' b F).ExpDecay X (κ.sites b) (κ'.sites b) := by
  obtain ⟨C, c, hc, h⟩ := h
  refine ⟨C, c, hc, fun j s s' α β => ?_⟩
  have h1 := h j ((κ.sites b).inv s) ((κ'.sites b).inv s') α β
  set σ := (κ.sites b).invSign s * (κ'.sites b).invSign s'
  have e : (fun t => (conjI κ κ' b F).frame X (κ.sites b) (κ'.sites b) t s s' α β) =
      fun t => σ * F.frame X (κ.sites b) (κ'.sites b) t ((κ.sites b).inv s) ((κ'.sites b).inv s') α β := by
    funext t
    have e1 : (conjI κ κ' b F).eval t s s' = σ • F.eval t ((κ.sites b).inv s) ((κ'.sites b).inv s') := by
      unfold TKer.eval conjI
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ => smul_comm _ _ _
    unfold TKer.frame
    rw [e1, pos_inv, pos_inv, Upsilon_neg_neg, Matrix.mul_smul]
    rfl
  have hσ : |σ| = 1 := by rw [abs_mul, abs_invSign, abs_invSign, one_mul]
  rw [e, YMFlow.Lib.Taylor.taylorCoeff_const_mul, abs_mul, hσ, one_mul]
  refine h1.trans (le_of_eq ?_)
  rw [pos_inv, pos_inv, show -(κ.sites b).pos s - -(κ'.sites b).pos s' = -((κ.sites b).pos s - (κ'.sites b).pos s') by
    abel, enorm4_neg]

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj)

variable {K} {J : JointData N} (hX : ‖X‖ = 1) (hm : YMFlow.Lib.Resolvent.Mems K X J) (hI : IsInterp K X J.I)
include hm

theorem Mems.Dp : YMFlow.Lib.Resolvent.Gd X K.b .fineP .fineL (DcircPlus K X J.So) :=
  (Gd.mul (hF := hm.S)) (oneLeb K) ((Gd.adj (hF := (gd_fineD (oneLeb K)))) (oneLeb K))

theorem Mems.Dpi : (DcircPlus K X J.So).CommInversion (finePtSites K.b) (fineLinkSites K.b) :=
  ci_mul (b := K.b) (κ := .fineP) (κ₀ := .fineP) (κ' := .fineL) hm.Si (Lib.Resolvent.ci_adj (fineD_inv K.b X))

theorem Mems.Pi : YMFlow.Lib.Resolvent.Gd X K.b .fineL .fineL (PiCirc K X J.So) :=
  (Gd.sub (hF := (gd_one (oneLeb K) .fineL))) ((Gd.mul (hF := (gd_fineD (oneLeb K)))) (oneLeb K) (Mems.Dp (hm := hm)))

omit hm in
theorem one_ci (κ : JSpace) [DecidableEq κ.Ty] : (TKer.one : TKer N κ.Ty κ.Ty).CommInversion (κ.sites b) (κ.sites b) :=
  ci_one (inv_inv_sites κ) (invSign_sq κ)

theorem Mems.Pii : (PiCirc K X J.So).CommInversion (fineLinkSites K.b) (fineLinkSites K.b) :=
  Lib.Resolvent.ci_sub (one_ci .fineL) (ci_mul (b := K.b) (κ := .fineL) (κ₀ := .fineP) (κ' := .fineL) (fineD_inv K.b X) (Mems.Dpi (hm := hm)))

include hX hI

theorem Mems.It : YMFlow.Lib.Resolvent.Gd X K.b .fineL .coarseL (J.Itil K X) :=
  (Gd.add (hF := ((Gd.mul (hF := hm.G)) (oneLeb K) ((Gd.adj (hF := (gd_Q K hX))) (oneLeb K)))))
    ((Gd.mul (hF := ((Gd.sub (hF := (gd_one (oneLeb K) .fineL))) (Mems.Pi (hm := hm))))) (oneLeb K) (gd_interp K hI))

theorem Mems.Iti : (J.Itil K X).CommInversion (fineLinkSites K.b) linkSites :=
  Lib.Resolvent.ci_add (ci_mul (b := K.b) (κ := .fineL) (κ₀ := .fineL) (κ' := .coarseL) hm.Gi (Lib.Resolvent.ci_adj (Q_inv K hX)))
    (ci_mul (b := K.b) (κ := .fineL) (κ₀ := .fineL) (κ' := .coarseL) (Lib.Resolvent.ci_sub (one_ci .fineL) (Mems.Pii (hm := hm))) hI.2.2.2.1)

theorem Mems.I0 : YMFlow.Lib.Resolvent.Gd X K.b .fineP .coarseP (Itilde0 K X J.So J.Go J.I) :=
  (Gd.sub (hF := (gd_I0 K))) ((Gd.mul (hF := (Mems.Dp (hm := hm)))) (oneLeb K) ((Gd.sub (hF := ((Gd.mul (hF := (gd_Df (oneLeb K)))) (oneLeb K) (gd_I0 K))))
    ((Gd.mul (hF := ((Mems.It (hm := hm)) hX hI))) (oneLeb K) (gd_Dc (oneLeb K)))))

omit hm hX hI in
theorem conjI_sub (F G : TKer N κ.Ty κ'.Ty) : conjI κ κ' b (F - G) = conjI κ κ' b F - conjI κ κ' b G := by
  funext n s s'
  exact smul_sub _ _ _

omit hm hX hI in
theorem conjI_I0_coarse (K : Construction N ε) (X : Lie N) (n : Fin 3) (y y' : Pt ℤ) :
    conjI .fineP .coarseP K.b (IzeroKer K X) n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0 := by
  show ((1 : ℝ) * 1) • IzeroKer K X n (-coarseZ K.b y) (-y') = _
  rw [show -coarseZ K.b y = coarseZ K.b (-y) from funext fun i => by simp [coarseZ], IzeroKer_coarseZ, one_mul,
    one_smul]
  simp only [neg_inj]

include W0 in
theorem Mems.I0i (hS : IsGappedLapInv K X J.So) (hG : IsGcirc K W0 X J.So J.Go) :
    (Itilde0 K X J.So J.Go J.I).CommInversion (finePtSites K.b) ptSites := by
  have hb := oneLeb K
  set Ic : TKer N (Pt ℤ) (Pt ℤ) := conjI .fineP .coarseP K.b (IzeroKer K X) with hIc
  have hIt : conjI .fineL .coarseL K.b (Itilde K X J.So J.Go J.I) = Itilde K X J.So J.Go J.I :=
    conjI_eq ((Mems.Iti (hm := hm)) hX hI)
  have e1 : conjI .fineP .coarseP K.b (Itilde0 K X J.So J.Go J.I) = Itilde0Of K X Ic J.So J.Go J.I := by
    unfold Itilde0 Itilde0Of
    rw [conjI_sub, conjI_mul (κ := .fineP) (κ₀ := .fineL) (κ' := .coarseP), conjI_sub,
      conjI_mul (κ := .fineL) (κ₀ := .fineP) (κ' := .coarseP), conjI_mul (κ := .fineL) (κ₀ := .coarseL) (κ' := .coarseP),
      conjI_eq (κ := .fineP) (κ' := .fineL) (Mems.Dpi (hm := hm)), conjI_eq (κ := .fineL) (κ' := .fineP) (Df_inv K.b X),
      hIt, conjI_eq (κ := .coarseL) (κ' := .coarseP) (Lib.Resolvent.D_inv X)]
  have hE : (Ic - IzeroKer K X).ExpDecay X (finePtSites K.b) ptSites := by
    rw [sub_eq_add_neg]
    exact expDecay_add (expDecay_conjI (κ := .fineP) (κ' := .coarseP) (gd_I0 K).dec) (expDecay_neg (gd_I0 K).dec)
  have hE0 : ∀ n x y, InCoarseZ K.b x → (Ic - IzeroKer K X) n x y = 0 := fun n x y hx => by
    obtain ⟨z, rfl⟩ : ∃ z, x = coarseZ K.b z := by
      choose z hz using hx
      exact ⟨z, funext hz⟩
    show Ic n _ y - IzeroKer K X n _ y = 0
    rw [hIc, conjI_I0_coarse, IzeroKer_coarseZ, sub_self]
  have e2 := clause7_iii K W0 hS hG hI _ hE hE0
  rw [add_sub_cancel, ← e1] at e2
  exact fun n s s' => congrFun (congrFun (congrFun e2 n) s) s'

include W0 in
/-- **The symmetries and the decay in (7).** -/
theorem clause7_sym (hS : IsGappedLapInv K X J.So) (hG : IsGcirc K W0 X J.So J.Go) :
    (XiF K X).PairSymm X (jointLinkSites K.b) (fineLinkSites K.b) ∧
    (XiF K X).ExpDecay X (jointLinkSites K.b) (fineLinkSites K.b) ∧
    (XiC (J.Itil K X)).PairSymm X (jointLinkSites K.b) linkSites ∧
    (XiC (J.Itil K X)).ExpDecay X (jointLinkSites K.b) linkSites ∧
    (Itilde0 K X J.So J.Go J.I).PairSymm X (finePtSites K.b) ptSites ∧
    (Itilde0 K X J.So J.Go J.I).ExpDecay X (finePtSites K.b) ptSites := by
  have hb := oneLeb K
  have h1 : YMFlow.Lib.Resolvent.Gd X K.b .joint .fineL (XiF K X) := gd_jcol (gd_one hb .fineL) (gd_Q K hX)
  have h2 : YMFlow.Lib.Resolvent.Gd X K.b .joint .coarseL (XiC (J.Itil K X)) := gd_jcol ((Mems.It (hm := hm)) hX hI) (gd_one hb .coarseL)
  have h3 := (Mems.I0 (hm := hm)) hX hI
  exact ⟨(Gd.pairSymm (h := h1)) hb (ci_jcol (one_ci .fineL) (Q_inv K hX)), h1.dec,
    (Gd.pairSymm (h := h2)) hb (ci_jcol ((Mems.Iti (hm := hm)) hX hI) (one_ci (b := K.b) .coarseL)), h2.dec,
    (Gd.pairSymm (h := h3)) hb ((Mems.I0i (hm := hm)) W0 hX hI hS hG), h3.dec⟩

end YMFlow.M3.Proofs.Joint
