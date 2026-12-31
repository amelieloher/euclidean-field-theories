module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Unif
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06

/-!
# Local functions of the coarse field

`Ob L ρB M C l e₀ e₁ F`: the scalar function `F` of the coarse field in the ball of radius `ρB` has derivatives bounded by
`M`, decays in the distance of its anchors `e₀`, `e₁`, and depends on the coarse field locally around `e₀`. The four
functions of x.critcoeff are of this kind: the critical field, the second derivative, its inverse and its logarithm.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

/-- A function of the coarse field which is smooth, decays and is local, with the constants `M`, `C`, `l`. -/
structure Ob (L : Lib.Critical.Lat R Rc) (ρB : ℝ) (M : ℕ → ℝ) (C l : ℝ) (e₀ e₁ : Link R)
    (F : lp (fun _ : Link Rc => Lie N) ∞ → ℝ) : Prop where
  bd : Lib.Resolvent.BD M F (Metric.ball 0 ρB)
  dec : ∀ B, ‖B‖ < ρB → |F B| ≤ C * Real.exp (-(l * L.d e₀ e₁))
  loc : ∀ m, 0 ≤ m → ∀ B B' : lp (fun _ : Link Rc => Lie N) ∞, ‖B‖ < ρB → ‖B'‖ < ρB →
    (∀ f, ‖(B - B') f‖ ≤ m * Real.exp (l * L.d e₀ (L.rdQ f lk1))) → |F B - F B'| ≤ C * m

theorem Ob.weaken {L : Lib.Critical.Lat R Rc} {ρB : ℝ} {M M' : ℕ → ℝ} {C C' l l' : ℝ} {e₀ e₁ : Link R}
    {F : lp (fun _ : Link Rc => Lie N) ∞ → ℝ} (hF : Ob L ρB M C l e₀ e₁ F) (hM : ∀ k, M k ≤ M' k) (hC : 0 ≤ C)
    (hCC : C ≤ C') (hl : l' ≤ l) : Ob L ρB M' C' l' e₀ e₁ F where
  bd := hF.bd.weaken hM
  dec B hB := (hF.dec B hB).trans (mul_le_mul hCC (Real.exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_right hl (L.pd.nonneg _ _)))) (Real.exp_pos _).le (hC.trans hCC))
  loc m hm B B' hB hB' hBB := (hF.loc m hm B B' hB hB' fun f => (hBB f).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl (L.pd.nonneg _ _))) hm)).trans (mul_le_mul_of_nonneg_right hCC hm)

/-- The constants of the observables. -/
structure CP where
  /-- The flat bound. -/
  G : ℝ
  /-- The lower bound of the flat form. -/
  cM : ℝ
  /-- The radius of the fine fields. -/
  r : ℝ
  /-- The radius of the coarse fields. -/
  ρB : ℝ
  /-- The sums of the exponentials. -/
  Sd : ℝ → ℝ
  /-- The flat rate. -/
  l₀ : ℝ

section Const

variable (K W D) (A : CP)

/-- The rate of the resolvents. -/
def rr : ℝ := Lib.Resolvent.rrate (SdF N A.Sd) (Lib.Critical.decM K W D.KJ D.CQ 2) (c / 4) (A.cM / 2)

/-- The common rate. -/
def lO : ℝ := min (min (c / 4) A.l₀) (rr K W D A / 2)

/-- The radius of the circle. -/
def rU : ℝ := cUp K W D A.Sd A.cM - A.cM / 2 / 2

open Classical in
/-- The bound of the logarithm on the circle. -/
def cLg : ℝ := if hrc : rU K W D A < cUp K W D A.Sd A.cM then (Lib.Resolvent.exists_log_bound hrc).choose else 0

/-- The locality constant of the second derivative. -/
def cLocH : ℝ := (1 + cSol K W D A.G) * cEq K c * Lib.Critical.decM K W D.KJ D.CQ 3

/-- The constant of the resolvents. -/
def cRz : ℝ := max (4 / (A.cM / 2)) (4 / (A.cM / 2) * (cLocH K W D A * SdF N A.Sd (lO K W D A) * (4 / (A.cM / 2))) *
  SdF N A.Sd (rr K W D A - lO K W D A))

/-- The bound of the norms of the resolvents. -/
def kRz : ℝ := 4 / (A.cM / 2) * SdF N A.Sd (rr K W D A)

/-- The bounds of the derivatives of the four functions. -/
def MO (k : ℕ) : ℝ := max (max (1 * cS K W D A.G A.r A.ρB k) (1 * cOp K W D A.G A.r A.ρB k))
  (max (1 * Lib.Resolvent.cI (kRz K W D A) A.ρB (fun k => ‖(0 : ℂ)‖ + 1 * cOp K W D A.G A.r A.ρB k) k)
    (1 * Lib.Resolvent.cLog (cUp K W D A.Sd A.cM) (rU K W D A) (cLg K W D A) (kRz K W D A) A.ρB (cOp K W D A.G A.r A.ρB) k))

/-- The constant of the decay and of the locality of the four functions. -/
def CO : ℝ := max (max (max (A.r / 2) (cSol K W D A.G)) (max (Lib.Critical.decM K W D.KJ D.CQ 2) (cLocH K W D A)))
  (max (cRz K W D A) (rU K W D A * (cLg K W D A * cRz K W D A)))

end Const

namespace Pack

variable [DecidableEq R] {L : Lib.Critical.Lat R Rc} {A : CP} {Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)}
  {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

theorem rr_pos (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) : 0 < rr K W D A :=
  (P.hdata (B := 0) (by rw [norm_zero]; exact P.hr.ρB_pos)).rrate_pos

theorem lO_pos (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) : 0 < lO K W D A :=
  lt_min (lt_min (by linarith [W.c_pos]) F.pos) (half_pos P.rr_pos)

theorem lO_le : lO K W D A ≤ c / 4 ∧ lO K W D A ≤ A.l₀ :=
  ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩

theorem lO_lt (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) : lO K W D A < rr K W D A :=
  (min_le_right _ _).trans_lt (half_lt_self P.rr_pos)

theorem cLocH_nonneg (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) : 0 ≤ cLocH K W D A := by
  have h2 : 0 ≤ cSol K W D A.G := cSol_nonneg P.F.G_nonneg
  have h3 := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 3
  have h4 : 0 ≤ cEq K c := (cEq_pos K c).le
  unfold cLocH; positivity

/-- The second derivatives along two critical fields, around the first index. -/
theorem H_loc (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) {m : ℝ} (hm : 0 ≤ m) {p₀ : L.FL N}
    {B B' : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < A.ρB) (hB' : ‖B'‖ < A.ρB)
    (hBB : ∀ f, ‖(B - B') f‖ ≤ m * Real.exp (lO K W D A * L.d p₀.1.1 (L.rdQ f lk1))) (p q : L.FL N) :
    |P.Hker (P.zs B) p q - P.Hker (P.zs B') p q| ≤ cLocH K W D A * m *
      Real.exp (lO K W D A * (YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N p₀ p) * Real.exp (-(lO K W D A * (YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N p q)) :=
  (P.Hker_local F hm (P.lO_pos F).le lO_le.1 lO_le.2 hB hB' hBB p q).trans (le_of_eq (by unfold cLocH Lat.dFL; ring))

/-- The coordinates of the critical field. -/
theorem ob_sol (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) (e : L.Fr) (X : Lie N) (hX : ‖X‖ ≤ 1) :
    Ob L A.ρB (fun k => 1 * cS K W D A.G A.r A.ρB k) (max (A.r / 2) (cSol K W D A.G)) (lO K W D A) e.1 e.1
      fun B => inner ℝ X (P.sol B e) where
  bd := P.bd_sol.clm_comp Metric.isOpen_ball ((innerSL ℝ X).comp (Lib.Resolvent.ev e)) (by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans ?_)
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero y e)
  dec B hB := by
    rw [L.pd.self, mul_zero, neg_zero, Real.exp_zero, mul_one]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans ?_)
    exact ((lp.norm_apply_le_norm ENNReal.top_ne_zero _ e).trans (P.sol_spec hB).1).trans (le_max_left _ _)
  loc m hm B B' hB hB' hBB := by
    have h1 := P.sol_local F hm (P.lO_pos F).le lO_le.1 lO_le.2 hB hB' hBB e
    rw [L.pd.self, mul_zero, Real.exp_zero, mul_one] at h1
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hX).trans ?_)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)

theorem norm_reEnt_le {ι : Type} (p q : ι) :
    ‖Complex.reCLM.comp ((Lib.Resolvent.entL p q : Lib.Resolvent.AK ι →L[ℂ] ℂ).restrictScalars ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
  rw [one_mul]
  exact (Complex.abs_re_le_norm _).trans (Lib.Resolvent.norm_entC_le T p q)

theorem norm_neg_reEnt_le {ι : Type} (p q : ι) :
    ‖-(Complex.reCLM.comp ((Lib.Resolvent.entL p q : Lib.Resolvent.AK ι →L[ℂ] ℂ).restrictScalars ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
  rw [one_mul, neg_apply, norm_neg]
  exact (Complex.abs_re_le_norm _).trans (Lib.Resolvent.norm_entC_le T p q)

/-- The entries of the second derivative. -/
theorem ob_H (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) (p q : L.FL N) :
    Ob L A.ρB (fun k => 1 * cOp K W D A.G A.r A.ρB k) (max (Lib.Critical.decM K W D.KJ D.CQ 2) (cLocH K W D A)) (lO K W D A) p.1.1 q.1.1
      fun B => P.Hker (P.zs B) p q where
  bd := by
    refine (P.bd_opR.clm_comp Metric.isOpen_ball (Complex.reCLM.comp ((Lib.Resolvent.entL p q).restrictScalars ℝ))
      (norm_reEnt_le p q)).congr Metric.isOpen_ball fun B hB => ?_
    change _ = (Lib.Resolvent.entC (Lib.Resolvent.opR (P.Hker (P.zs B))) p q).re
    unfold Lib.Resolvent.opR
    rw [Lib.Resolvent.entC_opK (P.hdata (mem_ball_zero_iff.1 hB)).rs, Complex.ofReal_re]
  dec B hB := by
    have h0 := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2
    refine (P.Hker_le (P.norm_zs hB) p q).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right ?_ (L.pd.nonneg _ _)))) (Real.exp_pos _).le (h0.trans (le_max_left _ _)))
    linarith [(lO_le (K := K) (W := W) (D := D) (A := A)).1, W.c_pos]
  loc m hm B B' hB hB' hBB := by
    have h1 := P.H_loc F hm hB hB' hBB p q
    have h2 : (YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N p p = 0 := L.pd.self _
    rw [h2, mul_zero, Real.exp_zero, mul_one] at h1
    refine h1.trans ((mul_le_of_le_one_right (mul_nonneg P.cLocH_nonneg hm) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg (P.lO_pos F).le (L.pd.nonneg _ _))))).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm

theorem zero_out (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) :
    cUp K W D A.Sd A.cM - A.cM / 2 / 2 ≤ ‖(0 : ℂ) - (cUp K W D A.Sd A.cM : ℝ)‖ := by
  have h1 := P.hcM
  have h2 : A.cM / 2 ≤ cUp K W D A.Sd A.cM := le_max_right _ _
  rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- The entries of the inverse. -/
def Cv (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (B : lp (fun _ : Link Rc => Lie N) ∞) (p q : L.FL N) : ℝ :=
  -(Lib.Resolvent.entC (resolvent (Lib.Resolvent.opR (P.Hker (P.zs B))) (0 : ℂ)) p q).re

/-- The entries of the logarithm of the inverse. -/
def Lv (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (B : lp (fun _ : Link Rc => Lie N) ∞) (p q : L.FL N) : ℝ :=
  -(Lib.Resolvent.logE (P.Hker (P.zs B)) (A.cM / 2) (cUp K W D A.Sd A.cM) p q).re

theorem ob_C (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) (p q : L.FL N) :
    Ob L A.ρB (fun k => 1 * Lib.Resolvent.cI (kRz K W D A) A.ρB (fun k => ‖(0 : ℂ)‖ + 1 * cOp K W D A.G A.r A.ρB k) k) (cRz K W D A)
      (lO K W D A) p.1.1 q.1.1 fun B => P.Cv B p q where
  bd := by
    haveI : Nonempty (L.FL N) := ⟨p⟩
    have h1 := Lib.Resolvent.bd_res (z := (0 : ℂ)) (κ := kRz K W D A) Metric.isOpen_ball
      (fun B hB => (mem_ball_zero_iff.1 hB).le) P.bd_opR fun B hB =>
        have h2 := (P.hdata (mem_ball_zero_iff.1 hB)).res P.zero_out
        ⟨h2.1, h2.2.2.1⟩
    exact h1.clm_comp Metric.isOpen_ball (-(Complex.reCLM.comp ((Lib.Resolvent.entL p q).restrictScalars ℝ)))
      (norm_neg_reEnt_le p q)
  dec B hB := by
    have h2 := ((P.hdata hB).res P.zero_out).2.1 p q
    have hc : 0 ≤ 4 / (A.cM / 2) := by have := P.hcM; positivity
    rw [Cv, abs_neg]
    refine (Complex.abs_re_le_norm _).trans (h2.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right P.lO_lt.le (L.pd.nonneg _ _)))) (Real.exp_pos _).le (hc.trans (le_max_left _ _))))
  loc m hm B B' hB hB' hBB := by
    have h1 := (P.hdata hB).res_sub_le (P.hdata hB') P.zero_out (mul_nonneg P.cLocH_nonneg hm) (P.lO_pos F) P.lO_lt
      (P.H_loc F hm hB hB' hBB) q
    rw [Cv, Cv, ← neg_sub', abs_neg, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (h1.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)))
    unfold rr; ring

theorem rU_lt (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) : rU K W D A < cUp K W D A.Sd A.cM := by
  have := P.hcM; unfold rU; linarith

theorem rU_pos (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) : 0 < rU K W D A :=
  (P.hdata (B := 0) (by rw [norm_zero]; exact P.hr.ρB_pos)).radius.1

theorem cLg_spec (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) : 0 ≤ cLg K W D A ∧
    ∀ z ∈ Metric.sphere ((cUp K W D A.Sd A.cM : ℝ) : ℂ) (rU K W D A), ‖Complex.log z‖ ≤ cLg K W D A := by
  unfold cLg
  rw [dif_pos P.rU_lt]
  exact (Lib.Resolvent.exists_log_bound P.rU_lt).choose_spec

theorem ob_L (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) (p q : L.FL N) :
    Ob L A.ρB (fun k => 1 * Lib.Resolvent.cLog (cUp K W D A.Sd A.cM) (rU K W D A) (cLg K W D A) (kRz K W D A) A.ρB (cOp K W D A.G A.r A.ρB) k)
      (rU K W D A * (cLg K W D A * cRz K W D A)) (lO K W D A) p.1.1 q.1.1 fun B => P.Lv B p q where
  bd := by
    haveI : Nonempty (L.FL N) := ⟨p⟩
    have hk : 0 ≤ kRz K W D A := (norm_nonneg _).trans ((P.hdata (B := 0) (by rw [norm_zero]; exact P.hr.ρB_pos)).res
      P.zero_out).2.2.1
    have h1 := Lib.Resolvent.bd_logI (Lib.Resolvent.entL p q) (Lib.Resolvent.norm_entL_le p q) P.rU_pos.le P.rU_lt P.cLg_spec.1 P.cLg_spec.2 Metric.isOpen_ball
      (fun B hB => (mem_ball_zero_iff.1 hB).le) P.bd_opR hk fun B hB z hz =>
        have h2 := (P.hdata (mem_ball_zero_iff.1 hB)).res (z := z) (by rw [mem_sphere_iff_norm.1 hz]; rfl)
        ⟨h2.1, h2.2.2.1⟩
    exact h1.clm_comp Metric.isOpen_ball (-Complex.reCLM) (by rw [norm_neg]; exact norm_re_le)
  dec B hB := by
    have h2 := (P.hdata hB).logE_le P.cLg_spec.2 p q
    have hc : 0 ≤ 4 / (A.cM / 2) := by have := P.hcM; positivity
    have h3 := P.rU_pos
    have h4 := P.cLg_spec.1
    rw [Lv, abs_neg]
    refine (Complex.abs_re_le_norm _).trans (h2.trans ?_)
    have h5 : 4 / (A.cM / 2) * Real.exp (-(rr K W D A * (YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N p q)) ≤ cRz K W D A * Real.exp (-(lO K W D A * L.d p.1.1 q.1.1)) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right P.lO_lt.le (L.pd.nonneg _ _)))) (Real.exp_pos _).le (hc.trans (le_max_left _ _))
    calc _ ≤ rU K W D A * (cLg K W D A * (cRz K W D A * Real.exp (-(lO K W D A * L.d p.1.1 q.1.1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 h4) h3.le
      _ = _ := by ring
  loc m hm B B' hB hB' hBB := by
    have h1 := (P.hdata hB).logE_sub_le (P.hdata hB') P.cLg_spec.2 (mul_nonneg P.cLocH_nonneg hm) (P.lO_pos F) P.lO_lt
      (P.H_loc F hm hB hB' hBB) q
    have h3 := P.rU_pos
    have h4 := P.cLg_spec.1
    rw [Lv, Lv, ← neg_sub', abs_neg, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (h1.trans ?_)
    have h5 := mul_le_mul_of_nonneg_right (le_max_right (4 / (A.cM / 2)) (4 / (A.cM / 2) * (cLocH K W D A *
      SdF N A.Sd (lO K W D A) * (4 / (A.cM / 2))) * SdF N A.Sd (rr K W D A - lO K W D A))) hm
    calc _ = rU K W D A * (cLg K W D A * (4 / (A.cM / 2) * (cLocH K W D A *
          SdF N A.Sd (lO K W D A) * (4 / (A.cM / 2))) * SdF N A.Sd (rr K W D A - lO K W D A) * m)) := by
          unfold rU rr; ring
      _ ≤ rU K W D A * (cLg K W D A * (cRz K W D A * m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 h4) h3.le
      _ = _ := by ring

/-- **The four functions with common constants.** -/
theorem ob_all (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) (F : FlatW L A.G A.l₀ Γ) :
    (∀ (e : L.Fr) (X : Lie N), ‖X‖ ≤ 1 →
      Ob L A.ρB (MO K W D A) (CO K W D A) (lO K W D A) e.1 e.1 fun B => inner ℝ X (P.sol B e)) ∧
    ∀ p q : L.FL N,
      Ob L A.ρB (MO K W D A) (CO K W D A) (lO K W D A) p.1.1 q.1.1 (fun B => P.Hker (P.zs B) p q) ∧
      Ob L A.ρB (MO K W D A) (CO K W D A) (lO K W D A) p.1.1 q.1.1 (fun B => P.Cv B p q) ∧
      Ob L A.ρB (MO K W D A) (CO K W D A) (lO K W D A) p.1.1 q.1.1 fun B => P.Lv B p q := by
  have hcR : 0 ≤ cRz K W D A := by
    have : 0 ≤ 4 / (A.cM / 2) := by have := P.hcM; positivity
    exact this.trans (le_max_left _ _)
  refine ⟨fun e X hX => (P.ob_sol F e X hX).weaken ?_ ?_ ?_ le_rfl, fun p q =>
    ⟨(P.ob_H F p q).weaken ?_ ?_ ?_ le_rfl, (P.ob_C F p q).weaken ?_ hcR ?_ le_rfl,
      (P.ob_L F p q).weaken ?_ ?_ ?_ le_rfl⟩⟩
  · exact fun k => (le_max_left _ _).trans (le_max_left _ _)
  · exact (half_pos P.hr.r_pos).le.trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact fun k => (le_max_right _ _).trans (le_max_left _ _)
  · exact (Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact fun k => (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact fun k => (le_max_right _ _).trans (le_max_right _ _)
  · exact mul_nonneg P.rU_pos.le (mul_nonneg P.cLg_spec.1 hcR)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem CO_nonneg (P : Pack K W D L A.Sd A.G A.cM A.r A.ρB Γ Ψ) : 0 ≤ CO K W D A :=
  (half_pos P.hr.r_pos).le.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

end Pack

end YMFlow.M2.Proofs.CritCoeff
