module

public import SigmaModel.Statements.Gap.SplitGrad
public import SigmaModel.Statements.Grad.Chain
public import SigmaModel.Proofs.Pred.Incoming.ScalarHessian

/-!
# `GapChainScale.Stmt` from `GradChainWeights.Stmt` and `GradChainProduct.Stmt`
P2:L2959–2970, L3216–3224, L3467–3492. The width of the reference symbol is lowered below the
rate of the free forms, which weakens the level bounds.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist SigmaModel.Pred

theorem Gap.stepRegular_mono {R n : ℕ} [NeZero R] {τ r r' b : ℝ} {M : ℕ → ℝ} {M' p : ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ} (hr : r' ≤ r)
    (hM : ∀ m, 0 ≤ M m) (hM' : 0 ≤ M') (hb : 0 ≤ b) (h : StepRegular τ r b M M' p U K) :
    StepRegular τ r' b M M' p U K := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun m h1 h8 I v hv q hq => ?_⟩
  obtain ⟨a,c⟩ := h.2.2.2 m h1 h8 I v hv q hq
  refine ⟨a.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hM _)),
    fun q' hq' j l hl => (c q' hq' j l hl).trans ?_⟩
  · have := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (diameter I))
    linarith
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_
    · have := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) l)
      linarith
    · split_ifs
      exacts [hM',Real.rpow_nonneg hb _]

theorem Gap.referenceBound_mono {F : FormClass} {h h' C b : ℝ} {κ κ₀ : Lattice → ℝ} (hh : h' ≤ h)
    (H : ReferenceBound F h C b κ κ₀) : ReferenceBound F h' C b κ κ₀ := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H
  have hs : ∀ f : Lattice → ℝ, Summable (fun x => |f x| * Real.exp (h * stepNorm x)) →
      Summable (fun x => |f x| * Real.exp (h' * stepNorm x)) := fun f hf =>
    Summable.of_nonneg_of_le (fun x => by positivity) (fun x => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))) (abs_nonneg _)) hf
  refine ⟨h1,hs _ h2,hs _ h3,h4,h5,le_trans ?_ h6⟩
  exact iSup_mono fun p => iSup_mono' fun hp => ⟨fun a => (hp a).trans_le hh,le_rfl⟩

theorem Gap.levelBounds_mono {s : Schedule} {hs : s.Valid} {D : Chain s hs} {t : Tests}
    {F : FormClass} {κ₀ : ℕ → Lattice → ℝ} {h CL csp η α A E cK h' csp' α' cK' : ℝ} {M : ℕ → ℝ}
    {M' p : ℝ} {s₀ : ℕ} (hh : h' ≤ h) (hc : csp' ≤ csp) (hα : α' ≤ α) (hK : cK' ≤ cK)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hM : ∀ m, 0 ≤ M m) (hM' : 0 ≤ M') (hb : ∀ i ≤ s.J, 0 ≤ D.b (i:ℕ))
    (H : D.LevelBounds t F κ₀ h CL csp η α A E cK M M' p s₀) :
    D.LevelBounds t F κ₀ h' CL csp' η α' A E cK' M M' p s₀ := by
  intro i
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H i
  refine ⟨fun ref => ⟨?_,(h1 ref).2⟩,h2,Gap.referenceBound_mono hh h3,h4,?_,h6⟩
  · have := s.levelNeZero hs ref i
    exact Gap.stepRegular_mono hc hM hM' (hb _ (by omega)) (h1 ref).1
  · have := s.levelNeZero hs false i
    intro x y
    refine (h5 x y).trans ?_
    unfold stripWeight
    have e1 : ∀ d : ℝ, 0 ≤ d → Real.exp (-α*d) ≤ Real.exp (-α'*d) := fun d hd =>
      Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right hα hd; linarith)
    have e2 : Real.exp (-α * cutDistance x / s.L) ≤ Real.exp (-α' * cutDistance x / s.L) := by
      have := e1 (cutDistance x / s.L) (by positivity)
      simpa only [mul_div_assoc] using this
    have e3 := e1 (cutDistance x) (by positivity)
    have e4 : Real.exp (-cK * siteDist x y) ≤ Real.exp (-cK' * siteDist x y) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) (siteDist x y)); linarith)
    gcongr

/-- `GradChainWeights.Stmt` for every width of the strip and all rates of the level bounds, and
with the symmetries of the kernels taken from their scalar Hessians. P2:L3216–3224. -/
theorem Gap.weights_of (w : GradChainWeights.Stmt) (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ)
    (hφ : IsBump φ) (F : FormClass) (h cK csp α A E : ℝ) (hh : 0 < h) (hcK : 0 < cK)
    (hcsp : 0 < csp) (hα : 0 < α) (hA : 0 < A) (hE : 0 < E) :
    ∃ aW BW : ℝ, 0 < aW ∧ 0 < BW ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ CL C₁ cρ ρ : ℝ, 0 < CL →
    ∃ Ctrace H₀ : ℝ, 0 < Ctrace ∧ 1 ≤ H₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.n = n → s.L = L → H₀ ≤ s.H →
    ∀ (κ₀ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ),
      κ₀ 0 = laplaceForm → (∀ i, IsForm F (κ₀ i)) →
      IsFreeTower (fun _ => ordinaryGrid φ L) κ₀ C₀ →
    ∀ (t : Tests) (η : ℝ) (M : ℕ → ℝ) (M' p : ℝ) (s₀ : ℕ), 0 < t.τ → (∀ m, 0 < M m) → 0 < M' →
      D.LevelBounds t F κ₀ h CL csp η α A E cK M M' p s₀ → D.ClockBounds CL C₁ cρ ρ →
      (∀ ref i, (s.grid hs ref i).Legal) →
      (∀ ref (i : Fin (s.J+1)), letI := s.levelNeZero hs ref i
        (∀ x, ∑ y, Real.exp (aW*siteDist x y)*|chainWeights D φ ref i x y| ≤ BW) ∧
        ∀ x, 3/4 ≤ rowMass (chainWeights D φ ref i) x ∧
          rowMass (chainWeights D φ ref i) x ≤ 5/4) ∧
      (∀ i : Fin s.J,
        letI : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
        let c₀ := (∑ x : Site (s.sideAt true 0) (s.sideAt true 0),
          torusPredVar (fun _ => ordinaryGrid φ L) C₀ 0 i.val
            (Periods.square (s.sideAt true 0) (s.sideAt true 0)) x) / (s.sideAt true 0 : ℝ)^2
        0 ≤ chainTrace D φ i ∧ chainTrace D φ i ≤ Ctrace ∧
          |chainTrace D φ i-c₀| ≤ Ctrace/D.b i.val ∧
          1/2 ≤ lambda s.n (D.b i.val) (chainTrace D φ i)) ∧
      ∀ ref (i : Fin s.J), let g := s.grid hs ref i
        GradWeightTransport g s.n (D.b i.val) (chainTrace D φ i)
          (g.P φ (D.incoming ref i).K) (g.C φ (D.incoming ref i).K)
          (chainWeights D φ ref i.castSucc) (chainWeights D φ ref i.succ) := by
  let h' := min h (F.rate/5)
  let cK' := min cK (h'/5)
  let csp' := min csp (cK'/9)
  let α' := min α (cK'/9)
  have hF := F.rate_pos
  have hh' : 0 < h' := lt_min hh (by positivity)
  have hcK' : 0 < cK' := lt_min hcK (by positivity)
  have hcsp' : 0 < csp' := lt_min hcsp (by positivity)
  have hα' : 0 < α' := lt_min hα (by positivity)
  have e1 : h' < F.rate/4 := (min_le_right _ _).trans_lt (by linarith)
  have e2 : 8*csp' < cK' := by have : csp' ≤ cK'/9 := min_le_right _ _; linarith
  have e3 : cK' < h'/4 := (min_le_right _ _).trans_lt (by linarith)
  have e4 : α' < cK'/8 := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨aW,BW,haW,hBW,L₀,hL₀,w⟩ := w n hn φ hφ F h' cK' csp' α' A E hh' e1 hcsp' e2 e3 hα' e4
    hA hE
  refine ⟨aW,BW,haW,hBW,L₀,hL₀,fun L hL CL C₁ cρ ρ hCL => ?_⟩
  obtain ⟨Ct,H₀,hCt,hH₀,w⟩ := w L hL CL C₁ cρ ρ hCL
  refine ⟨Ct,H₀,hCt,hH₀,?_⟩
  intro s hs D hsn hsL hH κ₀ C₀ hκ hf ht t η M M' p s₀ hτ hM hM' hlev hclk hleg
  have hb : ∀ i ≤ s.J, 0 ≤ D.b (i:ℕ) := fun i hi => by
    have := hclk.2.2.1 i hi
    linarith
  refine w s hs D hsn hsL hH κ₀ C₀ hκ hf ht t η M M' p s₀
    (Gap.levelBounds_mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
      hA.le hE.le (fun m => (hM m).le) hM'.le hb hlev) hclk ?_ hleg
  intro ref i
  have := s.levelNeZero hs ref i
  have h1 := (hlev i).1 ref
  exact CutScalarHessian.proof s.n (s.sideAt ref i) (hsn ▸ hn)
    (hs.2.2.2.2.2.2.2.2.1 ref i (by omega)) t.τ hτ _ _ h1.1.1 h1.1.2.1 h1.1.2.2.1

/-- (S5) The gradient products of the chain readout. P2:L2959–2970, L3467–3492. -/
theorem GapChainScale.proof_of (w : GradChainWeights.Stmt) (prod : GradChainProduct.Stmt) :
    GapChainScale.Stmt := by
  rintro ⟨n,_,φ,F,_,h,_,csp,η,α,A,E,cK,_,_,_,c,B,aPred,_,_,_,_,_⟩ hn hφ hh hcsp _ hα hA hE hcK _ _
    _ _ _ _ _
  obtain ⟨aW,BW,haW,hBW,L₁,hL₁,w⟩ :=
    Gap.weights_of w n hn φ hφ F h cK csp α A E hh hcK hcsp hα hA hE
  obtain ⟨L₂,hL₂,prod⟩ := prod n hn φ hφ F
  refine ⟨max L₁ L₂,by omega,fun L hL _ core hcore hcL _ _ _ _ _ _ _ => ⟨1,one_pos,fun τ _ _ =>
    ⟨1,one_pos,fun rc hrc hv _ _ _ _ _ _ _ => ?_⟩⟩⟩
  intro n' L' r a hcal hr E' hE'
  subst hcal hrc
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :
    n' = n ∧ r.φ = φ ∧ r.F = F ∧ r.h = h ∧ r.csp = csp ∧ r.η = η ∧ r.α = α ∧ r.A = A ∧ r.E = E ∧
      r.cK = cK ∧ r.c = c ∧ r.B = B ∧ r.aPred = aPred := by
    simpa only [Cal.RuleCore.starred, calRules, Prod.mk.injEq] using hcore
  obtain rfl : L' = L := hcL
  have hr' := hr
  obtain ⟨-,-,-,-,ht,-,hCL,-,-,-,-,-,-,hM,hM',-,hC₁,hcρ,hρ,hρ1,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,
    -,-,-,-,-,-,-,-,-,-,-,hκ,hf,⟨C₀,htow⟩,-⟩ := hr'
  obtain ⟨Ct,H₁,hCt,hH₁,w⟩ := w L' ((le_max_left _ _).trans hL) r.CL r.C₁ r.cρ r.ρ hCL
  obtain ⟨Bp,H₂,hBp,hH₂,prod⟩ := prod L' ((le_max_right _ _).trans hL) r.CL r.C₁ r.cρ r.ρ Ct E'
    hCL hC₁ hcρ hρ hρ1 hCt hE'
  let Bt := max (Real.exp Bp) (max (r.C₁+2) r.CL)
  have t1 : Real.exp Bp ≤ Bt := le_max_left _ _
  have t2 : r.C₁+2 ≤ Bt := (le_max_left _ _).trans (le_max_right _ _)
  have t3 : r.CL ≤ Bt := (le_max_right _ _).trans (le_max_right _ _)
  have t0 : 1 ≤ Real.exp Bp := Real.one_le_exp hBp.le
  refine ⟨Bt,max H₁ H₂,t0.trans t1,hH₁.trans (le_max_left _ _),?_⟩
  intro H hH β R hs D hD
  have hw := w _ hs D rfl rfl ((le_max_left _ _).trans hH) r.κ₀ C₀ hκ hf htow r.t r.η r.M r.M'
    r.power r.s₀ ht.2.2.2.2.1 hM hM' hD.2.1 hD.2.2.2.1 fun ref i => (hD.2.2.1 ref i).1
  have hp := prod _ hs D rfl rfl ((le_max_right _ _).trans hH) hD.2.2.2.1 r.κ₀ C₀ hκ hf htow
    fun i => ⟨(hw.2.1 i).1,(hw.2.1 i).2.1,(hw.2.1 i).2.2.1⟩
  have hck := hD.2.2.2.1
  have hH1 : (1:ℝ) ≤ H := hs.2.2.2.2.1
  refine ⟨⟨r.C₁+2,by linarith,t2,rfl⟩,hck.1.2.1,rfl,hck.2.2.2.2.2.trans (add_le_add le_rfl t3),
    fun i hi => ⟨hck.2.2.1 i hi,(hp.2 i i le_rfl hi).1,
      (hck.2.2.2.2.1 i hi).1.trans (by linarith)⟩,fun l i hli hi => ?_⟩
  obtain ⟨p1,p2,p3⟩ := hp.2 l i hli hi
  have hbi : 0 < D.b (i:ℕ) := hck.1.2.2.1 i hi
  have hbl : 0 < D.b (l:ℕ) := hck.1.2.2.1 l (hli.trans hi)
  have hb1 : 1 ≤ D.b (i:ℕ) := hH1.trans (hck.2.2.1 i hi)
  have hL0 : (0:ℝ) < L' := by have := hr.2.1; exact_mod_cast (by omega : 0 < L')
  let q := chainProduct D r.φ E' i / chainProduct D r.φ E' l
  let m := (L':ℝ)^(2*(i-l))*(D.b i/D.b l)
  have hq : 0 < q := div_pos p2 p1
  have hm : 0 < m := by positivity
  have hbd : |Real.log (q/m)| ≤ Bp := p3.trans (by
    have := Real.rpow_le_one_of_one_le_of_nonpos hb1 (show (-(1/4:ℝ)) ≤ 0 by norm_num)
    nlinarith)
  obtain ⟨b1,b2⟩ := abs_le.mp hbd
  have hqm : 0 < q/m := div_pos hq hm
  constructor
  · have h1 : Real.exp (-Bp) ≤ q/m := (Real.le_log_iff_exp_le hqm).mp b1
    rw [Real.exp_neg,le_div_iff₀ hm] at h1
    refine le_trans ?_ h1
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _) t1) hm.le
  · have h1 : q/m ≤ Real.exp Bp := (Real.log_le_iff_le_exp hqm).mp b2
    rw [div_le_iff₀ hm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right t1 hm.le)

end SigmaModel
