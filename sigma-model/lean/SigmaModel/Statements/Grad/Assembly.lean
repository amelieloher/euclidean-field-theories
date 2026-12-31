module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Statements.Grad.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Assembly for t.grad.project/gradient (P2:L3575–3590)
The dual and omission estimates are named hypotheses.
The scalar exponential error is absorbed into one uniform multiplier.
-/

@[expose] public section

open MeasureTheory Filter
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff SigmaModel.Hist
open scoped Topology

namespace SigmaModel

noncomputable section

theorem gradDual_nonneg {X : Type*} {n : ℕ} (q : Config X n)
    (M : (X → Amb n) → ℝ) (ξ : (X → Amb n) →ₗ[ℝ] ℝ) : 0 ≤ dualSq q M ξ := by
  apply Real.sSup_nonneg
  rintro a ⟨v, _, _, rfl⟩
  positivity

theorem gradSiteSq_nonneg {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (f : Config X n → ℂ) (q : Config X n) (x : X) : 0 ≤ complexSiteSq f q x := by
  unfold complexSiteSq siteDerivativeSq
  positivity

theorem gradCost_nonneg {R n : ℕ} [NeZero R] (t : Tests) (b K : ℝ)
    (U : Config (Site R R) n → ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (f : Config (Site R R) n → ℂ) : 0 ≤ gradientCost t b K U W f := by
  unfold gradientCost omittedGradient
  apply add_nonneg
  · apply integral_nonneg
    intro q
    unfold complexDualSq
    exact add_nonneg (gradDual_nonneg ..) (gradDual_nonneg ..)
  · apply Finset.sum_nonneg
    intro x _
    apply Real.sSup_nonneg
    rintro z ⟨D, _, rfl⟩
    exact integral_nonneg fun q => gradSiteSq_nonneg f q x

theorem gradHistoryRemoval_nonneg
    {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (h : StepData X Y (Site R R) J n) (u₀ : ℝ) (o : Option (Site R R))
    (f : Config X n → ℂ) (r : State X Y n) : 0 ≤ historyRemoval h u₀ o f r := by
  unfold historyRemoval StepData.form
  apply integral_nonneg
  intro Γ
  apply Finset.sum_nonneg
  intro j _
  split
  · exact le_rfl
  · cases o <;> simp only [spatialWeight] <;> positivity

theorem gradRemovalCost_nonneg {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ)
    (Rcost : Option (Site R R) → Config (Site R R) n → ℝ)
    (hR : ∀ o q, 0 ≤ Rcost o q) : 0 ≤ removalCost t b U Rcost := by
  unfold removalCost
  apply add_nonneg (integral_nonneg (hR none))
  apply Finset.sum_nonneg
  intro o _
  apply Real.sSup_nonneg
  rintro z ⟨D, rfl⟩
  exact integral_nonneg (hR (some o))

theorem grad_exp_absorption (c : ℝ) (hc : 0 < c) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ b ≥ H, Real.exp (-c*b) ≤ b^(-(5/4 : ℝ)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5/4) c hc).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨H, hH⟩ := eventually_atTop.1 h
  refine ⟨max 1 H, le_max_left .., ?_⟩
  intro b hb
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) ((le_max_left 1 H).trans hb)
  have hh := (hH b ((le_max_right 1 H).trans hb)).le
  rw [Real.rpow_neg hbpos.le]
  rw [← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hbpos _)).2 (by simpa [mul_comm] using hh)

/-- Arithmetic part of P2:L3590, with no assumption of stiffness monotonicity. -/
theorem grad_projection_finish (n L : ℕ) (hL : 2 ≤ L)
    (b ctrace Ecost C₁ C₂ c₁ c₂ P R x y : ℝ) (hb : 1 ≤ b)
    (_hE : 0 ≤ Ecost) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hexp : Real.exp (-(min c₁ c₂)*b) ≤ b^(-(5/4 : ℝ)))
    (hx : x ≤ (multiplier n L b ctrace Ecost + C₁ * Real.exp (-c₁*b))*P +
      C₁*Real.exp (-c₁*b)*R)
    (hy : y ≤ C₂*Real.exp (-c₂*b)*(P+R)) :
    x+y ≤ multiplier n L b ctrace (Ecost+C₁+C₂)*P +
      (C₁+C₂)*Real.exp (-(min c₁ c₂)*b)*R := by
  let e := Real.exp (-(min c₁ c₂)*b)
  have hb0 : 0 ≤ b := by linarith
  have he₁ : Real.exp (-c₁*b) ≤ e := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₁ c₂)) hb0)
  have he₂ : Real.exp (-c₂*b) ≤ e := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c₁ c₂)) hb0)
  have hsum : C₁*Real.exp (-c₁*b)+C₂*Real.exp (-c₂*b) ≤ (C₁+C₂)*e := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left he₁ hC₁) (mul_le_mul_of_nonneg_left he₂ hC₂)
  have he : (C₁+C₂)*e ≤ (C₁+C₂)*b^(-(5/4 : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp (add_nonneg hC₁ hC₂)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLsq : (1 : ℝ) ≤ (L : ℝ)^2 := by nlinarith
  have hpos : 0 ≤ (C₁+C₂)*b^(-(5/4 : ℝ)) := by positivity
  have hlarge := mul_le_mul_of_nonneg_right hLsq hpos
  have hc : multiplier n L b ctrace Ecost + (C₁+C₂)*e ≤
      multiplier n L b ctrace (Ecost+C₁+C₂) := by
    unfold multiplier
    calc
      (L : ℝ)^2 * (lambda n b ctrace + Ecost*b^(-(5/4 : ℝ))) + (C₁+C₂)*e
        ≤ (L : ℝ)^2 * (lambda n b ctrace + Ecost*b^(-(5/4 : ℝ))) +
            (L : ℝ)^2*((C₁+C₂)*b^(-(5/4 : ℝ))) :=
          add_le_add le_rfl (he.trans (by simpa using hlarge))
      _ = _ := by ring
  calc
    x+y ≤ (multiplier n L b ctrace Ecost +
          (C₁*Real.exp (-c₁*b)+C₂*Real.exp (-c₂*b)))*P +
          (C₁*Real.exp (-c₁*b)+C₂*Real.exp (-c₂*b))*R := by linarith only [hx,hy]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right ((add_le_add le_rfl hsum).trans hc) hP)
      (mul_le_mul_of_nonneg_right hsum hR)

theorem gradProjectionGradient_of
    (direct : GradProjectionDirect.Stmt) (omits : GradProjectionOmissions.Stmt) :
    GradProjectionGradient.Stmt := by
  intro d L hd hL C α c₀ cPath u₀ a B c K aW BW Ec
    hC hα hc₀ hcPath hu huα ha hB hc hK haW hBW hEc t hres P sStar
  obtain ⟨C₁,c₁,T₁,hC₁,hc₁,hT₁,hdir⟩ :=
    direct d L hd hL C α c₀ cPath u₀ a B c K aW BW
      hC hα hc₀ hcPath hu huα ha hB hc hK haW hBW P sStar
  obtain ⟨C₂,c₂,T₂,hC₂,hc₂,hT₂,hom⟩ :=
    omits d L hd hL C α c₀ cPath u₀ a B c K
      hC hα hc₀ hcPath hu huα ha hB hc hK t hres P sStar
  obtain ⟨H,hH,habsorb⟩ := grad_exp_absorption (min c₁ c₂) (lt_min hc₁ hc₂)
  refine ⟨C₁+C₂, min c₁ c₂, Ec+C₁+C₂, max H (max T₁ T₂),
    add_pos hC₁ hC₂, lt_min hc₁ hc₂, by linarith, hH.trans (le_max_left ..), ?_⟩
  intro g inst D h θ alloc hg hb ht hin W W' ct hct hlambda hW hmet hmet' hlift f hf hs hi
  have hbH := (le_max_left H (max T₁ T₂)).trans hb
  have hb₁ := (le_max_left T₁ T₂).trans ((le_max_right H (max T₁ T₂)).trans hb)
  have hb₂ := (le_max_right T₁ T₂).trans ((le_max_right H (max T₁ T₂)).trans hb)
  have hbpos : 0 < D.b := lt_of_lt_of_le (by norm_num) (hH.trans hbH)
  have hA : 0 ≤ multiplier (d+1) L D.b ct Ec := by
    unfold multiplier
    exact mul_nonneg (sq_nonneg _) (add_nonneg (by linarith) (by positivity))
  have hx := hdir g D h θ alloc hg hb₁ hin W W' _ hA hW
    hmet' (fun q hq v hv => (hmet q hq v hv).1) hlift f hf hs hi
  have hy := hom g D h θ alloc hg hb₂ ht hin W W' _ hmet hlift f hf hs hi
  have hP := gradCost_nonneg D.tests D.b K D.incoming.U W f
  have hR := gradRemovalCost_nonneg D.tests (D.b*θ) (D.output θ)
    (fun o => residualRemoval D h u₀ o f) (fun o V =>
      integral_nonneg fun q => gradHistoryRemoval_nonneg h u₀ o f (q,V))
  unfold gradientCost
  exact grad_projection_finish (d+1) L hL D.b ct Ec C₁ C₂ c₁ c₂ _ _ _ _
    (hH.trans hbH) hEc hC₁.le hC₂.le hP hR (habsorb D.b hbH) hx hy

/-- Assembly of both product conclusions from the named summation and
log-product estimates. P2:L3469–3474. -/
theorem gradProductResult_of (trace : GradTraceSum.Stmt) (prod : GradMultiplierProduct.Stmt) :
    GradProductResult.Stmt := by
  intro n L hn hL B ρ a E hB hρ hρ1 ha hE
  obtain ⟨C₁,H₁,hC₁,hH₁,ht⟩ := trace n L hn hL B ρ a hB hρ hρ1 ha
  let B' := max B C₁
  have hBB' : B ≤ B' := le_max_left ..
  have hCB' : C₁ ≤ B' := le_max_right ..
  have hB' := hB.trans hBB'
  obtain ⟨C₂,H₂,hC₂,hH₂,hp⟩ := prod n L hn hL B' E hB' hE
  refine ⟨max C₁ C₂,max H₁ H₂,hC₁.trans_le (le_max_left ..),
    hH₁.trans (le_max_left ..),?_⟩
  intro J H b c c₀ Rbar hH hclock hc hpref
  have hH' : 1 ≤ H := hH₁.trans ((le_max_left H₁ H₂).trans hH)
  have hpos : ∀ j ≤ J, 0 < b j := fun j hj =>
    lt_of_lt_of_le (by norm_num) (hH'.trans (hclock.1 j hj).1)
  have ht' := ht J H b c c₀ Rbar ((le_max_left H₁ H₂).trans hH) hclock hc hpref
  have hcomp : ∀ j ≤ J, H ≤ b j ∧ (H+(J-j : ℕ))/B' ≤ b j ∧
      b j ≤ B'*(H+(J-j : ℕ)) := by
    intro j hj
    obtain ⟨h₁,h₂,h₃⟩ := hclock.1 j hj
    have hnonneg : 0 ≤ H+(J-j : ℕ) := add_nonneg (by linarith) (Nat.cast_nonneg _)
    refine ⟨h₁,?_,?_⟩
    · exact (div_le_div_of_nonneg_left hnonneg (by linarith) hBB').trans h₂
    · exact h₃.trans (mul_le_mul_of_nonneg_right hBB' hnonneg)
  have hc' : ∀ j < J, 0 ≤ c j ∧ c j ≤ B' := fun j hj =>
    ⟨(hc j hj).1,(hc j hj).2.1.trans hBB'⟩
  have ht'' : ∀ l i : ℕ, l ≤ i → i ≤ J →
      |((n : ℝ)-2)*(∑ j ∈ Finset.Ico l i,c j/b j)-Real.log (b l/b i)| ≤ B'/b i :=
    fun l i hli hi => (ht' l i hli hi).trans
      (div_le_div_of_nonneg_right hCB' (hpos i hi).le)
  obtain ⟨hA,hG⟩ := hp J H b c ((le_max_right H₁ H₂).trans hH) hcomp hc' ht''
  refine ⟨hA,?_⟩
  intro l i hli hi
  obtain ⟨hl,hi',herr⟩ := hG l i hli hi
  exact ⟨(ht' l i hli hi).trans (div_le_div_of_nonneg_right (le_max_left ..) (hpos i hi).le),
    hl,hi',herr.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (hpos i hi).le _))⟩

/-- Last absorption in the velocity estimate, P2:L3457–3464.
Here gpow = b^(-5/4), and normSq is the coarse squared counting norm. -/
theorem grad_velocity_finish (L K Cstar CL τ lam G S gpow normSq M fine : ℝ)
    (hK : 1 ≤ K) (_hCstar : 0 ≤ Cstar) (hCL : 0 ≤ CL)
    (hG : 0 ≤ G) (hS : 0 ≤ S) (hgpow : 0 ≤ gpow)
    (hlambda : 1/2 ≤ lam) (hM : normSq/2 ≤ M)
    (h₁ : Cstar ≤ L^2/8) (h₂ : CL ≤ K*L^2/8)
    (h₃ : Cstar*(L^(-(1/2 : ℝ))) ≤ L^2/8)
    (h₄ : CL*K*Real.sqrt τ ≤ L^2/8)
    (hbound : fine-L^2*lam*M ≤ (Cstar*K+CL)*G+
      Cstar*L^(-(1/2 : ℝ))*S-L^2*lam*(K*G+S)+
      CL*K*(Real.sqrt τ*(G+S)+gpow*normSq)) :
    fine ≤ L^2*lam*M+2*CL*K*gpow*M := by
  have hK0 : 0 ≤ K := by linarith
  have h₁' := mul_le_mul_of_nonneg_right h₁ hK0
  have h₄' : CL*K*Real.sqrt τ ≤ K*L^2/8 :=
    h₄.trans (by nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hK)])
  have hlam' := mul_le_mul_of_nonneg_left hlambda (sq_nonneg L)
  have hG' : Cstar*K+CL+CL*K*Real.sqrt τ ≤ L^2*lam*K := by
    have h := mul_le_mul_of_nonneg_right hlam' hK0
    linarith
  have hS' : Cstar*L^(-(1/2 : ℝ))+CL*K*Real.sqrt τ ≤ L^2*lam := by linarith
  have hhG := mul_le_mul_of_nonneg_right hG' hG
  have hhS := mul_le_mul_of_nonneg_right hS' hS
  have hhM := mul_le_mul_of_nonneg_left (by linarith : normSq ≤ 2*M)
    (mul_nonneg (mul_nonneg hCL hK0) hgpow)
  linarith only [hbound,hhG,hhS,hhM]

end
end SigmaModel


