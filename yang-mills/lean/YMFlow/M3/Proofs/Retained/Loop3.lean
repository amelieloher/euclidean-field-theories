module

public import YMFlow.M3.Proofs.Retained.Loop2

/-!
# x.retained, stage C7: the second derivative of the one-loop energy, gauge directions

`E1` vanishes in a gauge direction; `E2` does not depend on the pair on shell, and in a gauge direction of the first slot it is the term which
compensates `∂²𝒲`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {F Gp Ff : Type} {v : VD F Gp} {f : Ff → F} {int : Gp → Prop} {G G' : Ff → Ff → T3} {M M' : {ψ // int ψ} → Ff → T3}

namespace Loc

variable (h : Loc v f int)

include h

theorem Vx_swap (x y : F → T3) : Vx v x y = Vx v y x := by
  funext a b
  refine ((Equiv.prodComm F F).tsum_eq (fun p : F × F => ox x y p * v.V4 p.1 p.2 a b)).symm.trans (tsum_congr fun p => ?_)
  show x p.2 * y p.1 * v.V4 p.2 p.1 a b = y p.1 * x p.2 * v.V4 p.1 p.2 a b
  rw [h.ok.V_symm' p.2 p.1 a b, mul_comm (x p.2)]

theorem E2x_swap (x y : F → T3) : E2x v x y = E2x v y x := by
  funext a b
  refine ((Equiv.prodComm F F).tsum_eq (fun p : F × F => ox x y p * v.D2 p.1 p.2 a b)).symm.trans (tsum_congr fun p => ?_)
  show x p.2 * y p.1 * v.D2 p.2 p.1 a b = y p.1 * x p.2 * v.D2 p.1 p.2 a b
  rw [h.ok.D2_symm p.2 p.1 a b, mul_comm (x p.2)]

theorem Vx_symm (x y : F → T3) (a b : F) : Vx v x y a b = Vx v x y b a := tsum_congr fun p => congrArg (ox x y p * ·) (h.ok.V_symm _ _ a b)

theorem VS_dd {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) : DD v.wF v.wF fun a b => Vx v x y a b + Sx v z a b :=
  DD.add h.ok.hF h.ok.hF (h.V_dd hx hy) (h.S_dd hz)

theorem EE_dd {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) : DD v.wF v.wG fun k φ => E2x v x y k φ + Ex v z k φ :=
  DD.add h.ok.hF h.ok.hG (h.E2_dd hx hy) (h.E_dd hz)

section
variable [LK.Wt (wO v f int)]

/-- `E2` in the ring. -/
theorem E2_ring (hP : LP v f int G M) {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) :
    E2 v f int G M x y z = (LK.trR (wO v f int)).e2 (bF G hP.G_ll) (bM M hP.M_ll) (bF (rF f (Sx v x)) (h.lF (h.S_dd hx)))
      (bH (rH f int (Ex v x)) (h.lH (h.E_dd hx))) (bF (rF f (Sx v y)) (h.lF (h.S_dd hy))) (bH (rH f int (Ex v y)) (h.lH (h.E_dd hy)))
      (bF _ (h.lF (h.VS_dd hx hy hz))) (bH _ (h.lH (h.EE_dd hx hy hz))) := by
  unfold E2 TrR.e2
  rw [h.bFF, h.bFF, h.bFF, h.bFF, h.MH, h.MH, h.GM, h.MH, bl_tr, bl_tr, bl_tr, bl_tr]

theorem S_st {x : F → T3} (hx : Vd v.wF x) : (LK.trR (wO v f int)).st (bF (rF f (Sx v x)) (h.lF (h.S_dd hx))) =
    bF (rF f (Sx v x)) (h.lF (h.S_dd hx)) := bl_st _ _ (funext fun _ => funext fun _ => h.Sx_symm x _ _)

theorem S_mem {x : F → T3} (hx : Vd v.wF x) : bF (rF f (Sx v x)) (h.lF (h.S_dd hx)) ∈ (LK.trR (wO v f int)).I :=
  bl_mem _ _ (h.dF (h.S_dd hx))

theorem E_mem {x : F → T3} (hx : Vd v.wF x) : bH (rH f int (Ex v x)) (h.lH (h.E_dd hx)) ∈ (LK.trR (wO v f int)).I :=
  bl_mem _ _ (h.dH (h.E_dd hx))

theorem VS_mem {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) :
    bF (rF f fun a b => Vx v x y a b + Sx v z a b) (h.lF (h.VS_dd hx hy hz)) ∈ (LK.trR (wO v f int)).I := bl_mem _ _ (h.dF (h.VS_dd hx hy hz))

theorem EE_mem {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z) :
    bH (rH f int fun k φ => E2x v x y k φ + Ex v z k φ) (h.lH (h.EE_dd hx hy hz)) ∈ (LK.trR (wO v f int)).I :=
  bl_mem _ _ (h.dH (h.EE_dd hx hy hz))

/-- A symmetrized block. -/
theorem symB {A B X : Ff → Ff → T3} {hA : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) A}
    {hB : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) B} {hX : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) X}
    (hA' : ∀ a b, A a b = A b a) (e : ∀ a b, X a b = -(mm A B a b + mm A B b a)) :
    bF (int := int) X hX = -(bF A hA * bF B hB + (LK.trR (wO v f int)).st (bF B hB) * bF A hA) := by
  have hs : (LK.trR (wO v f int)).st (bF A hA) = bF A hA := bl_st _ _ (funext fun a => funext fun b => hA' b a)
  have l := hA.mm_ll h.wFf h.wFf h.wFf hB
  have e1 : (LK.trR (wO v f int)).st (bF B hB) * bF A hA = bF (tp (mm A B)) l.tp := by
    have q := (LK.trR (wO v f int)).st_mul (bF A hA) (bF B hB)
    rw [hs, h.bFF] at q
    rw [← q]; exact bl_st _ _ rfl
  have l2 : LL (fun a => v.wF (f a)) (fun a => v.wF (f a)) fun a b => mm A B a b + tp (mm A B) a b := l.add h.wFf h.wFf l.tp
  have e2 : bF (mm A B) l + bF (tp (mm A B)) l.tp = bF (int := int) _ l2 := bl_add _ _ fun _ _ => rfl
  rw [e1, h.bFF, e2]
  exact (bl_neg _ _ fun a b => (e a b).symm).symm

end

/-! ## Gauge directions -/

variable {φ : Gp → T3} (hφ : Vd v.wG φ) (hi : ∀ ψ, ¬ int ψ → φ ψ = 0)

include hφ hi

theorem tr_rC : tr (rG int (Cf v φ)) = 0 := by
  rw [← h.gT0 hφ]
  exact res_sum Subtype.val_injective (u := fun ψ => Cf v φ ψ ψ) fun ψ hψ => h.Cf_int hφ hi (.inl fun q => hψ ⟨ψ, q⟩ rfl)

theorem tr_rB : tr (rF f (Bf v φ)) = 0 := by
  rw [← h.gT1 hφ]
  exact res_sum h.inj (u := fun k => Bf v φ k k) fun k hk => h.Bf_fine hi hk k

theorem tr_rBt {x : F → T3} (hx : Vd v.wF x) : tr (rF f (Bt v x φ)) = pr (mv v.W2 x) (mv v.D φ) := by
  rw [← h.gT2 hφ hx]
  exact res_sum h.inj (u := fun k => Bt v x φ k k) fun k hk => h.Bt_fine x hi hk k

theorem rS_gauge (a b : Ff) : rF f (Sx v (mv v.D φ)) a b =
    -(mm (rF f v.K) (rF f (Bf v φ)) a b + mm (rF f v.K) (rF f (Bf v φ)) b a) := by
  rw [h.rF_rF fun a k b hk => by rw [h.Bf_fine hi hk, mul_zero]]
  exact h.gS hφ (f a) (f b)

theorem rE_gauge (a : Ff) (ψ : {ψ // int ψ}) : mm (rF f (Bf v φ)) (rH f int v.D) a ψ + mm (rH f int v.D) (rG int (Cf v φ)) a ψ =
    rH f int (Ex v (mv v.D φ)) a ψ := by
  rw [h.rF_rH _ h.ok.D_supp, rH_rG (int := int) v.D (C := Cf v φ) fun ω ψ hω => h.Cf_int hφ hi (.inl hω)]
  exact (h.gE hφ (f a) ψ.1).symm

section
variable [LK.Wt (wO v f int)]

theorem E_gauge_ring : bH (rH f int (Ex v (mv v.D φ))) (h.lH (h.E_dd (h.Dφ_vd hφ))) =
    bF (rF f (Bf v φ)) (h.lF (h.Bf_dd hφ)) * bH (rH f int v.D) h.D_r + bH (rH f int v.D) h.D_r * bG (rG int (Cf v φ)) (h.lG (h.Cf_dd hφ)) := by
  rw [h.FH, h.HG]
  exact (bl_add _ _ (h.rE_gauge hφ hi)).symm

end

/-- **The first derivative vanishes in a gauge direction.** -/
theorem E1_gauge (hP : LP v f int G M) : E1 v f int G M (mv v.D φ) = 0 := by
  haveI := h.wt
  rw [h.E1_ring hP (h.Dφ_vd hφ)]
  refine (TrR.pair_gauge h.K_st (h.pairR hP) (bl_mem _ _ (h.dF (h.Bf_dd hφ))) h.p_F (bl_mem _ _ (h.dG (h.Cf_dd hφ))) h.q_G ?_
    (h.symB (fun a b => h.ok.K_symm _ _) (h.rS_gauge hφ hi)) (h.E_gauge_ring hφ hi)).trans ?_
  · rw [bl_tr]; exact h.tr_rC hφ hi
  · rw [bl_tr, h.tr_rB hφ hi, add_zero, neg_zero]

/-- **The second derivative in a gauge direction**, with the induced second-order vector `𝒟_yφ`. -/
theorem E2_gauge (hP : LP v f int G M) {y : F → T3} (hy : Vd v.wF y) (s : Shell v f y) :
    E2 v f int G M (mv v.D φ) y (mv (Ex v y) φ) = -(pr (mv v.W2 y) (mv v.D φ) + pr (mv v.W2 y) (mv v.D φ)) := by
  haveI := h.wt
  have hD := h.Dφ_vd hφ
  have hz := h.β_vd hφ hy
  rw [h.E2_ring hP hD hy hz]
  refine (TrR.pair_gauge2 (B2 := bF (rF f (Bt v y φ)) (h.lF (h.Bt_dd hφ hy))) h.p_st h.p_p h.K_st (h.pairR hP) (h.S_st hy) h.p_F h.p_H h.H_q
    (h.SxD_ring hy s) (bl_mem _ _ (h.dF (h.Bf_dd hφ))) h.p_F (bl_mem _ _ (h.dF (h.Bt_dd hφ hy))) h.p_F (bl_mem _ _ (h.dG (h.Cf_dd hφ)))
    h.q_G (h.symB (fun a b => h.ok.K_symm _ _) (h.rS_gauge hφ hi)) (h.E_gauge_ring hφ hi) ?_ ?_).trans ?_
  · have l1 := (h.lF (h.S_dd hy)).mm_ll h.wFf h.wFf h.wFf (h.lF (h.Bf_dd hφ))
    have l2 := h.K_r.mm_ll h.wFf h.wFf h.wFf (h.lF (h.Bt_dd hφ hy))
    have a1 := h.symB (int := int) (hX := Lib.Ward.LL.neg (l1.add h.wFf h.wFf l1.tp)) (hA := h.lF (h.S_dd hy)) (hB := h.lF (h.Bf_dd hφ))
      (fun a b => h.Sx_symm y _ _) fun _ _ => rfl
    have a2 := h.symB (int := int) (hX := Lib.Ward.LL.neg (l2.add h.wFf h.wFf l2.tp)) (hA := h.K_r) (hB := h.lF (h.Bt_dd hφ hy))
      (fun a b => h.ok.K_symm _ _) fun _ _ => rfl
    have e : ∀ {R : Type} [Ring R] (X1 X2 Y1 Y2 : R), -(Y1 + X1 + (X2 + Y2)) = -(X1 + X2) + -(Y1 + Y2) := fun _ _ _ _ => by abel
    rw [e, ← a1, ← a2]
    refine (bl_add _ _ fun a b => ?_).symm
    have q := h.gV hφ hi hy s (f a) (f b)
    have r1 : ∀ a b, mm (rF f (Sx v y)) (rF f (Bf v φ)) a b = mm (Sx v y) (Bf v φ) (f a) (f b) := fun a b =>
      congrFun (congrFun (h.rF_rF fun a k b hk => by rw [h.Bf_fine hi hk, mul_zero]) a) b
    have r2 : ∀ a b, mm (rF f v.K) (rF f (Bt v y φ)) a b = mm v.K (Bt v y φ) (f a) (f b) := fun a b =>
      congrFun (congrFun (h.rF_rF fun a k b hk => by rw [h.Bt_fine y hi hk, mul_zero]) a) b
    show -(mm (rF f (Sx v y)) (rF f (Bf v φ)) a b + mm (rF f (Sx v y)) (rF f (Bf v φ)) b a) +
      -(mm (rF f v.K) (rF f (Bt v y φ)) a b + mm (rF f v.K) (rF f (Bt v y φ)) b a) = Vx v (mv v.D φ) y (f a) (f b) + Sx v _ (f a) (f b)
    rw [h.Vx_swap, q, r1, r1, r2, r2]
    ring
  · rw [h.FH, h.FH, h.HG]
    have l1 := (h.lF (h.Bf_dd hφ)).mm_ll h.wFf h.wFf h.wGi (h.lH (h.E_dd hy))
    have l2 := (h.lF (h.Bt_dd hφ hy)).mm_ll h.wFf h.wFf h.wGi h.D_r
    have e1 : bH _ l1 + bH _ l2 = bH (int := int) _ (l1.add h.wFf h.wGi l2) := bl_add _ _ fun _ _ => rfl
    rw [e1]
    refine (bl_add _ _ fun a ψ => ?_).symm
    show mm (rF f (Bf v φ)) (rH f int (Ex v y)) a ψ + mm (rF f (Bt v y φ)) (rH f int v.D) a ψ + mm (rH f int (Ex v y)) (rG int (Cf v φ)) a ψ =
      E2x v (mv v.D φ) y (f a) ψ.1 + Ex v _ (f a) ψ.1
    rw [h.rF_rH _ (h.E_supp y), h.rF_rH _ h.ok.D_supp, rH_rG (int := int) (Ex v y) (C := Cf v φ) fun ω ψ hω => h.Cf_int hφ hi (.inl hω), h.E2x_swap]
    exact (h.gE2 hφ hy (f a) ψ.1).symm
  · rw [bl_tr, h.tr_rBt hφ hi hy]

omit hφ hi

/-- **The second derivative does not depend on the pair.** -/
theorem E2_indep (hP : LP v f int G M) (hP' : LP v f int G' M') {x y z : F → T3} (hx : Vd v.wF x) (hy : Vd v.wF y) (hz : Vd v.wF z)
    (s : Shell v f x) (s' : Shell v f y) (s2 : Shell2 v f x y z) : E2 v f int G M x y z = E2 v f int G' M' x y z := by
  haveI := h.wt
  rw [h.E2_ring hP hx hy hz, h.E2_ring hP' hx hy hz]
  refine TrR.pair_indep2 h.p_st h.p_p h.K_st (h.pairR hP) (h.pairR hP') (bl_mem _ _ (h.dF (h.S_dd hx)))
    (h.S_st hx) (bl_mem _ _ (h.dH (h.E_dd hx))) h.p_H (h.SxD_ring hx s)
    (h.S_st hy) h.p_F h.p_H h.H_q (h.SxD_ring hy s')
    (bl_mem _ _ (h.dF (h.VS_dd hx hy hz))) (bl_st _ _ (funext fun a => funext fun b => ?_)) (bl_mem _ _ (h.dH (h.EE_dd hx hy hz))) h.p_H ?_
  · exact congrArg₂ (· + ·) (h.Vx_symm x y _ _) (h.Sx_symm z _ _)
  · rw [h.FH, h.FH, h.FH, h.FH]
    have l1 := (h.lF (h.VS_dd hx hy hz)).mm_ll h.wFf h.wFf h.wGi h.D_r
    have l2 := (h.lF (h.S_dd hx)).mm_ll h.wFf h.wFf h.wGi (h.lH (h.E_dd hy))
    have l3 := (h.lF (h.S_dd hy)).mm_ll h.wFf h.wFf h.wGi (h.lH (h.E_dd hx))
    have l4 := h.K_r.mm_ll h.wFf h.wFf h.wGi (h.lH (h.EE_dd hx hy hz))
    have e1 : bH _ l1 + bH _ l2 = bH (int := int) _ (l1.add h.wFf h.wGi l2) := bl_add _ _ fun _ _ => rfl
    have e2 : bH _ (l1.add h.wFf h.wGi l2) + bH _ l3 = bH (int := int) _ ((l1.add h.wFf h.wGi l2).add h.wFf h.wGi l3) := bl_add _ _ fun _ _ => rfl
    rw [e1, e2]
    refine (bl_add (D := fun _ _ => 0) (hD := (DD.zero).ll h.wFf h.wGi) _ _ fun a ψ => h.SxD2 hx hy hz s s' s2 a ψ).trans ?_
    refine LK.ext fun a b => ?_
    exact em_ind (P := fun a b => em Sum.inl Sum.inr (fun (_ : Ff) (_ : {ψ // int ψ}) => (0 : T3)) a b = 0) Sum.inl_injective Sum.inr_injective
      (fun a b => em_at Sum.inl_injective Sum.inr_injective _ a b) (fun a b q => em_off _ q) a b

end Loc

end YMFlow.M3.Proofs.Retained
