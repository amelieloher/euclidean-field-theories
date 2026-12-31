module

public import YMFlow.M1.Proofs.Fluctuation.Var
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Resolvent.Resolvent01

/-!
# `J`, `K'`, the clauses `Inverse` and `Variational` of 4.9(i) (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem rowB_idK : Lib.Misc.RowB Kern.idK 1 := fun f => by
  have h : ∀ f', |Kern.idK f f'| = if f' = f then (1 : ℝ) else 0 := fun f' => by
    unfold Kern.idK
    by_cases hf : f' = f
    · subst hf; simp
    · rw [if_neg (Ne.symm hf), if_neg hf, abs_zero]
  simp only [h]
  exact ⟨(hasSum_ite_eq f (1 : ℝ)).summable, by rw [tsum_ite_eq]⟩

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K)

theorem jmap_eq : K.jmap p = kmul D.Γ (Lib.Misc.ktr p.TbKern) := by
  funext e f
  unfold Kern.jmap
  rw [D.gamma_eq]; rfl

/-- The Schur constant of `J`. -/
def SJ : ℝ := D.SΓ * (colCard p * Lib.Resolvent.Ct p)

theorem SJ_nonneg : 0 ≤ D.SJ := mul_nonneg D.SΓ_nonneg (SC_nonneg p)

theorem Jrow : Lib.Misc.RowB (K.jmap p) D.SJ := by
  rw [D.jmap_eq]; exact (YMFlow.M1.Fluctuation.RowB.mul D.Γrow) (TbKern_col p D.hb) (SC_nonneg p)

theorem kact_J (B : Field ℤ ℝ) (hB : Memℓ2 B) (e : Link ℤ) :
    Lib.Misc.kact (K.jmap p) B e = D.jB B hB e := by
  rw [D.jmap_eq]
  change Lib.Misc.kact (kmul D.Γ (Lib.Misc.ktr p.TbKern)) (⇑(Lib.Misc.ofF B hB)) e = _
  rw [← kact_comp D.Γrow (TbKern_col p D.hb) (norm_nonneg (Lib.Misc.ofF B hB))
    (Lib.Misc.L2.abs_le (Lib.Misc.ofF B hB))]
  rfl

theorem act_J (B : Field ℤ ℝ) (hB : Memℓ2 B) : (K.jmap p).act B = ⇑(D.jB B hB) := by
  funext e
  rw [← D.kact_J B hB e]
  simp only [Kern.act, smul_eq_mul, Lib.Misc.kact]

theorem unit_eq (f : Link ℤ) : unitField f = ⇑(lp.single 2 f (1 : ℝ) : Lib.Misc.LL) := rfl

theorem Tad_single (f e : Link ℤ) : D.Tad (lp.single 2 f 1) e = p.TbKern f e := by
  classical
  rw [Tad, kop_single]; rfl

include D in
/-- The formula `K' = 1 - T̄J`. -/
theorem prime_eq : K.prime p = fun f f' => Kern.idK f f' - ∑' e, p.TbKern f e * K.jmap p e f' := by
  funext f f'
  unfold Kern.prime
  have hsum : unitField f + unitField f' = ⇑(lp.single 2 f (1 : ℝ) + lp.single 2 f' 1 : Lib.Misc.LL) := by
    rw [lp.coeFn_add]; rfl
  rw [hsum, D.stepInf_eq _ (Lib.Misc.memℓ2_coe _), unit_eq f, D.stepInf_eq _ (Lib.Misc.memℓ2_coe _),
    unit_eq f', D.stepInf_eq _ (Lib.Misc.memℓ2_coe _)]
  simp only [ofF_coe, Q]
  set s := (lp.single 2 f (1 : ℝ) : Lib.Misc.LL)
  set s' := (lp.single 2 f' (1 : ℝ) : Lib.Misc.LL)
  have hΓ : inner ℝ (D.Tad s') (D.Γop (D.Tad s)) = inner ℝ (D.Tad s) (D.Γop (D.Tad s')) := by
    rw [← D.Γop_symm, real_inner_comm]
  have hss : inner ℝ s s' = Kern.idK f f' := by
    classical
    rw [lp.inner_single_left]
    simp only [lp.single_apply, Pi.single_apply, Kern.idK, s']
    by_cases h : f = f' <;> simp [h]
  have hJ : inner ℝ (D.Tad s) (D.Γop (D.Tad s')) = ∑' e, p.TbKern f e * K.jmap p e f' := by
    rw [Lib.Misc.L2.inner_eq]
    refine tsum_congr fun e => ?_
    rw [D.Tad_single, D.jmap_eq]
    congr 1
    rw [Γop_apply, Lib.Misc.kact, kmul]
    exact tsum_congr fun e' => by rw [D.Tad_single]; rfl
  have hn : ‖s + s'‖ ^ 2 = ‖s‖ ^ 2 + 2 * inner ℝ s s' + ‖s'‖ ^ 2 := norm_add_sq_real s s'
  rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, hn, hΓ, ← hss, ← hJ]
  ring

include D in
/-- `K'(f,f') = δ - (T̄J)(f,f')` as a kernel product. -/
theorem prime_eq' : K.prime p = Kern.idK - kmul p.TbKern (K.jmap p) := by
  rw [D.prime_eq]; rfl

theorem act_prime (B : Field ℤ ℝ) (hB : Memℓ2 B) :
    (K.prime p).act B = ⇑(Lib.Misc.ofF B hB - D.Top (D.jB B hB)) := by
  funext f
  have h1 : (K.prime p).act B f = Lib.Misc.kact (K.prime p) B f := by simp only [Kern.act, smul_eq_mul, Lib.Misc.kact]
  have hBb : ∀ k, |B k| ≤ ‖Lib.Misc.ofF B hB‖ := Lib.Misc.L2.abs_le (Lib.Misc.ofF B hB)
  rw [h1, D.prime_eq', kact_sub_kernel rowB_idK ((YMFlow.M1.Fluctuation.RowB.mul (TbKern_row p)) D.Jrow D.SJ_nonneg)
    (norm_nonneg (Lib.Misc.ofF B hB)) hBb, show Lib.Misc.kact Kern.idK B f = B f from kact_delta B f,
    ← kact_comp (TbKern_row p) D.Jrow (norm_nonneg (Lib.Misc.ofF B hB)) hBb]
  rw [lp.coeFn_sub, Pi.sub_apply, Top_apply]
  congr 1
  unfold Lib.Misc.kact
  exact tsum_congr fun e => by rw [← D.kact_J B hB]; rfl

theorem pair_prime (B : Field ℤ ℝ) (hB : Memℓ2 B) : (K.prime p).pair B B = D.Q (Lib.Misc.ofF B hB) := by
  rw [Kern.pair, D.act_prime B hB, Lib.Misc.l2inner_eq B _ hB (Lib.Misc.memℓ2_coe _), ofF_coe, inner_sub_right,
    real_inner_self_eq_norm_sq, Q, real_inner_comm (D.Top _), D.Top_adj, real_inner_comm]
  rfl

include D in
/-- The clause `Inverse` of 4.9(i). -/
theorem inverse : Fluctuation.Inverse p K := by
  rw [Fluctuation.Inverse, D.gamma_eq]
  refine ⟨D.Γtree, D.MΓ, fun e e'' he he'' => ?_⟩
  have h := D.MΓ e'' e he'' he
  rw [show (∑' e', D.Γ e e' * Mker p K e' e'') = ∑' e', Mker p K e'' e' * D.Γ e' e from
    tsum_congr fun e' => by rw [D.Γsymm, M_symm p D.Ksymm, mul_comm], h]
  by_cases h' : e = e''
  · subst h'; simp
  · rw [if_neg (Ne.symm h'), if_neg h']

include D in
/-- The clause `Variational` of 4.9(i). -/
theorem variational : Fluctuation.Variational p K := by
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun g hg => ?_, fun A B hA hB => ?_, D.prime_eq⟩
  · rw [D.act_J B hB]
    exact ⟨⟨Lib.Misc.memℓ2_coe _, D.jB_free B hB⟩, D.stepEnergy_jB B hB,
      fun A hA h => D.stepEnergy_unique A B hA hB h⟩
  · rw [D.pair_prime B hB, D.stepInf_eq B hB]; ring
  · rw [show g = ⇑(Lib.Misc.ofF g hg) from rfl, D.gs_eq, D.gamma_eq, Kern.pair,
      Lib.Misc.Setup.act_eq D.Γ D.SΓ_nonneg D.SΓ_nonneg D.Γrow D.Γcol _ (Lib.Misc.memℓ2_coe _),
      Lib.Misc.l2inner_eq _ _ (Lib.Misc.memℓ2_coe _) (Lib.Misc.memℓ2_coe _)]
    rfl
  · have h2 := D.energy_eq A B hA.1 hB hA.2
    have h3 : A - (K.jmap p).act B = ⇑(Lib.Misc.ofF A hA.1 - D.jB B hB) := by
      rw [D.act_J B hB, lp.coeFn_sub]; rfl
    set x := Lib.Misc.ofF A hA.1 - D.jB B hB
    have h5 : (Mker p K).pair ⇑x ⇑x = inner ℝ x (D.Mop x) := by
      rw [Kern.pair, Lib.Misc.Setup.act_eq (Mker p K) D.SM_nonneg D.SM_nonneg D.Mrow D.Mcol _ (Lib.Misc.memℓ2_coe _),
        Lib.Misc.l2inner_eq _ _ (Lib.Misc.memℓ2_coe _) (Lib.Misc.memℓ2_coe _)]
      rfl
    rw [h3, D.pair_prime B hB, h5]
    unfold stepEnergy at h2
    simp only [x]; unfold jB; linarith

end Setup

end YMFlow.M1.Fluctuation
