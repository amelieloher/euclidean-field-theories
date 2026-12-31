module

public import YMFlow.M1.Proofs.Fluctuation.Bounds
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.SUChart.SUChart03

/-!
# Statement 4.9(i) for one kernel (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- The data of the step for a kernel of the class, from `gamma_ct`. -/
def mkSetup (p : BlockParams) (hb : 1 ≤ p.b) {η ν c a : ℝ} (hη : 0 < η) (hν : 0 < ν) (hc : 0 < c)
    (ha : 0 < a) (K : Kern) (hK : InClass η ν K) (Γ : Kern)
    (hΓ : (∀ e e', inTree p.b e ∨ inTree p.b e' → Γ e e' = 0) ∧
      (∀ e e', Γ e e' = Γ e' e) ∧
      (∀ e e', |Γ e e'| ≤ 2 * c⁻¹ * Real.exp (-(a * ldist e e'))) ∧
      (∀ e e'', ¬ inTree p.b e → ¬ inTree p.b e'' →
        ∑' e', Mker p K e e' * Γ e' e'' = if e = e'' then 1 else 0) ∧
      (∀ x : Field ℤ ℝ, Memℓ2 x → (∀ e, inTree p.b e → x e = 0) →
        c * ∑' e, x e ^ 2 ≤ ∑' e, x e * Lib.Misc.kact (Mker p K) x e)) : Setup p K where
  c := c
  a := a
  SK := η⁻¹
  Γ := Γ
  hc := hc
  ha := ha
  hb := hb
  hSK := (inv_pos.2 hη).le
  Krow := Lib.Misc.rowB_of_wnorm hν.le (inv_pos.2 hη).le hK.wnorm_le
  Kcol := Lib.Misc.colB_of_wnorm hν.le (inv_pos.2 hη).le hK.wnorm_le
  Ksymm := hK.isSymm
  Γtree := hΓ.1
  Γsymm := hΓ.2.1
  Γdecay := hΓ.2.2.1
  MΓ := hΓ.2.2.2.1
  coer := hΓ.2.2.2.2

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K)

theorem pair_gamma (g : Field ℤ ℝ) (hg : Memℓ2 g) :
    (K.gamma p).pair g g = inner ℝ (Lib.Misc.ofF g hg) (D.Γop (Lib.Misc.ofF g hg)) := by
  rw [D.gamma_eq, Kern.pair, Lib.Misc.Setup.act_eq D.Γ D.SΓ_nonneg D.SΓ_nonneg D.Γrow D.Γcol _ hg,
    Lib.Misc.l2inner_eq _ _ hg (Lib.Misc.memℓ2_coe _)]
  rfl

/-- Statement 4.9(i) with any constants `c, C` dominated by those of the setup. -/
theorem partI {c C : ℝ} (hc : 0 < c) (h1 : c ≤ D.c / D.SM ^ 2) (h2 : c ≤ D.a / 2)
    (hC1 : D.c⁻¹ ≤ C) (hC2 : 2 * D.c⁻¹ ≤ C) (hC3 : D.CJ ≤ C)
    (hC4 : 1 + D.CP * (4 * Lib.SUChart.expSum (D.a / 2)) ≤ C) : Fluctuation.PartI p c C K := by
  have hca : c ≤ D.a := h2.trans (by linarith [D.ha])
  refine ⟨D.inverse, D.variational, fun g hg => ?_, fun e e' => ?_, fun e f => ?_, ?_⟩
  · rw [D.pair_gamma g hg.1, l2sq_eq g hg.1]
    obtain ⟨b1, b2⟩ := D.gamma_bounds (Lib.Misc.ofF g hg.1) hg.2
    have hn := sq_nonneg ‖Lib.Misc.ofF g hg.1‖
    exact ⟨(mul_le_mul_of_nonneg_right h1 hn).trans b1, b2.trans (mul_le_mul_of_nonneg_right hC1 hn)⟩
  · rw [D.gamma_eq]
    refine (D.Γdecay e e').trans (mul_le_mul hC2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      ((mul_nonneg (by norm_num) (inv_pos.2 D.hc).le).trans hC2))
    have : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
    nlinarith
  · refine (D.jmap_decay e f).trans (mul_le_mul hC3 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (D.CJ_nonneg.trans hC3))
    have : (0 : ℝ) ≤ pdist e.1 (coarseZ p.b f.1) := Nat.cast_nonneg _
    nlinarith
  · exact (D.prime_wnorm h2).trans (ENNReal.ofReal_le_ofReal hC4)

end Setup

end YMFlow.M1.Fluctuation
