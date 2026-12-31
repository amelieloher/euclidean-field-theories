module

public import YMFlow.M1.Proofs.ManySteps.Pull
public import YMFlow.M1.Proofs.ManySteps.RkProps
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# The polynomial `Q` with forms `Q^k = J^* R^k`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {d : ℕ}

/-- The hypotheses on the kernels `J` (Statements 4.9 (iv) and 4.16). -/
structure JHyp (p : BlockParams) (c C : ℝ) : Prop where
  hb : 1 ≤ p.b
  hc : 0 < c
  hC : 0 < C
  hL : JDecay p c C
  hI : GradMap p

theorem pullK_isSymm {K : Kern} {q : ℕ} {R : ℝ} (hK : RowQ K q R) {l : ℕ} {ν : ℝ} (hν : 0 < ν)
    (F : Form N l) (hF : F.onorm ν ≠ ⊤) (hS : F.IsSymm) : (pullK K F).IsSymm := by
  intro σ fs X
  unfold pullK
  rw [cmlm_tsum_apply (pull_summable hK hν F hF (fs ∘ σ)),
    cmlm_tsum_apply (pull_summable hK hν F hF fs)]
  let τ : (Fin l → Link ℤ) ≃ (Fin l → Link ℤ) := Equiv.arrowCongr σ (Equiv.refl (Link ℤ))
  have hτ : ∀ es, τ es = es ∘ σ.symm := fun es => by
    funext t; simp [τ, Equiv.arrowCongr_apply]
  rw [← τ.tsum_eq (fun es => ((∏ t, K (es t) (fs t)) • F es) X)]
  refine tsum_congr fun es => ?_
  rw [hτ]
  simp only [smul_apply, smul_eq_mul, Function.comp_apply]
  congr 1
  · exact Equiv.prod_comp σ (fun t => K (es (σ.symm t)) (fs t)) ▸ (by simp)
  · have h := hS σ (es ∘ σ.symm) X
    simpa [Function.comp_def] using h

section Q

variable {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)} {M : ℕ → ℝ}
  {ν : ℝ} {P : Poly N d}

theorem onorm_Rk_ne_top (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 ≤ ν)
    (hP : P.wnorm ν ≠ ⊤) (k : ℕ) : (Rk μ Zt P k).onorm ν ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP) (onorm_Rk_le hZm hM hν hP k)

/-- The polynomial `Q = Σ_k J^* R^k`. -/
def Qpoly (μ : Measure Ω₀) [IsProbabilityMeasure μ] (Zt : Ω₀ → Field ℤ (Lie N)) {M : ℕ → ℝ}
    {ν : ℝ} (P : Poly N d) (p : BlockParams) (m i : ℕ) {R0 : ℝ}
    (hR0 : RowQ (Jmulti p m i) 0 R0) (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) : Poly N d where
  coef k := (Rk μ Zt P k).pullJ p m i
  coef_eq_zero l hl := by
    rw [Rk_eq_zero l hl]
    funext fs
    simp [Form.pullJ]
  symm k := by
    rw [pullJ_eq]
    exact pullK_isSymm hR0 hν _ (onorm_Rk_ne_top hZm hM hν.le hP k) (Rk_symm hZm hM hν.le hP k)

theorem jrowQ {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C) (m i q : ℕ) :
    ∃ R : ℝ, RowQ (Jmulti p m i) q R := by
  obtain ⟨R, -, hR⟩ := jrow hJ.hb hJ.hc hJ.hC hJ.hL i q
  exact ⟨R, fun e => hR m e⟩

theorem Qpoly_vanishes {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C) {m i : ℕ} {R0 : ℝ}
    (hR0 : RowQ (Jmulti p m i) 0 R0) (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hPv : P.VanishesOnGrad) (hZg : ∀ᵐ ω ∂μ, GrowsPoly (Zt ω)) :
    (Qpoly μ Zt P p m i hR0 hZm hM hν hP).VanishesOnGrad := by
  intro k A j φ
  show ((Rk μ Zt P k).pullJ p m i).evalFin _ = 0
  set B : Fin k → Field ℤ (Lie N) := fun s e => (Function.update A j (gradFin φ)) s e with hB
  obtain ⟨CB, q, hCB0, hBb⟩ := growsPoly_uniform B (fun s => growsPoly_of_finsupp _)
  obtain ⟨R, hR⟩ := jrowQ hJ m i q
  have key := pull_eval hR hν (Rk μ Zt P k) (onorm_Rk_ne_top hZm hM hν.le hP k) B hCB0 hBb
  rw [Lib.Gaussian.evalFin_eq_tsum, pullJ_eq]
  refine Eq.trans key.symm ?_
  obtain ⟨φ', hφ', hact⟩ := jmulti_act_grad hJ.hb hJ.hc hJ.hC hJ.hL hJ.hI m i φ
    (growsPolyPt_of_finsupp φ)
  have hBj : B j = grad ⇑φ := by
    funext e
    simp [hB, gradFin_apply]
  refine Rk_vanish_tsum hZm hM hν hP hPv hZg (fun s => (Jmulti p m i).act (B s))
    (fun s => GrowsPoly_act hR hCB0 (hBb s)) j φ' hφ' ?_
  simp only [hBj]
  exact hact

theorem Qpoly_eval {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C) {m i : ℕ} {R0 : ℝ}
    (hR0 : RowQ (Jmulti p m i) 0 R0) (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (B : Field ℤ (Lie N)) (hB : GrowsPoly B) :
    (Qpoly μ Zt P p m i hR0 hZm hM hν hP).eval B =
      ∫ ω, P.eval ((Jmulti p m i).act B + Zt ω) ∂μ := by
  obtain ⟨CB, q, hBb⟩ := hB
  have hCB0 : 0 ≤ CB := GrowsPoly.const_nonneg hBb
  obtain ⟨R, hR⟩ := jrowQ hJ m i q
  have hA := fun e => (act_bound hR B hCB0 hBb e).2
  rw [integral_eval_eq_Rk hZm hM hν hP (mul_nonneg hCB0 hR.nonneg) hA]
  unfold Poly.eval
  refine Finset.sum_congr rfl fun k _ => ?_
  have key := pull_eval hR hν (Rk μ Zt P k) (onorm_Rk_ne_top hZm hM hν.le hP k) (fun _ => B) hCB0
    (fun _ => hBb)
  refine Eq.trans ?_ key.symm
  rfl

end Q

end YMFlow.M1.ManySteps
