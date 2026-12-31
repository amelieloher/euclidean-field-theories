module
public import YMFlow.M2.Proofs.Orbit.Log
public import YMFlow.Paper.Defs.Contraction
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.SUChart.SUChart11
public import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor18
import YMFlow.Lib.Taylor.Taylor38

/-!
# The differentiated orbit identity for one term (x.orbit, helper)

Fix a link `e`, a direction `X` and `φ`. For `p = (τ, s)` and a link `f`, `ψ_f(p) = c⁻¹ log Q_f(p)` with
`Q_f(p) = exp(s u_f) exp(τ a_f) exp(s v_f)⁻¹`, `u_f = -cφ(f.1)`, `a_f = c(X at e)_f`, `v_f = -cφ(f.tgt)`:
`exp(cψ(p))` is the image of `exp(cτ X_e)` under the gauge transformation `y ↦ exp(-scφ(y))`. With
`Ψ(p) = (ψ_f(p))_{f ∈ T}` and the chart `G` of a term at `A = 0`, `G(Ψ(p)) = G(τ X_e)` near `0`; so (Calc)
`D²G(0)[X_e, ∇φ] + DG(0)[W_e] = 0` with `W = ∂_τ∂_sψ_e(0)`, which does not depend on the term.
-/

public section

open Filter Topology
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.Orbit

variable {N : ℕ} {β : ℝ}

/-- `Q_f(τ, s) = exp(s u_f) exp(τ a_f) exp(s v_f)⁻¹`. -/
@[expose] noncomputable def Qf (c : ℝ) (e : Link ℤ) (X : Lie N) (φ : Pt ℤ → Lie N) (f : Link ℤ)
    (p : ℝ × ℝ) : SU N :=
  expSU (p.2 • -(c • φ f.1)) * expSU (p.1 • (c • atLink e X f)) * (expSU (p.2 • -(c • φ f.tgt)))⁻¹

/-- `ψ_f(p) = c⁻¹ log Q_f(p)`. -/
@[expose] noncomputable def psi (c : ℝ) (e : Link ℤ) (X : Lie N) (φ : Pt ℤ → Lie N) (f : Link ℤ)
    (p : ℝ × ℝ) : Lie N :=
  c⁻¹ • logSU (Qf c e X φ f p)

theorem Qf_zero (c : ℝ) (e : Link ℤ) (X : Lie N) (φ : Pt ℤ → Lie N) (f : Link ℤ) :
    Qf c e X φ f 0 = 1 := by
  simp [Qf, Lib.SUChart.expSU_zero']

set_option backward.isDefEq.respectTransparency false in
theorem Qf_contDiff (c : ℝ) (e : Link ℤ) (X : Lie N) (φ : Pt ℤ → Lie N) (f : Link ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p => ((Qf c e X φ f p : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
  have h : ∀ Y : Lie N, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p => ((expSU (g p • Y) : SU N) : Matrix (Fin N) (Fin N) ℂ)) :=
    fun Y g hg => Lib.SUChart.contDiff_expSU_mat (hg.smul contDiff_const)
  have h3 : (fun p : ℝ × ℝ => ((expSU (p.2 • -(c • φ f.tgt)))⁻¹ : SU N)) =
      fun p => expSU (p.2 • (c • φ f.tgt)) := by
    funext p
    rw [← Lib.SUChart.expSU_neg, smul_neg, neg_neg]
  unfold Qf
  rw [show (fun p : ℝ × ℝ => ((expSU (p.2 • -(c • φ f.1)) * expSU (p.1 • (c • atLink e X f)) *
      (expSU (p.2 • -(c • φ f.tgt)))⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)) =
      fun p => ((expSU (p.2 • -(c • φ f.1)) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
        ((expSU (p.1 • (c • atLink e X f)) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
        ((expSU (p.2 • (c • φ f.tgt)) : SU N) : Matrix (Fin N) (Fin N) ℂ) by
    funext p
    rw [← congrFun h3 p]
    rfl]
  exact ((h _ _ contDiff_snd).mul (h _ _ contDiff_fst)).mul (h _ _ contDiff_snd)

theorem psi_facts {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (c : ℝ) (e : Link ℤ) (X : Lie N)
    (φ : Pt ℤ → Lie N) (f : Link ℤ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psi c e X φ f) 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), expSU (logSU (Qf c e X φ f p)) = Qf c e X φ f p := by
  obtain ⟨h1, h2⟩ := Lib.SUChart.log_smooth hc hN (Qf_contDiff c e X φ f).contDiffAt (Qf_zero c e X φ f)
  exact ⟨h1.const_smul c⁻¹, h2⟩

theorem psi_zero (c : ℝ) (e : Link ℤ) (X : Lie N) (φ : Pt ℤ → Lie N) (f : Link ℤ) :
    psi c e X φ f 0 = 0 := by
  rw [psi, Qf_zero, Lib.SUChart.logSU_one, smul_zero]

/-- `∂_τψ_f(0) = (X at e)_f`. -/
theorem psi_dtau {c₁ : ℝ} (hc : LogRadius N c₁) {c : ℝ} (hc0 : c ≠ 0) (e : Link ℤ) (X : Lie N)
    (φ : Pt ℤ → Lie N) (f : Link ℤ) :
    HasDerivAt (fun τ : ℝ => psi c e X φ f (τ, 0)) (atLink e X f) 0 := by
  have hF : ContinuousAt (fun τ : ℝ => τ • (c • atLink e X f)) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have hev := eventually_log_exp hc hF (zero_smul ℝ _)
  have h1 : HasDerivAt (fun τ : ℝ => τ • atLink e X f) (atLink e X f) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (atLink e X f)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hev] with τ hτ
  simp only [psi, Qf, zero_smul, Lib.SUChart.expSU_zero', inv_one, one_mul, mul_one]
  rw [hτ, smul_comm τ c, smul_smul, inv_mul_cancel₀ hc0, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- `∂_sψ_f(0) = (∇φ)_f`. -/
theorem psi_ds {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) {c : ℝ} (hc0 : c ≠ 0) (e : Link ℤ)
    (X : Lie N) (φ : Pt ℤ → Lie N) (f : Link ℤ) :
    HasDerivAt (fun s : ℝ => psi c e X φ f (0, s)) (grad φ f) 0 := by
  set u : Lie N := -(c • φ f.1)
  set w : Lie N := c • φ f.tgt
  have hP : ∀ s : ℝ, Qf c e X φ f (0, s) = expSU (s • u) * expSU (s • w) := by
    intro s
    rw [Qf]
    show expSU (s • u) * expSU ((0 : ℝ) • (c • atLink e X f)) * (expSU (s • -(c • φ f.tgt)))⁻¹ = _
    rw [zero_smul, Lib.SUChart.expSU_zero', mul_one, ← Lib.SUChart.expSU_neg, ← smul_neg, neg_neg]
  have e1 : ∀ Y : Lie N, ((expSU ((0 : ℝ) • Y) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    intro Y
    rw [zero_smul, Lib.SUChart.expSU_zero']
    rfl
  have hd : HasDerivAt (fun s : ℝ => ((expSU (s • u) * expSU (s • w) : SU N) :
      Matrix (Fin N) (Fin N) ℂ)) (u + w).mat 0 := by
    have h := (Lib.SUChart.hasDerivAt_expSU_smul u).mul (Lib.SUChart.hasDerivAt_expSU_smul w)
    rw [e1, e1, mul_one, one_mul] at h
    exact h
  have hsm : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun s : ℝ => ((expSU (s • u) * expSU (s • w) : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0 := by
    have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => s • u) :=
      contDiff_id.smul contDiff_const
    have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => s • w) :=
      contDiff_id.smul contDiff_const
    have h1 := Lib.SUChart.contDiff_expSU_mat hu
    have h2 := Lib.SUChart.contDiff_expSU_mat hw
    exact (h1.mul h2).contDiffAt
  have h1 : expSU ((0 : ℝ) • u) * expSU ((0 : ℝ) • w) = 1 := by
    rw [zero_smul, zero_smul, Lib.SUChart.expSU_zero', mul_one]
  have hl := (log_hasDerivAt hc hN hsm h1 hd).const_smul c⁻¹
  have hg : c⁻¹ • (u + w) = grad φ f := by
    simp only [u, w, grad, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    abel
  rw [hg] at hl
  refine hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show c⁻¹ • logSU (Qf c e X φ f (0, s)) = c⁻¹ • logSU (expSU (s • u) * expSU (s • w))
  rw [hP s]

/-- Off the link `e`, `ψ_f` does not depend on `τ`. -/
theorem psi_indep (c : ℝ) {e f : Link ℤ} (hf : f ≠ e) (X : Lie N) (φ : Pt ℤ → Lie N) (τ s : ℝ) :
    psi c e X φ f (τ, s) = psi c e X φ f (0, s) := by
  simp [psi, Qf, atLink, hf]

/-- `∂_τ∂_sΨ(0)` is `W` at `e`, `W = ∂_τ∂_sψ_e(0)`. -/
private theorem Psi_mixed {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (c : ℝ) (e : Link ℤ) (X : Lie N)
    (φ : Pt ℤ → Lie N) (T : Finset (Link ℤ)) :
    fderiv ℝ (fderiv ℝ (fun p (f : T) => psi c e X φ f p)) 0 (1, 0) (0, 1) =
      Lib.Misc.rT T (atLink e (fderiv ℝ (fderiv ℝ (psi c e X φ e)) 0 (1, 0) (0, 1))) := by
  have hψ := psi_facts hc hN c e X φ
  have hΨ : ContDiffAt ℝ 2 (fun p (f : T) => psi c e X φ f p) 0 :=
    contDiffAt_pi.2 fun f => (hψ f).1.of_le (WithTop.coe_le_coe.2 le_top)
  have hb := hasDerivAt_pi.1 (Lib.Taylor.hasDerivAt_partial hΨ)
  have ht : Tendsto (fun τ : ℝ => ((τ, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (X := ℝ) (0 : ℝ)).tendsto 0
  have hdiff : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ f : T, DifferentiableAt ℝ (psi c e X φ f) (τ, 0) :=
    Filter.eventually_all.2 fun f => ht.eventually
      ((((hψ f).1.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)).mono
        fun p hp => hp.differentiableAt (by simp))
  funext f
  have hbf : HasDerivAt (fun τ : ℝ => fderiv ℝ (psi c e X φ f) (τ, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ (fun p (f : T) => psi c e X φ f p)) 0 (1, 0) (0, 1) f) 0 := by
    refine (hb f).congr_of_eventuallyEq ?_
    filter_upwards [hdiff] with τ hτ
    rw [fderiv_pi hτ]
    rfl
  by_cases hf : (f : Link ℤ) = e
  · have h2 := Lib.Taylor.hasDerivAt_partial (ψ := psi c e X φ f) ((hψ f).1.of_le (WithTop.coe_le_coe.2 le_top))
    rw [hbf.unique h2]
    simp only [Lib.Misc.rT, atLink, hf, Pi.single_eq_same]
  · have hev : (fun τ : ℝ => fderiv ℝ (psi c e X φ f) (τ, 0) (0, 1)) =ᶠ[𝓝 0]
        fun _ => deriv (fun s => psi c e X φ f (0, s)) 0 := by
      filter_upwards [hdiff] with τ hτ
      have h1 : HasDerivAt (fun s => psi c e X φ f (τ, s)) (fderiv ℝ (psi c e X φ f) (τ, 0) (0, 1)) 0 :=
        (hτ f).hasFDerivAt.comp_hasDerivAt_of_eq 0 (Lib.Taylor.hasDerivAt_line_snd τ 0) rfl
      have h2 : (fun s => psi c e X φ f (τ, s)) = fun s => psi c e X φ f (0, s) :=
        funext fun s => psi_indep c hf X φ τ s
      rw [h2] at h1
      exact h1.deriv.symm
    rw [hbf.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev)]
    simp only [Lib.Misc.rT, atLink, Pi.single_apply, hf, if_false]

/-- **The differentiated orbit identity for one term**: `D²G(0)[X_e, ∇φ] + DG(0)[W_e] = 0` for the chart
`G` at `A = 0` of every term on every `T ⊇ S_q`, with one `W` for all terms. -/
theorem term_second {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β) (hβ : 0 < β)
    (e : Link ℤ) (X : Lie N) (φ : Pt ℤ → Lie N) :
    ∃ W : Lie N, ∀ (q : Pt ℤ × Finset (Link ℤ)) (T : Finset (Link ℤ)), shiftLinks q.1 q.2 ⊆ T →
      fderiv ℝ (fderiv ℝ (Lib.Taylor.Gt R q T 0)) 0 (Lib.Misc.rT T (atLink e X)) (Lib.Misc.rT T (grad φ)) +
        fderiv ℝ (Lib.Taylor.Gt R q T 0) 0 (Lib.Misc.rT T (atLink e W)) = 0 := by
  set c := β ^ (-(1 : ℝ) / 2) with hcdef
  have hc0 : c ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  refine ⟨fderiv ℝ (fderiv ℝ (psi c e X φ e)) 0 (1, 0) (0, 1), fun q T hT => ?_⟩
  set Ψ : ℝ × ℝ → (T → Lie N) := fun p f => psi c e X φ f p with hΨdef
  have hψ := psi_facts hc hN c e X φ
  have hΨ : ContDiffAt ℝ 2 Ψ 0 :=
    contDiffAt_pi.2 fun f => (hψ f).1.of_le (WithTop.coe_le_coe.2 le_top)
  have hΨ0 : Ψ 0 = 0 := funext fun f => psi_zero c e X φ f
  have hG : ContDiffAt ℝ 2 (Lib.Taylor.Gt R q T 0) 0 :=
    ((Lib.Taylor.Gt_contDiff hc hN R q hT 0).of_le (by norm_num)).contDiffAt
  have hK : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), Lib.Taylor.Gt R q T 0 (Ψ p) =
      (fun τ : ℝ => Lib.Taylor.Gt R q T 0 (Lib.Misc.rT T (τ • atLink e X))) p.1 := by
    have hall : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ f : T,
        expSU (logSU (Qf c e X φ f p)) = Qf c e X φ f p :=
      Filter.eventually_all.2 fun f => (hψ f).2
    filter_upwards [hall] with p hp
    simp only [Lib.Taylor.Gt, Lib.Taylor.term_eq_Orbit]
    set g : Gauge ℤ N := fun y => expSU (p.2 • -(c • φ y))
    refine (Lib.Taylor.termSU_dep R q fun f hf => ?_).trans (Lib.Taylor.termSU_gauge R q g _)
    have hfT := hT hf
    show expSU ((c • (0 + extendZero T (Ψ p))) f) =
      g f.1 * expSU ((c • (0 + extendZero T (Lib.Misc.rT T (p.1 • atLink e X)))) f) * (g f.tgt)⁻¹
    rw [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, zero_add, Lib.Taylor.extendZero_of_mem _ hfT,
      Pi.smul_apply, Pi.add_apply, Pi.zero_apply, zero_add, Lib.Taylor.extendZero_of_mem _ hfT]
    simp only [hΨdef, psi, Lib.Misc.rT, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [hp ⟨f, hfT⟩, Qf, smul_smul p.1 c, mul_comm p.1 c]
  have h10 : fderiv ℝ Ψ 0 (1, 0) = Lib.Misc.rT T (atLink e X) := by
    have h1 : HasDerivAt (fun τ : ℝ => Ψ (τ, 0)) (fderiv ℝ Ψ 0 (1, 0)) 0 :=
      (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (Lib.Taylor.hasDerivAt_line_fst 0 0) rfl
    exact h1.unique (hasDerivAt_pi.2 fun f => psi_dtau hc hc0 e X φ f)
  have h01 : fderiv ℝ Ψ 0 (0, 1) = Lib.Misc.rT T (grad φ) := by
    have h1 : HasDerivAt (fun s : ℝ => Ψ (0, s)) (fderiv ℝ Ψ 0 (0, 1)) 0 :=
      (hΨ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (Lib.Taylor.hasDerivAt_line_snd 0 0) rfl
    exact h1.unique (hasDerivAt_pi.2 fun f => psi_ds hc hN hc0 e X φ f)
  have hid := Lib.Taylor.second_identity (K := fun τ : ℝ => Lib.Taylor.Gt R q T 0 (Lib.Misc.rT T (τ • atLink e X))) hG hΨ hΨ0 hK
  rw [h10, h01, Psi_mixed hc hN c e X φ T] at hid
  exact hid

end YMFlow.M2.Proofs.Orbit
