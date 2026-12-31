module

public import Phi44Eps.Defs.S20.Trial
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.S20.Chain.Conditional
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Cond
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Given
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Next
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Phi44Eps.Proofs.S20.Weights.Means
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The gradient of `F⁺`

Paper `paper/phi44eps.tex`, e.lower.identity, lines 8728–8733: `v₀ + ∂F⁺ = E[𝒲 | h_{K-1}]`. The derivative of `F + ∑ₓ w̄(x)(ψ(x) - ψ̄(x))` in the field at fixed noise is `∂F + 𝒴 - ℳ + ℛ` (`lineDeriv_total`). It exists almost surely: `ψ̄` is
locally Lipschitz and the law of `h_0` has a density. The derivative passes under the mean given `h_{K-1}` (`condExp_lineDeriv`), and `w̃` and `w` have the same mean given `h_{K-1}`, since `w` is the mean of `w̃` given all `h_t` with `t ≥ 0`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerIdentity

open LowerChainPath

variable {B : LowerBlock}

/-- The derivative of the function of the path at fixed noise, in the direction `δ_y` of the field. -/
private theorem lineDeriv_total (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {F : B.Fld → ℝ} (hF : IsTrialFunction F) {q b : C(unitInterval, TorusSite B.N → ℝ)} {y : TorusSite B.N}
    (hb : ∀ t ∈ Icc (-1) B.last, evalAt B t b = cutColumn B.N B.ε (B.len t) y) (hbar : ∀ x, DifferentiableAt ℝ (fun k => B.psiBar k x) (evalAt B 0 q)) :
    lineDeriv ℝ (total B F) q b = B.grad (-1) F (evalAt B (-1) q) y + ∑ x, (B.wbar F (evalAt B 0 q) x * (B.gradPsi (fun t => evalAt B t q) x y - B.grad 0 (fun k => B.psiBar k x) (evalAt B 0 q) y) +
      (B.psi (fun t => evalAt B t q) x - B.psiBar (evalAt B 0 q) x) * B.grad 0 (fun k => B.wbar F k x) (evalAt B 0 q) y) := by
  have hl := last_nonneg (B := B) hε
  have hw (x : TorusSite B.N) := (isTame_wbar hε hε1 hr hF x).differentiable
  have h1 : HasFDerivAt (fun q : C(unitInterval, TorusSite B.N → ℝ) => F (evalAt B (-1) q)) ((fderiv ℝ F (evalAt B (-1) q)).comp (evalAt B (-1))) q :=
    (hF.differentiable _).hasFDerivAt.comp q (evalAt B (-1)).hasFDerivAt
  have h2 (x : TorusSite B.N) : HasFDerivAt (fun q : C(unitInterval, TorusSite B.N → ℝ) => B.wbar F (evalAt B 0 q) x) ((fderiv ℝ (fun k => B.wbar F k x) (evalAt B 0 q)).comp (evalAt B 0)) q :=
    (hw x _).hasFDerivAt.comp q (evalAt B 0).hasFDerivAt
  have h3 (x : TorusSite B.N) : HasFDerivAt (fun q : C(unitInterval, TorusSite B.N → ℝ) => B.psiBar (evalAt B 0 q) x) ((fderiv ℝ (fun k => B.psiBar k x) (evalAt B 0 q)).comp (evalAt B 0)) q :=
    (hbar x).hasFDerivAt.comp q (evalAt B 0).hasFDerivAt
  have h4 (x : TorusSite B.N) := ((isTame_psi hε hε1 hr x).differentiable q).hasFDerivAt
  have h5 : HasFDerivAt (total B F) _ q := h1.add (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => (h2 x).mul ((h4 x).sub (h3 x)))
  have h6 (x : TorusSite B.N) : fderiv ℝ (fun q : C(unitInterval, TorusSite B.N → ℝ) => B.psi (fun t => evalAt B t q) x) q b = B.gradPsi (fun t => evalAt B t q) x y := by
    rw [fderiv_psi hε hε1 hr, LowerBlock.gradPsi]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hl] at ht
    simp only [hb t ⟨by linarith [ht.1], ht.2⟩, u_cutColumn hε hε1 hr]
  have h7 (x : TorusSite B.N) : B.grad 0 (fun k => B.psiBar k x) (evalAt B 0 q) y = fderiv ℝ (fun k => B.psiBar k x) (evalAt B 0 q) (cutColumn B.N B.ε (B.len 0) y) := (hbar x).lineDeriv_eq_fderiv
  rw [(h5.hasLineDerivAt b).lineDeriv]
  simp only [add_apply, sum_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, h6, h7,
    hb (-1) ⟨le_rfl, by linarith⟩, hb 0 ⟨by norm_num, hl⟩, grad_eq hF.differentiable, grad_eq (hw _)]

private theorem termW_eq (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {F : B.Fld → ℝ} (hF : IsTrialFunction F) {q b : C(unitInterval, TorusSite B.N → ℝ)} {y : TorusSite B.N}
    (hb : ∀ t ∈ Icc (-1) B.last, evalAt B t b = cutColumn B.N B.ε (B.len t) y) (hbar : ∀ x, DifferentiableAt ℝ (fun k => B.psiBar k x) (evalAt B 0 q)) {p : ℝ → B.Fld}
    (hp : ∀ t ∈ Icc (-1) B.last, evalAt B t q = p t) :
    B.termW F p y = zeroWave B.N y + lineDeriv ℝ (total B F) q b + (B.w F (p 0) y - B.tilde (-1) F (p (-1)) y) := by
  have hl := last_nonneg (B := B) hε
  have h1 (x : TorusSite B.N) : B.gradPsi (fun t => evalAt B t q) x y = B.gradPsi p x y := by
    rw [LowerBlock.gradPsi, LowerBlock.gradPsi]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hl] at ht
    simp only [hp t ⟨by linarith [ht.1], ht.2⟩]
  rw [lineDeriv_total hε hε1 hr hF hb hbar]
  simp only [h1, psi_congr hε fun t ht => hp t ⟨by linarith [ht.1], ht.2⟩, hp 0 ⟨by norm_num, hl⟩, hp (-1) ⟨le_rfl, by linarith⟩, LowerBlock.termW, LowerBlock.termY, LowerBlock.termM, LowerBlock.termR,
    LowerBlock.tilde, Pi.add_apply, Pi.sub_apply, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- `v₀ + ∂F⁺ = E[𝒲 | h_{K-1}]` (e.lower.identity). -/
theorem condExp_termW (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    (hch : B.IsChain φ H P) {F : B.Fld → ℝ} (hF : IsTrialFunction F) (y : TorusSite B.N) :
    Integrable (fun ω => B.termW F (B.path H ω) y) P ∧
      P[fun ω => B.termW F (B.path H ω) y | MeasurableSpace.comap (H (B.len B.last)) inferInstance] =ᵐ[P] fun ω => B.tilde B.last (B.next F) (H (B.len B.last) ω) y := by
  have hP := hch.isProbabilityMeasure
  have hl := last_nonneg (B := B) hε
  obtain ⟨L, V, hd⟩ := exists_pathData hε hε1 hg hr hch
  obtain ⟨C, m, hT⟩ := exists_polyLip_total hε hε1 hr hF hg
  have hm := hd.obs_meas B.last
  set b := L (cutColumn B.N B.ε (B.len B.last) y) with hbd
  -- the derivative of the mean
  obtain ⟨-, G, hG, hGc, -, hGd⟩ := condExp_lineDeriv L hm hd.noise_meas hd.indep hd.ac hd.obs_mom hd.noise_mom hT
  have hGn : G = B.next F := by
    obtain ⟨_, _, -, hG', -⟩ := exists_growth hG
    funext k
    rw [next_eq_mean hε hε1 hg hr hch hd hF, hd.eq_mean hT hG' hGc]
  obtain ⟨hDi, -, hDc⟩ := hGd (cutColumn B.N B.ε (B.len B.last) y)
  -- the functions `w̃` and `w` have the same mean
  obtain ⟨_, _, -, htb⟩ := tilde_growth (isTame_of_isTrialFunction hF) (-1) y
  have htm : Measurable fun k => B.tilde (-1) F k y := MovingWeights.measurable_tilde hF (-1) y
  have hti : Integrable (fun ω => B.tilde (-1) F (H (B.len (-1)) ω) y) P := integrable_obs hε hε1 hg hr hch (-1) htm htb
  have hw := condExp_fine hε hε1 hg hr hch (by norm_num : (-1 : ℝ) ≤ 0) htm hti
  have hwi : Integrable (fun ω => B.w F (H (B.len 0) ω) y) P := integrable_condExp.congr hw
  have hwt := condExp_tower (obs_le_fine hr hl) (fine_le hch 0) hw
  -- the derivative exists
  have hbar : ∀ᵐ ω ∂P, ∀ x, DifferentiableAt ℝ (fun k => B.psiBar k x) (H (B.len 0) ω) := by
    refine ae_all_iff.2 fun x => ?_
    obtain ⟨D, n, h⟩ := polyLip_comp (polyLipschitz_psiBar hε hε1 hg hr x) (ContinuousLinearMap.id ℝ B.Fld)
    have hac : P.map (H (B.len 0)) ≪ volume := by
      rw [map_obs hε hε1 hg hr hch]
      exact observationLawDensity B.N B.ε B.g B.lam _ hε.le hε1 hg (B.len_pos hr 0)
    exact ae_of_ae_map (hd.obs_meas 0).aemeasurable (hac.ae_le (FormDomain.ae_differentiableAt_of_locallyLipschitz h.locallyLipschitz))
  have he : (fun ω => B.termW F (B.path H ω) y) =ᵐ[P]
      (fun ω => zeroWave B.N y + lineDeriv ℝ (total B F) (L (H (B.len B.last) ω) + V ω) b) + ((fun ω => B.w F (H (B.len 0) ω) y) - fun ω => B.tilde (-1) F (H (B.len (-1)) ω) y) := by
    filter_upwards [hbar, hd.path] with ω h1 h2
    exact termW_eq hε hε1 hr hF (fun t ht => hd.col t ht y) (fun x => by rw [h2 0 ⟨by norm_num, hl⟩]; exact h1 x) h2
  have h3 : Integrable (fun ω => zeroWave B.N y + lineDeriv ℝ (total B F) (L (H (B.len B.last) ω) + V ω) b) P := (integrable_const _).add hDi
  refine ⟨(h3.add (hwi.sub hti)).congr he.symm, (condExp_congr_ae he).trans ((condExp_add h3 (hwi.sub hti) _).trans ?_)⟩
  have h4 := condExp_add (integrable_const (zeroWave B.N y)) hDi (MeasurableSpace.comap (H (B.len B.last)) inferInstance) (μ := P)
  filter_upwards [h4, condExp_sub hwi hti (MeasurableSpace.comap (H (B.len B.last)) inferInstance), hwt, hDc] with ω h4 h5 h6 h7
  rw [condExp_const hm.comap_le] at h4
  rw [Pi.add_apply, h5, Pi.sub_apply, h6]
  refine (add_eq_left.2 (sub_self _)).trans (h4.trans ?_)
  rw [Pi.add_apply, h7, hGn]
  rfl

end Phi44Eps.Proofs.LowerIdentity
