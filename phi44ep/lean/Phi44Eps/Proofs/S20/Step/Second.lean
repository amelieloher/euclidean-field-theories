module

public import Phi44Eps.Proofs.S20.Identity.Decomp
public import Phi44Eps.Proofs.S20.Step.Path
import Phi44Eps.Proofs.S20.Chain.Conditional
import Phi44Eps.Proofs.S20.Derivatives.Back
import Phi44Eps.Proofs.S20.Derivatives.Cut
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Grad
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Step.Regular
import Phi44Eps.Proofs.S20.Step.Split
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Truncated
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The derivative of `𝒲` in the field

Paper `paper/phi44eps.tex`, Step 5 of the proof of Proposition 20.4 (lines 9313–9320). `slopeW F q x' y` is `∂_y 𝒲(x')`, the sum of `∂_y w(x')`, of the sums with one derivative on `w̄` or on `ψ - ψ̄`, and of the sum with `∂_y∂_{x'}ψ`.
`mean_slope`: by Lemma 20.6(i) and Jensen's inequality the second moment of `∂_y w̃⁺(x')` is at most the second moment of `∂_y 𝒲(x')`.
-/

public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerStep

open LowerChainPath LowerIdentity LowerKernel MovingWeights

variable {B : LowerBlock}

/-- `∂_y ∂_{x'} ψ(x)`. -/
@[expose] noncomputable def gradGradPsi (p : ℝ → B.Fld) (x y y' : TorusSite B.N) : ℝ := -(2 * ∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (p t) x * B.kKer t (x - y) * B.kKer t (x - y'))

/-- `∂_y 𝒲(x')` as a function of the path. -/
@[expose] noncomputable def slopeW (F : B.Fld → ℝ) (p : ℝ → B.Fld) (x' y : TorusSite B.N) : ℝ :=
  B.grad 0 (fun k => B.w F k x') (p 0) y + ∑ x, B.grad 0 (fun k => B.wbar F k x) (p 0) y * B.gradPsi p x x' + ∑ x, B.wbar F (p 0) x * gradGradPsi p x y x' -
    ∑ x, B.grad 0 (fun k => B.wbar F k x) (p 0) y * B.grad 0 (fun k => B.psiBar k x) (p 0) x' - ∑ x, B.wbar F (p 0) x * B.gradTwo (fun k => B.psiBar k x) (p 0) y x' +
    ∑ x, B.grad 0 (fun k => B.wbar F k x) (p 0) x' * B.gradPsi p x y - ∑ x, B.grad 0 (fun k => B.wbar F k x) (p 0) x' * B.grad 0 (fun k => B.psiBar k x) (p 0) y +
    ∑ x, B.gradTwo (fun k => B.wbar F k x) (p 0) y x' * (B.psi p x - B.psiBar (p 0) x)

section Forms

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)
include hε hε1 hr

/-- `q ↦ (t ↦ u_t(x))` as a linear map to `C([0,K-1])`. -/
private theorem exists_uMap (x : TorusSite B.N) : ∃ T : Pth B →L[ℝ] C(Icc 0 B.last, ℝ), ∀ q (t : Icc 0 B.last), T q t = B.u t (evalAt B t q) x := by
  obtain ⟨K, hK, h⟩ := exists_u_bound hε hε1 hr 0 B.last x
  have hadd (t : ℝ) (k k' : B.Fld) : B.u t (k + k') x = B.u t k x + B.u t k' x := by simp only [u_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsmul (t a : ℝ) (k : B.Fld) : B.u t (a • k) x = a * B.u t k x := by
    simp only [u_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  refine ⟨LinearMap.mkContinuous
    { toFun := fun q => ⟨fun t => B.u t (evalAt B t q) x, (continuous_u hε hε1 hr x).comp (continuous_subtype_val.prodMk ((continuous_traj_time q).comp continuous_subtype_val))⟩
      map_add' := fun q q' => ContinuousMap.ext fun t => by
        change B.u t (evalAt B t (q + q')) x = B.u t (evalAt B t q) x + B.u t (evalAt B t q') x
        rw [map_add, hadd]
      map_smul' := fun a q => ContinuousMap.ext fun t => by
        change B.u t (evalAt B t (a • q)) x = a * B.u t (evalAt B t q) x
        rw [map_smul, hsmul] } K fun q => ?_, fun q t => rfl⟩
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => (h t t.2 _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [evalAt_apply]
  exact q.norm_coe_le_norm _

omit hε1 in
/-- `f ↦ ∫₀^{K-1} σ_t f(t) dt` as a linear functional on `C([0,K-1])`. -/
private theorem exists_sigmaInt : ∃ I : C(Icc 0 B.last, ℝ) →L[ℝ] ℝ, ∀ f, I f = ∫ t in (0 : ℝ)..B.last, B.σ t * f (projIcc 0 B.last (last_nonneg hε) t) := by
  have hl := last_nonneg (B := B) hε
  have hσ := continuous_sigma hε hr
  have hc (f : C(Icc 0 B.last, ℝ)) : Continuous fun t => B.σ t * f (projIcc 0 B.last hl t) := hσ.mul (f.continuous.comp continuous_projIcc)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => ∫ t in (0 : ℝ)..B.last, B.σ t * f (projIcc 0 B.last hl t)
      map_add' := fun f f' => by
        rw [← intervalIntegral.integral_add ((hc f).intervalIntegrable _ _) ((hc f').intervalIntegrable _ _)]
        simp only [ContinuousMap.add_apply, mul_add]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        ring } (∫ t in (0 : ℝ)..B.last, |B.σ t|) fun f => ?_, fun f => rfl⟩
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le hl (.of_forall fun t _ => ?_) ((hσ.abs.mul continuous_const).intervalIntegrable _ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)

/-- `∂_y ψ(x)` is a tame function of the path, and its derivative in the direction of `D δ_{y'}` is `∂_{y'}∂_y ψ(x)`. -/
private theorem gradPsi_reg (x y : TorusSite B.N) {b : Pth B} (hb : ∀ t ∈ Icc (-1) B.last, evalAt B t b = cutColumn B.N B.ε (B.len t) y) :
    Reg (fun q : Pth B => B.gradPsi (traj q) x y) ∧ ∀ (q b' : Pth B) (y' : TorusSite B.N), (∀ t ∈ Icc (-1) B.last, evalAt B t b' = cutColumn B.N B.ε (B.len t) y') →
      fderiv ℝ (fun q : Pth B => B.gradPsi (traj q) x y) q b' = gradGradPsi (traj q) x y' y := by
  obtain ⟨T, hT⟩ := exists_uMap hε hε1 hr x
  obtain ⟨I, hI⟩ := exists_sigmaInt hε hr
  have hl := last_nonneg (B := B) hε
  have hp {t : ℝ} (ht : t ∈ uIcc 0 B.last) : (projIcc 0 B.last hl t : ℝ) = t := by
    rw [uIcc_of_le hl] at ht
    rw [projIcc_of_mem hl ht]
  have hk {t : ℝ} (ht : t ∈ uIcc 0 B.last) {b : Pth B} {y : TorusSite B.N} (hb : ∀ t ∈ Icc (-1) B.last, evalAt B t b = cutColumn B.N B.ε (B.len t) y) : B.u t (evalAt B t b) x = B.kKer t (x - y) := by
    rw [uIcc_of_le hl] at ht
    rw [hb t ⟨by linarith [ht.1], ht.2⟩, u_cutColumn hε hε1 hr]
  have e1 : (fun q : Pth B => B.gradPsi (traj q) x y) = fun q => -1 * I (T q * T q * T b) := by
    funext q
    rw [hI, LowerBlock.gradPsi, neg_one_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [ContinuousMap.mul_apply, hT, hp ht, hk ht hb]
    change _ = B.σ t * (B.u t (traj q t) x * B.u t (traj q t) x * B.kKer t (x - y))
    ring
  rw [e1]
  refine ⟨reg_of_isTame ((((isTame_clm T).mul (isTame_clm T)).mul (isTame_const (T b))).clm_comp I |>.const_mul _), fun q b' y' hb' => ?_⟩
  have h1 := T.hasFDerivAt (x := q)
  have h2 := (I.hasFDerivAt.comp q ((h1.mul h1).mul_const (T b))).const_mul (-1)
  have h3 : fderiv ℝ (fun q => -1 * I (T q * T q * T b)) q = _ := h2.fderiv
  rw [h3]
  have e2 : (T q * T b' + T q * T b') * T b = (2 : ℝ) • (T q * T b' * T b) := by
    ext t
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  refine Eq.trans (show _ = -1 * I ((T q * T b' + T q * T b') * T b) by
    simp [mul_comm]
    rw [mul_add (T b), map_add, neg_add]) ?_
  rw [e2, map_smul, smul_eq_mul, hI, gradGradPsi, neg_one_mul]
  congr 2
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [ContinuousMap.mul_apply, hT, hp ht, hk ht hb, hk ht hb']
  change B.σ t * (B.u t (traj q t) x * B.kKer t (x - y') * B.kKer t (x - y)) = _
  ring

private theorem fderiv_psi_col (x y : TorusSite B.N) {b : Pth B} (hb : ∀ t ∈ Icc (-1) B.last, evalAt B t b = cutColumn B.N B.ε (B.len t) y) (q : Pth B) :
    fderiv ℝ (fun q : Pth B => B.psi (traj q) x) q b = B.gradPsi (traj q) x y := by
  have h := fderiv_psi hε hε1 hr x q b
  refine h.trans ?_
  rw [LowerBlock.gradPsi]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (last_nonneg hε)] at ht
  simp only [hb t ⟨by linarith [ht.1], ht.2⟩, u_cutColumn hε hε1 hr]
  rfl

end Forms

variable {S : StaticConstants} {G : GoodTorusConstants} {c C R E 𝒩 : ℝ} {F : B.Fld → ℝ}

private theorem fd_level {f : B.Fld → ℝ} (hf : Reg f) (hl : 0 ≤ B.last) {b : Pth B} {y : TorusSite B.N} (hb : ∀ t ∈ Icc (-1) B.last, evalAt B t b = cutColumn B.N B.ε (B.len t) y) (q : Pth B) :
    fderiv ℝ (fun q : Pth B => f (traj q 0)) q b = B.grad 0 f (traj q 0) y := by
  rw [grad_eq hf.1]
  refine (fd_comp hf (evalAt B 0) q b).trans ?_
  rw [hb 0 ⟨by norm_num, hl⟩]
  rfl

/-- The function `𝒲(x')` of the path is in the class, and its derivative at fixed noise is `slopeW`. -/
private theorem termW_reg (hF : Facts S G c C B R) (hD : Data B E) (hT : IsTrialFunction F) (hS : ∀ x, ContDiff ℝ 2 fun k => B.wbar F k x) {b : TorusSite B.N → Pth B}
    (hb : ∀ y, ∀ t ∈ Icc (-1) B.last, evalAt B t (b y) = cutColumn B.N B.ε (B.len t) y) (x' : TorusSite B.N) :
    Reg (fun q : Pth B => B.termW F (traj q) x') ∧ ∀ q y, fderiv ℝ (fun q : Pth B => B.termW F (traj q) x') q (b y) = slopeW F (traj q) x' y := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hl := last_nonneg (B := B) hε
  have lev {f : B.Fld → ℝ} (hf : Reg f) : Reg fun q : Pth B => f (traj q 0) := hf.comp_clm (evalAt B 0)
  have r1 : Reg fun k => B.w F k x' := reg_of_isTame (isTame_w hε hε1 hr hT x')
  have r2 (x : TorusSite B.N) : Reg fun k => B.wbar F k x := reg_of_isTame (isTame_wbar hε hε1 hr hT x)
  have r3 (x : TorusSite B.N) := reg_gradPsiBar hF hD x x'
  have r4 (x : TorusSite B.N) := reg_psiBar hF hD x
  have r5 (x : TorusSite B.N) : Reg fun k => B.grad 0 (fun k' => B.wbar F k' x) k x' := reg_grad (hS x) (isTame_wbar hε hε1 hr hT x) x'
  have r6 (x : TorusSite B.N) := gradPsi_reg hε hε1 hr x x' (hb x')
  have r7 (x : TorusSite B.N) : Reg fun q : Pth B => B.psi (traj q) x := reg_of_isTame (isTame_psi hε hε1 hr x)
  have p1 (x : TorusSite B.N) := (lev (r2 x)).mul (r6 x).1
  have p2 (x : TorusSite B.N) := (lev (r2 x)).mul (lev (r3 x))
  have p3 (x : TorusSite B.N) := ((r7 x).sub (lev (r4 x))).mul (lev (r5 x))
  have s1 := reg_sum univ p1
  have s2 := reg_sum univ p2
  have s3 := reg_sum univ p3
  have t1 := (lev r1).add s1
  have t2 := t1.sub s2
  refine ⟨t2.add s3, fun q y => ?_⟩
  refine (fd_add t2 s3 q (b y)).trans ?_
  rw [fd_sub t1 s2, fd_add (lev r1) s1, fd_sum _ p1, fd_sum _ p2, fd_sum _ p3]
  simp only [fun x => fd_mul (lev (r2 x)) (r6 x).1 q (b y), fun x => fd_mul (lev (r2 x)) (lev (r3 x)) q (b y), fun x => fd_mul ((r7 x).sub (lev (r4 x))) (lev (r5 x)) q (b y),
    fun x => fd_sub (r7 x) (lev (r4 x)) q (b y), fd_level r1 hl (hb y), fun x => fd_level (r2 x) hl (hb y), fun x => fd_level (r3 x) hl (hb y), fun x => fd_level (r4 x) hl (hb y),
    fun x => fd_level (r5 x) hl (hb y), fun x => (r6 x).2 q (b y) y (hb y), fun x => fderiv_psi_col hε hε1 hr x y (hb y) q]
  simp only [sum_add_distrib, slopeW, LowerBlock.gradTwo, sub_mul, mul_sub, sum_sub_distrib]
  simp only [mul_comm]
  ring

/-- Lemma 20.6(i) and Jensen's inequality for `∂_y w̃⁺(x')`. -/
theorem mean_slope (hF : Facts S G c C B R) (hD : Data B E) (hT : IsTrialFunction F) (hS : ∀ x, ContDiff ℝ 2 fun k => B.wbar F k x) (hN : IsTrialFunction (B.next F)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) {L : B.Fld →L[ℝ] Pth B} {V : Ω → Pth B} (hd : PathData B P H L V) (x' y : TorusSite B.N) :
    Measurable (fun ω => slopeW F (traj (L (H (B.len B.last) ω) + V ω)) x' y) ∧
    ∫⁻ k, ENNReal.ofReal (B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x') k y ^ 2) ∂B.obsLaw B.last ≤
      ∫⁻ ω, ENNReal.ofReal (slopeW F (traj (L (H (B.len B.last) ω) + V ω)) x' y ^ 2) ∂P := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hl := last_nonneg (B := B) hε
  have hP := hd.prob
  let b : TorusSite B.N → Pth B := fun y => L (cutColumn B.N B.ε (B.len B.last) y)
  obtain ⟨hreg, hder⟩ := termW_reg hF hD hT hS (b := b) (fun y t ht => hd.col t ht y) x'
  obtain ⟨C', m, hpl⟩ := hreg.2
  have hm := hd.obs_meas B.last
  obtain ⟨-, g, hg, hgc, -, hgd⟩ := condExp_lineDeriv L hm hd.noise_meas hd.indep hd.ac hd.obs_mom hd.noise_mom hpl
  have hgT : g = fun k => B.tilde B.last (B.next F) k x' := by
    obtain ⟨_, _, -, c1, -⟩ := exists_growth hg
    obtain ⟨_, _, -, c2, -⟩ := exists_growth (CoarseDeriv.polyLipschitz_tilde hN B.last x')
    refine hd.eq_of_ae c1 c2 (hgc.symm.trans (((condExp_congr_ae ?_).trans (condExp_termW hε hε1 hF.param hr hch hT x').2)))
    filter_upwards [hd.path] with ω hω
    exact termW_congr hε F (fun s hs => hω s ⟨by linarith [hs.1], hs.2⟩) x'
  obtain ⟨i1, -, i3⟩ := hgd (cutColumn B.N B.ε (B.len B.last) y)
  have e1 (q : Pth B) : lineDeriv ℝ (fun q : Pth B => B.termW F (traj q) x') q (b y) = slopeW F (traj q) x' y := by
    rw [(hreg.1 q).lineDeriv_eq_fderiv, hder]
  have hΨ : Measurable fun q : Pth B => slopeW F (traj q) x' y := by
    simp only [← e1]
    exact measurable_lineDeriv hreg.1.continuous
  have key := jensen hd hΨ (g := fun k => B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x') k y) (i1.congr (.of_forall fun ω => e1 _)) ?_ (v := fun _ => 1) measurable_const
  · refine ⟨hΨ.comp hd.measurable_sum, ?_⟩
    simp only [one_mul] at key
    refine le_of_eq_of_le ?_ key
    have hgm : Measurable fun k => B.grad B.last (fun k' => B.tilde B.last (B.next F) k' x') k y := CoarseDeriv.measurable_grad (CoarseDeriv.polyLipschitz_tilde hN B.last x') B.last y
    exact (lintegral_obs hF hch B.last (hgm.pow_const 2).ennreal_ofReal).symm
  · refine (condExp_congr_ae (.of_forall fun ω => (e1 _).symm)).trans (i3.trans (.of_forall fun ω => ?_))
    beta_reduce
    rw [hgT]
    rfl

end Phi44Eps.Proofs.LowerStep
