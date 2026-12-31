module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Free.Solution
public import Phi44Eps.Proofs.S20.Free.Brownian
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.SpanLimit
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Tangent.Expansion
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S9.ChainEquation.Main
import Phi44Eps.Proofs.S9.ChainEquation.Time
import Phi44Eps.Proofs.S9.ChainEquation.Unique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The law of the free chain

Paper `paper/phi44eps.tex`, e.lower.freecov (line 8957). The target is `freeChain`. For a chain with the base `(r_0,k)` the free chain is almost surely
`h⁰_t = (A + D_t)(G_0⁰ k + I_t)` with `I_t = ∫₀ᵗ G_s⁰ (α d_s e^{r_s²Δ})^{1/2} dB_s` (`exists_representation`). By `∂_s G_s⁰ = -α d_s (G_s⁰)² e^{r_s²Δ}` the covariance of `I_s` and `I_t`, `s ≤ t`, is
`G_0⁰ - G_s⁰`. So that of `h⁰_s` and `h⁰_t` is `(A + D_s)(G_0⁰ - G_s⁰)(A + D_t) = (D_s - D_0)(A + D_t) G_0⁰`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace LowerFree

open ChainEquation LowerTangent

variable {B : LowerBlock}

/-! ### The integrand of the noise -/

/-- The matrix `G_t⁰ (α d_t e^{r_t²Δ})^{1/2}`. -/
@[expose] noncomputable def noiseCoeff (B : LowerBlock) (t : ℝ) : B.Mat := B.mat (B.symG t) * chainNoiseMatrix B.N B.ε B.r₀ t

private noncomputable def symI (B : LowerBlock) (t X : ℝ) : ℝ := B.symG t X * (√(B.α * B.d t) * Real.exp (-(B.len t ^ 2 / 2 * X)))

private theorem noiseCoeff_eq (t : ℝ) : noiseCoeff B t = B.mat (symI B t) := by
  have h : chainNoiseMatrix B.N B.ε B.r₀ t = B.mat fun X => √(B.α * B.d t) * Real.exp (-(B.len t ^ 2 / 2 * X)) := by
    ext x y
    rw [mat_const_mul, Matrix.smul_apply, mat_apply, smul_eq_mul]
    simp only [chainNoiseMatrix, torusHeatKernel, LowerBlock.op, neg_mul]
    rfl
  rw [noiseCoeff, h, mat_mul]
  rfl

section Symbols

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)

include hε hε1 hr

theorem contDiff_noiseCoeff (x y : TorusSite B.N) : ContDiff ℝ 1 fun t => noiseCoeff B t x y := by
  have hG (x y : TorusSite B.N) : ContDiff ℝ 1 fun t => B.mat (B.symG t) x y := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_matG hε hε1 hr t x y).differentiableAt, ?_⟩
    rw [show deriv (fun t => B.mat (B.symG t) x y) = fun t => (-B.mat (B.symG t * symM B t)) x y from funext fun t => (hasDerivAt_matG hε hε1 hr t x y).deriv]
    exact (continuous_mat (fun X hX => (continuous_symG hε hε1 hr hX).mul (continuous_symM hε hε1 hr hX)) x y).neg
  simp only [noiseCoeff, Matrix.mul_apply]
  exact ContDiff.sum fun z _ => (hG x z).mul (contDiff_noise hε.le hε1 hr z y)

/-- `∫₀ˢ (G⁰)² α d e^{r²Δ} = G_0⁰ - G_s⁰`. -/
private theorem integral_noiseCoeff (s : ℝ) (x y : TorusSite B.N) :
    ∫ r in (0 : ℝ)..s, ∑ z, noiseCoeff B r x z * noiseCoeff B r y z = (B.mat (B.symG 0) - B.mat (B.symG s)) x y := by
  have hα := (LowerKernel.alpha_bounds hε hε1).1
  have h1 (r : ℝ) : ∑ z, noiseCoeff B r x z * noiseCoeff B r y z = -(-B.mat (B.symG r * symM B r)) x y := by
    have h2 : ∑ z, noiseCoeff B r x z * noiseCoeff B r y z = (noiseCoeff B r * (noiseCoeff B r)ᵀ) x y := by simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h2, noiseCoeff_eq, mat_transpose, mat_mul, Matrix.neg_apply, neg_neg]
    refine congrFun (congrFun (mat_congr fun X _ => ?_) x) y
    have h3 : √(B.α * B.d r) * √(B.α * B.d r) = B.α * B.d r := Real.mul_self_sqrt (mul_nonneg (by linarith) (LowerKernel.d_pos hε hε1 hr r).le)
    have h4 : Real.exp (-(B.len r ^ 2 / 2 * X)) * Real.exp (-(B.len r ^ 2 / 2 * X)) = B.symHeat r X := by
      rw [← Real.exp_add, LowerBlock.symHeat]
      congr 1
      ring
    simp only [Pi.mul_apply, symI, symM]
    linear_combination (B.symG r X ^ 2 * (Real.exp (-(B.len r ^ 2 / 2 * X)) * Real.exp (-(B.len r ^ 2 / 2 * X)))) * h3 + (B.symG r X ^ 2 * (B.α * B.d r)) * h4
  have hc : Continuous fun r => ∑ z, noiseCoeff B r x z * noiseCoeff B r y z :=
    continuous_finsetSum _ fun z _ => (contDiff_noiseCoeff hε hε1 hr x z).continuous.mul (contDiff_noiseCoeff hε hε1 hr y z).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -B.mat (B.symG r) x y) (fun r _ => ((hasDerivAt_matG hε hε1 hr r x y).neg).congr_deriv (h1 r).symm)
    (hc.intervalIntegrable _ _), Matrix.sub_apply]
  ring

end Symbols

/-! ### The representation -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The value of a chain at its base. -/
private theorem start_eq (hε : 0 ≤ B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) {R : ℝ} (hR : 0 < R) {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    (hch : IsTorusChain B.N B.ε B.g B.lam (.ofReal R) k φ H P) : ∀ᵐ ω ∂P, H R ω = k := by
  have hRm : R ∈ chainLengths (ENNReal.ofReal R) := ⟨hR, le_rfl⟩
  have h1 : P.map (H R) = Measure.dirac k := by
    rw [Fluctuations.chain_map_obs hε hε1 hg ⟨ENNReal.ofReal_pos.2 hR, fun h => absurd h ENNReal.ofReal_ne_top⟩ hch hRm]
    exact ObsLaws.obsLaw_self hg.1 hR k
  have h2 : ∀ᵐ x ∂P.map (H R), x = k := by
    rw [h1, ae_dirac_iff (measurableSet_eq)]
  exact ae_of_ae_map (hch.measurable_obs R hRm).aemeasurable h2

/-- **The free chain and the Brownian motion**: `h⁰_t = (A + D_t)(G_0⁰ k + I_t)` for all `t ≥ 0`, almost surely. The paths of the chain are continuous. -/
theorem exists_representation (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    (hch : B.IsChainFrom 0 k φ H P) :
    ∃ β : ℝ → Ω → B.Fld, IsGaussianMotion (fun _ => 1) β P ∧ ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Ici 0) ∧
      ∀ q, B.IsFreeChain (B.path H ω) q → ∀ t, 0 ≤ t → q t = B.mat (symW B t) *ᵥ (B.mat (B.symG 0) *ᵥ k + pathIntegral (noiseCoeff B) (fun t => β t ω) t) := by
  have hch' : IsTorusChain B.N B.ε B.g B.lam (.ofReal B.r₀) k φ H P := by
    have h := hch
    unfold LowerBlock.IsChainFrom at h
    rwa [B.len_zero] at h
  obtain ⟨W, hW, hsol, -⟩ := observationChainEquation B.N B.ε B.g B.lam _ k hε.le hε1 hg ⟨ENNReal.ofReal_pos.2 hr, fun h => absurd h ENNReal.ofReal_ne_top⟩ Ω P φ H hch' B.r₀ ⟨hr, le_rfl⟩
  obtain ⟨β, hβ, hβe⟩ := exists_motion hW
  refine ⟨β, hβ, ?_⟩
  have h0 : ∀ᵐ ω ∂P, ∀ x, W x 0 ω = 0 := ae_all_iff.2 fun x => (hW.brownian x).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [hsol, start_eq hε.le hε1 hg hr hch', hβe, h0] with ω h1 h2 h3 h4
  rw [h2] at h1
  obtain ⟨h5, h6⟩ := (isChainPath_iff hε.le hε1 hg hr).1 h1
  have hlen : ContinuousOn B.len (Ici 0) := fun t _ => (LowerKernel.hasDerivAt_len B t).continuousAt.continuousWithinAt
  have hp : ContinuousOn (B.path H ω) (Ici 0) := h5.comp hlen fun t ht => by
    have h := len_mem hr (mem_Ici.1 ht)
    rwa [B.len_zero] at h
  refine ⟨hp, fun q hq t ht => ?_⟩
  refine freeChain_noise hε hε1 hg hr hp hq (contDiff_noise hε.le hε1 hr) (hβ.continuous ω) (fun t ht x => ?_) ht
  have h7 : (fun (t : ℝ) (y : TorusSite B.N) => noisePath W ω y t.toNNReal) = fun t => β t ω := funext fun t => funext fun y => (h3 t y).symm
  have h8 := smoothStochasticIntegral_eq (a := chainNoiseMatrix B.N B.ε B.r₀) (noisePath W ω) h4 t x
  rw [h7] at h8
  rw [← h8]
  exact h6 t ht x

/-! ### The covariances -/

/-- The covariance of linear functions of two random vectors. -/
private theorem covariance_mulVec [IsFiniteMeasure P] {U V : Ω → B.Fld} (hU : ∀ z, MemLp (fun ω => U ω z) 2 P) (hV : ∀ z, MemLp (fun ω => V ω z) 2 P) {E : ℝ → ℝ}
    (hE : ∀ z w, cov[fun ω => U ω z, fun ω => V ω w; P] = B.mat E z w) (S T : ℝ → ℝ) (y x : TorusSite B.N) :
    cov[fun ω => (B.mat S *ᵥ U ω) y, fun ω => (B.mat T *ᵥ V ω) x; P] = B.mat (S * E * T) y x := by
  simp only [Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum (fun z => (hU z).const_mul _) fun w => (hV w).const_mul _, ← mat_mul, ← mat_mul]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hE, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  rw [← congrFun (congrFun (mat_transpose T) x) w, Matrix.transpose_apply]
  ring

private theorem covariance_congr_ae {X X' Y Y' : Ω → ℝ} (h : X =ᵐ[P] X') (h' : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae h, integral_congr_ae h']
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with ω h1 h2
  rw [h1, h2]

private theorem memLp_mulVec {U : Ω → B.Fld} (hU : ∀ z, MemLp (fun ω => U ω z) 2 P) (S : ℝ → ℝ) (x : TorusSite B.N) : MemLp (fun ω => (B.mat S *ᵥ U ω) x) 2 P :=
  memLp_finsetSum _ fun z _ => (hU z).const_mul _

/-- A finite family of Gaussian variables, shifted by constants. -/
private theorem hasGaussianLaw_const_add {ι : Type} [Fintype ι] {Y : ι → Ω → ℝ} (h : HasGaussianLaw (fun ω i => Y i ω) P) (c : ι → ℝ) : HasGaussianLaw (fun ω i => c i + Y i ω) P := by
  refine ⟨h.aemeasurable.const_add c, ?_⟩
  have h1 := h.isGaussian_map
  have h2 : P.map (fun ω i => c i + Y i ω) = (P.map fun ω i => Y i ω).map fun v => c + v := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable]
    rfl
  rw [h2]
  infer_instance

/-- The properties of the integral `I_t`. -/
private theorem noise_facts (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) [IsProbabilityMeasure P] {β : ℝ → Ω → B.Fld} (hβ : IsGaussianMotion (fun _ => 1) β P) :
    (∀ t, 0 ≤ t → ∀ z, MemLp (fun ω => pathIntegral (noiseCoeff B) (fun t => β t ω) t z) 2 P) ∧
    ∀ s t, 0 ≤ s → s ≤ t → ∀ z w, cov[fun ω => pathIntegral (noiseCoeff B) (fun t => β t ω) s z, fun ω => pathIntegral (noiseCoeff B) (fun t => β t ω) t w; P] =
      B.mat (fun X => B.symG 0 X - B.symG s X) z w := by
  have ha := contDiff_noiseCoeff hε hε1 hr
  have hL (t : ℝ) (ht : 0 ≤ t) (z : TorusSite B.N) : MemLp (fun ω => pathIntegral (noiseCoeff B) (fun t => β t ω) t z) 2 P :=
    ((isGaussianProcess_integral hβ ha).hasGaussianLaw_eval (⟨t, ht⟩, z)).memLp_two
  refine ⟨hL, fun s t hs hst z w => ?_⟩
  rw [covariance_eq_sub (hL s hs z) (hL t (hs.trans hst) w), integral_pathIntegral hβ ha hs, zero_mul, sub_zero]
  refine (covariance_pathIntegral hβ ha hs hst z w).trans ((integral_noiseCoeff hε hε1 hr s z w).trans ?_)
  rw [Matrix.sub_apply, mat_apply, mat_apply, mat_apply]
  exact (LowerKernel.torusLaplaceKernel_sub _ _ _).symm

/-- `(A + D_s)(G_0⁰ - G_s⁰)(A + D_t) = (D_s - D_0)(A + D_t) G_0⁰`. -/
private theorem symbol_identity (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (s t : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    symW B s X * (B.symG 0 X - B.symG s X) * symW B t X = (B.symD s X - B.symD 0 X) * (B.symA X + B.symD t X) * B.symG 0 X := by
  have h0 := symG_mul_symW hε hε1 hr 0 hX
  have hs := symG_mul_symW hε hε1 hr s hX
  simp only [symW] at h0 hs ⊢
  linear_combination (B.symA X + B.symD t X) * h0 - (B.symA X + B.symD t X) * hs

/-! ### The free chain as a linear function of the noise -/

/-- `Q_t = (A + D_t)(c + I_t)` almost surely, with a centred Gaussian process `I` with the covariance `G_0⁰ - G_s⁰`. -/
private structure Rep (B : LowerBlock) (P : Measure Ω) (c : B.Fld) (I : ℝ → Ω → B.Fld) (Q : Ω → ℝ → B.Fld) : Prop where
  ae : ∀ t, 0 ≤ t → ∀ x, (fun ω => Q ω t x) =ᵐ[P] fun ω => (B.mat (symW B t) *ᵥ c) x + (B.mat (symW B t) *ᵥ I t ω) x
  memLp : ∀ t, 0 ≤ t → ∀ z, MemLp (fun ω => I t ω z) 2 P
  mean : ∀ t, 0 ≤ t → ∀ z, ∫ ω, I t ω z ∂P = 0
  cov : ∀ s t, 0 ≤ s → s ≤ t → ∀ z w, cov[fun ω => I s ω z, fun ω => I t ω w; P] = B.mat (fun X => B.symG 0 X - B.symG s X) z w
  gaussian : IsGaussianProcess (fun (i : Ici (0 : ℝ) × TorusSite B.N) ω => I i.1 ω i.2) P

private theorem exists_rep (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
    (hch : B.IsChainFrom 0 k φ H P) {Q : Ω → ℝ → B.Fld} (hQ : ∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω)) : ∃ I, Rep B P (B.mat (B.symG 0) *ᵥ k) I Q := by
  have hP := hch.isProbabilityMeasure
  obtain ⟨β, hβ, hrep⟩ := exists_representation hε hε1 hg hr hch
  have ha := contDiff_noiseCoeff hε hε1 hr
  obtain ⟨hL, hcov⟩ := noise_facts hε hε1 hr hβ
  refine ⟨fun t ω => pathIntegral (noiseCoeff B) (fun t => β t ω) t, fun t ht x => ?_, hL, fun t ht z => integral_pathIntegral hβ ha ht z, hcov, isGaussianProcess_integral hβ ha⟩
  filter_upwards [hrep, hQ] with ω h1 h2
  rw [h1.2 _ h2 t ht, Matrix.mulVec_add, Pi.add_apply]

namespace Rep

variable {c : B.Fld} {I : ℝ → Ω → B.Fld} {Q : Ω → ℝ → B.Fld}

private theorem memLp_free [IsProbabilityMeasure P] (h : Rep B P c I Q) (t : ℝ) (ht : 0 ≤ t) (x : TorusSite B.N) : MemLp (fun ω => Q ω t x) 2 P := by
  have h1 : MemLp (fun ω => (B.mat (symW B t) *ᵥ I t ω) x) 2 P := memLp_mulVec (h.memLp t ht) _ x
  have h2 : MemLp (fun ω => (B.mat (symW B t) *ᵥ c) x + (B.mat (symW B t) *ᵥ I t ω) x) 2 P := MemLp.add (memLp_const _) h1
  exact h2.ae_eq (h.ae t ht x).symm

private theorem gaussian_free [IsProbabilityMeasure P] (h : Rep B P c I Q) : IsGaussianProcess (fun (i : Ici (0 : ℝ) × TorusSite B.N) ω => Q ω i.1 i.2) P := by
  refine ⟨fun J => ?_⟩
  have h2 := OrnsteinUhlenbeck.hasGaussianLaw_of_isSpanLimit h.gaussian (fun p => h.mean p.1 p.1.2 p.2) (ι := J)
    (Y := fun i ω => (B.mat (symW B i.1.1) *ᵥ I i.1.1 ω) i.1.2) fun i => OrnsteinUhlenbeck.IsSpanLimit.sum _ fun z =>
      (OrnsteinUhlenbeck.IsSpanLimit.of_mem (Submodule.subset_span ⟨(i.1.1, z), rfl⟩)).const_mul _
  refine (hasGaussianLaw_const_add h2 fun i => (B.mat (symW B i.1.1) *ᵥ c) i.1.2).congr ?_
  filter_upwards [ae_all_iff.2 fun i : J => h.ae i.1.1 i.1.1.2 i.1.2] with ω h
  funext i
  exact (h i).symm

private theorem mean_free [IsProbabilityMeasure P] (h : Rep B P c I Q) (t : ℝ) (ht : 0 ≤ t) (x : TorusSite B.N) : ∫ ω, Q ω t x ∂P = (B.mat (symW B t) *ᵥ c) x := by
  have h2 : ∫ ω, (B.mat (symW B t) *ᵥ I t ω) x ∂P = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum _ fun z _ => ((h.memLp t ht z).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun z _ => by rw [integral_const_mul, h.mean t ht, mul_zero]
  rw [integral_congr_ae (h.ae t ht x), integral_add (integrable_const _) ((memLp_mulVec (h.memLp t ht) _ x).integrable one_le_two), h2, add_zero, integral_const, probReal_univ, one_smul]

/-- The symbol of the covariance of `h⁰_s` and `h⁰_t`. -/
@[expose] noncomputable def symE (B : LowerBlock) (s t X : ℝ) : ℝ := (B.symD s X - B.symD 0 X) * (B.symA X + B.symD t X) * B.symG 0 X

private theorem cov_free [IsProbabilityMeasure P] (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (h : Rep B P c I Q) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y x : TorusSite B.N) :
    cov[fun ω => Q ω s y, fun ω => Q ω t x; P] = B.mat (symE B s t) y x := by
  have ht := hs.trans hst
  rw [covariance_congr_ae (h.ae s hs y) (h.ae t ht x), covariance_const_add_left ((memLp_mulVec (h.memLp s hs) _ y).integrable one_le_two),
    covariance_const_add_right ((memLp_mulVec (h.memLp t ht) _ x).integrable one_le_two), covariance_mulVec (h.memLp s hs) (h.memLp t ht) (h.cov s t hs hst)]
  exact congrFun (congrFun (mat_congr fun X hX => symbol_identity hε hε1 hr s t hX) y) x

private theorem u_apply (t : ℝ) (q : B.Fld) (x : TorusSite B.N) : B.u t q x = (B.d t)⁻¹ * (B.mat (B.symF t) *ᵥ q) x := rfl

private theorem cov_free_u [IsProbabilityMeasure P] (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (h : Rep B P c I Q) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y x : TorusSite B.N) :
    cov[fun ω => Q ω s y, fun ω => B.u t (Q ω t) x; P] = B.mat (B.symCov s t) y x := by
  have h2 : (fun ω => Q ω s y) = fun ω => (B.mat (fun _ => 1) *ᵥ Q ω s) y := funext fun ω => by rw [mat_one, Matrix.one_mulVec]
  have h3 : B.symCov s t = fun X => (B.d t)⁻¹ * (((fun _ => 1 : ℝ → ℝ) * symE B s t * B.symF t) X) := by
    funext X
    simp only [LowerBlock.symCov, symE, Pi.mul_apply]
    ring
  simp only [u_apply]
  rw [covariance_const_mul_right, h2, covariance_mulVec (h.memLp_free s hs) (h.memLp_free t (hs.trans hst)) (h.cov_free hε hε1 hr s t hs hst), h3, mat_const_mul, Matrix.smul_apply, smul_eq_mul]

private theorem cov_u_u [IsProbabilityMeasure P] (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (h : Rep B P c I Q) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y x : TorusSite B.N) :
    cov[fun ω => B.u s (Q ω s) y, fun ω => B.u t (Q ω t) x; P] = B.mat (B.symCovU s t) y x := by
  have h3 : B.symCovU s t = fun X => (B.d s)⁻¹ * ((B.d t)⁻¹ * (B.symF s * symE B s t * B.symF t) X) := by
    funext X
    simp only [LowerBlock.symCovU, LowerBlock.symCov, symE, min_eq_left hst, max_eq_right hst, Pi.mul_apply]
    ring
  simp only [u_apply]
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_mulVec (h.memLp_free s hs) (h.memLp_free t (hs.trans hst)) (h.cov_free hε hε1 hr s t hs hst), h3, mat_const_mul,
    mat_const_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]

end Rep

private theorem mat_even (S : ℝ → ℝ) (x y : TorusSite B.N) : B.mat S y x = B.op S (x - y) := by rw [← mat_apply, ← congrFun (congrFun (mat_transpose S) x) y, Matrix.transpose_apply]

/-- `(A + D_t) G_0⁰ = (d_t/d_0) 𝒰⁰_{0,t}`. -/
theorem symW_mul_symG_zero (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (t : ℝ) (k : B.Fld) (x : TorusSite B.N) :
    (B.mat (symW B t) *ᵥ (B.mat (B.symG 0) *ᵥ k)) x = B.d t / B.d 0 * (B.mat (B.symU 0 t) *ᵥ k) x := by
  have h3 : symW B t * B.symG 0 = fun X => Real.exp (B.α * (t - 0)) * B.symU 0 t X := by
    funext X
    simp only [Pi.mul_apply, LowerBlock.symU, symW]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [d_div_d hε1 hr, mat_mulVec_mulVec, h3, mat_const_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

end LowerFree

open LowerFree

/-- **The free chain** (`Phi44Eps.FreeChain.Stmt`, e.lower.freecov, line 8957). -/
theorem freeChain : Phi44Eps.FreeChain.Stmt := by
  intro B hε hε1 hg hr
  refine ⟨fun p hp => ?_, fun k Ω _ P φ H hch Q hQ => ?_⟩
  · obtain ⟨q, hq⟩ := exists_freeChain hε hε1 hg hr hp
    exact ⟨q, hq, fun q' hq' t ht => (freeChain_formula hε hε1 hg hr hp hq' ht).trans (freeChain_formula hε hε1 hg hr hp hq ht).symm⟩
  have hP := hch.isProbabilityMeasure
  obtain ⟨I, h⟩ := exists_rep hε hε1 hg hr hch hQ
  refine ⟨h.gaussian_free, fun t ht x => (h.mean_free t ht x).trans (symW_mul_symG_zero hε1 hr t k x), fun s t hs hst x y => ⟨?_, ?_⟩, fun t t' ht ht' x y => ?_⟩
  · exact (h.cov_free hε hε1 hr s t hs hst y x).trans (mat_even _ x y)
  · exact (h.cov_free_u hε hε1 hr s t hs hst y x).trans (mat_even _ x y)
  · rcases le_total t t' with h1 | h1
    · exact (h.cov_u_u hε hε1 hr t t' ht h1 x y).trans (mat_apply _ x y)
    · rw [covariance_comm, B.symCovU_comm]
      exact (h.cov_u_u hε hε1 hr t' t ht' h1 y x).trans (mat_even _ x y)

end Phi44Eps.Proofs
