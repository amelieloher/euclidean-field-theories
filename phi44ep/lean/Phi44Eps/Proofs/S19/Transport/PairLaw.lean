module

public import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.PositiveHS.Model
import Phi44Eps.Proofs.S19.Transport.Growth
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S9.Chain.Bayes
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The covariance with a linear function of the field, as a covariance under the law of the observation

Paper `paper/phi44eps.tex`, lines 8129–8135: `cov_{R,h}(X_v, F) = cov(f(h_r), ψ(h_r) | h_R = h)` with `f(k) = E_{r,k}[F]` and `ψ(k) = ⟨v, D_{r,R}⁻¹ k⟩` (`covariance_eq_obs`). The paper differentiates
`E_{R,h}[F] = E[f(h_r) | h_R = h]` in `h`. Here the covariance of `F(φ)` and `ψ(h_r)` is computed in two ways instead, and no derivative is needed: `h_r = h + D_{r,R} φ + ζ` with a noise `ζ` that is independent of
`φ`, so it is `cov(F(φ), ⟨v,φ⟩)`; and given `h_r = k` the field has the law `E_{r,k}`, so it is `cov(f(h_r), ψ(h_r))`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Transport

variable {B : UpperBlock}

/-- `⟨v, φ⟩` on a finite set of sites. -/
theorem fieldPairing_eq {X : Type*} [Fintype X] (v : X → ℝ) : fieldPairing v = fun φ => ∑ x, v x * φ x := funext fun _ => tsum_fintype _

/-- Functions of polynomial growth are in `L²` of the laws of the field. -/
theorem memLp_ferroLaw {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {F : (X → ℝ) → ℝ} (hF : Continuous F) (hp : HasPolyGrowth F) :
    MemLp F 2 (ferroLaw g b J h) := by
  have hb := MeanSource.expBounded_of_hasPolyGrowth hp
  refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 ((integrable_ferroLaw hg b J h (hF.mul hF) (expBounded_mul hb hb)).congr (ae_of_all _ fun φ => ?_))
  exact (sq (F φ)).symm

/-- `cov_{r,k}(X_w, F) = ⟨∂f(k), w⟩` for `f(k) = E_{r,k}[F]` (line 8149). -/
theorem covariance_pairing (hB : B.IsContractive) {F : B.Fld → ℝ} (hF : IsPolyC1 F) (k w : B.Fld) :
    cov[fieldPairing w, F; B.law k] = spinGradient (fun k => ∫ φ, F φ ∂B.law k) k ⬝ᵥ w := by
  have hP := isProbabilityMeasure_law hB k
  have h1 := (meanSourceDerivative (TorusSite B.N) B.g (-B.lam) _ hB.ferroParam (isFerromagnetic hB).1 F hF.contDiff.continuous hF.growth).2 k
  have hL (x : TorusSite B.N) : MemLp (fun φ : B.Fld => φ x) 2 (B.law k) := FieldCovariance.memLp_apply hB.ferroParam.1 _ _ _ x
  have hFL : MemLp F 2 (B.law k) := memLp_ferroLaw hB.ferroParam.1 _ _ _ hF.contDiff.continuous hF.growth
  rw [fieldPairing_eq, covariance_fun_sum_left (fun x => (hL x).const_mul (w x)) hFL]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [covariance_const_mul_left, mul_comm]
  exact congrArg (· * w x) (h1.2 x).symm

/-- The function `ψ(k) = ⟨v, D⁻¹ k⟩` is continuous and grows at most linearly. -/
private theorem linear_facts (M : Matrix (TorusSite B.N) (TorusSite B.N) ℝ) (v : B.Fld) :
    Continuous (fun k : B.Fld => v ⬝ᵥ (M *ᵥ k)) ∧ HasPolyGrowth fun k : B.Fld => v ⬝ᵥ (M *ᵥ k) := by
  refine ⟨by fun_prop, ?_⟩
  let L : B.Fld →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((dotProductBilin ℝ ℝ v).comp (Matrix.mulVecLin M))
  refine ⟨‖L‖, 1, fun k => (L.le_opNorm k).trans ?_⟩
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

/-- **`cov_{R,h}(X_v, F) = cov(f(h_r), ⟨v, D⁻¹ h_r⟩ | h_R = h)`** with `f(k) = E_{r,k}[F]` (line 8134). -/
theorem covariance_eq_obs (hB : B.IsContractive) (h v : B.Fld) {F : B.Fld → ℝ} (hF : IsPolyC1 F) :
    cov[fieldPairing v, F; B.lawR h] = cov[fun k => ∫ φ, F φ ∂B.law k, fun k => v ⬝ᵥ (B.D⁻¹ *ᵥ k); B.obs h] := by
  have hg := hB.ferroParam.1
  have hR := hB.pos.trans hB.lt
  have hFc := hF.contDiff.continuous
  set μ := B.lawR h with hμdef
  set γ := centredGaussian B.D with hγdef
  set ψ : B.Fld → ℝ := fun k => v ⬝ᵥ (B.D⁻¹ *ᵥ k) with hψdef
  set f : B.Fld → ℝ := fun k => ∫ φ, F φ ∂B.law k with hfdef
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_lawR hB h
  have hγ := ObsEnergy.isGaussian_centredGaussian B.D
  have hK := Chain.isMarkovKernel_fieldKernel (N := B.N) B.ε hg B.lam B.r
  have hO := isProbabilityMeasure_obs hB h
  obtain ⟨hψc, hψg⟩ := linear_facts B.D⁻¹ v
  -- the law of the pair, in two ways
  let T : B.Fld × B.Fld → B.Fld × B.Fld := fun p => (h + B.D *ᵥ p.1 + p.2, p.1)
  have hT : Measurable T := (by fun_prop : Continuous T).measurable
  have hTop : torusCutLawTop B.N B.ε B.g B.lam (.ofReal B.R) h = μ := by
    rw [torusCutLawTop, torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hR.le]
    rfl
  have hpair : (μ.prod γ).map T = B.obs h ⊗ₘ Chain.fieldKernel B.N B.ε B.g B.lam B.r := by
    have h1 := Chain.pairLaw_swap (N := B.N) hB.nonneg hB.le hg B.lam (r := B.r) (R := .ofReal B.R) ⟨hB.pos, (length_lt hB).le⟩ h
    rw [torusObsPairLaw, hTop, Measure.map_map measurable_swap (by fun_prop : Continuous fun p : B.Fld × B.Fld => (p.1, h + torusWindowMatrix B.N B.ε B.r (.ofReal B.R) *ᵥ p.1 + p.2)).measurable] at h1
    exact h1
  set Q := B.obs h ⊗ₘ Chain.fieldKernel B.N B.ε B.g B.lam B.r with hQdef
  have hQP : IsProbabilityMeasure Q := by rw [hQdef]; infer_instance
  have hfst : Q.map Prod.fst = B.obs h := Measure.fst_compProd _ _
  have hsnd : Q.map Prod.snd = μ := by
    rw [← hpair, Measure.map_map measurable_snd hT]
    exact Measure.fst_prod (μ := μ) (ν := γ)
  have hFμ : MemLp F 2 μ := memLp_ferroLaw hg _ _ _ hFc hF.growth
  have hψO : MemLp ψ 2 (B.obs h) := by
    rw [obs_eq hB]
    exact PositiveHS.memLp_gibbs (isPerturbation hB h).energy hψg hψc
  have hFQ : MemLp (fun q : B.Fld × B.Fld => F q.2) 2 Q := by
    rw [← hsnd] at hFμ
    exact (memLp_map_measure_iff hFc.aestronglyMeasurable measurable_snd.aemeasurable).1 hFμ
  have hψQ : MemLp (fun q : B.Fld × B.Fld => ψ q.1) 2 Q := by
    rw [← hfst] at hψO
    exact (memLp_map_measure_iff hψc.aestronglyMeasurable measurable_fst.aemeasurable).1 hψO
  -- first way: the noise is independent of the field
  have hlin (p : B.Fld × B.Fld) : ψ (h + B.D *ᵥ p.1 + p.2) = ψ h + (fieldPairing v p.1 + ψ p.2) := by
    simp only [hψdef, fieldPairing_eq, Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_D hB), Matrix.one_mulVec, add_assoc]
    rfl
  have hXc : Continuous (fieldPairing v : B.Fld → ℝ) := by
    rw [fieldPairing_eq]
    fun_prop
  have hXμ : MemLp (fieldPairing v) 2 μ := by
    rw [fieldPairing_eq]
    exact memLp_finsetSum _ fun x _ => (FieldCovariance.memLp_apply hg _ _ _ x).const_mul (v x)
  have hX1 : MemLp (fun p : B.Fld × B.Fld => fieldPairing v p.1) 2 (μ.prod γ) := hXμ.comp_fst γ
  have hF1 : MemLp (fun p : B.Fld × B.Fld => F p.1) 2 (μ.prod γ) := hFμ.comp_fst γ
  have hψ2 : MemLp (fun p : B.Fld × B.Fld => ψ p.2) 2 (μ.prod γ) := by
    have h1 : MemLp (fun p : B.Fld × B.Fld => ψ (h + B.D *ᵥ p.1 + p.2)) 2 (μ.prod γ) := by
      rw [← hpair] at hψQ
      exact (memLp_map_measure_iff (hψc.comp continuous_fst).aestronglyMeasurable hT.aemeasurable).1 hψQ
    refine ((h1.sub (memLp_const (ψ h))).sub hX1).ae_eq (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply, hlin]
    ring
  have hway1 : cov[fun q : B.Fld × B.Fld => F q.2, fun q => ψ q.1; Q] = cov[F, fieldPairing v; μ] := by
    have h1 : cov[fun q : B.Fld × B.Fld => F q.2, fun q => ψ q.1; (μ.prod γ).map T] = cov[fun p => F (T p).2, fun p => ψ (T p).1; μ.prod γ] :=
      covariance_map_fun (hFc.comp continuous_snd).aestronglyMeasurable (hψc.comp continuous_fst).aestronglyMeasurable hT.aemeasurable
    rw [← hpair, h1]
    simp only [T, hlin]
    have h5 : Integrable (fun p : B.Fld × B.Fld => fieldPairing v p.1 + ψ p.2) (μ.prod γ) := (hX1.add hψ2).integrable one_le_two
    have h2 : cov[fun p : B.Fld × B.Fld => F p.1, fun p => fieldPairing v p.1 + ψ p.2; μ.prod γ] = _ := covariance_add_right hF1 hX1 hψ2
    have h3 : cov[fun p : B.Fld × B.Fld => F p.1, fun p => ψ p.2; μ.prod γ] = 0 := (indepFun_prod hFc.measurable hψc.measurable).covariance_eq_zero hF1 hψ2
    have h4 : (μ.prod γ).map Prod.fst = μ := Measure.fst_prod
    rw [covariance_const_add_right h5, h2, h3, add_zero]
    conv_rhs => rw [← h4]
    exact (covariance_map_fun (h4 ▸ hFc.aestronglyMeasurable) (h4 ▸ hXc.aestronglyMeasurable) measurable_fst.aemeasurable).symm
  -- second way: the law of the field given the observation
  have hfO : MemLp f 2 (B.obs h) := by
    have h1 : IsPolyC1 f := isPolyC1_mean hB.ferroParam (isFerromagnetic hB) hFc hF.growth
    rw [obs_eq hB]
    exact PositiveHS.memLp_gibbs (isPerturbation hB h).energy h1.growth h1.contDiff.continuous
  have hway2 : cov[fun q : B.Fld × B.Fld => F q.2, fun q => ψ q.1; Q] = cov[f, ψ; B.obs h] := by
    rw [covariance_eq_sub hFQ hψQ, covariance_eq_sub hfO hψO]
    have h1 := Measure.integral_compProd (hFQ.integrable_mul hψQ)
    have h2 := Measure.integral_compProd (hFQ.integrable one_le_two)
    have h3 := Measure.integral_compProd (hψQ.integrable one_le_two)
    simp only [Pi.mul_apply, integral_mul_const, integral_const, probReal_univ, one_smul] at h1 h2 h3
    simp only [Pi.mul_apply]
    rw [h1, h2, h3]
    rfl
  rw [covariance_comm, ← hway1, hway2]

end Phi44Eps.Proofs.Transport
