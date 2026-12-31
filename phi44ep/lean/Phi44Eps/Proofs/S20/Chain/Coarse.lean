module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S20.Chain.Kernel
import Phi44Eps.Proofs.S9.Chain.Coarse
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The mean given a finer observation

Paper `paper/phi44eps.tex`, e.lower.chain (line 8681). The target is `coarseMeanGivenFine`. By Lemma 9.7(ii) `h_u = D_u D_r⁻¹ h_r + ζ'_u` with a centred Gaussian vector `ζ'_u` that is independent of the field and of the observations
at the lengths up to `r`. Its law is `centredGaussian` of its covariance matrix (`map_noise`), so the conditional mean is a Gaussian integral.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Phi44Eps.Proofs

namespace LowerChainPath

variable {X Ω : Type} [Fintype X] [DecidableEq X] [MeasurableSpace Ω] {P : Measure Ω}

/-- A centred Gaussian vector with the covariance matrix `S` has the law `centredGaussian S`. -/
private theorem map_eq_centredGaussian {Z : Ω → X → ℝ} (hZ : Measurable Z) (hG : IsGaussianProcess (fun x ω => Z ω x) P) (h0 : ∀ x, ∫ ω, Z ω x ∂P = 0) {S : Matrix X X ℝ}
    (hS : S.PosSemidef) (hc : ∀ x y, cov[fun ω => Z ω x, fun ω => Z ω y; P] = S x y) : P.map Z = centredGaussian S := by
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let L : (↥(Finset.univ : Finset X) → ℝ) →L[ℝ] EuclideanSpace ℝ X :=
    (EuclideanSpace.equiv X ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(Finset.univ : Finset X) => ℝ) ⟨x, Finset.mem_univ x⟩
  have hL : HasGaussianLaw (fun ω => WithLp.toLp 2 (Z ω)) P := (hG.hasGaussianLaw Finset.univ).map L
  have hZ2 (x : X) : MemLp (fun ω => Z ω x) 2 P := (hG.hasGaussianLaw_eval x).memLp_two
  have hZL : Measurable fun ω => WithLp.toLp 2 (Z ω) := (WithLp.measurable_toLp 2 _).comp hZ
  have key : P.map (fun ω => WithLp.toLp 2 (Z ω)) = multivariateGaussian 0 S := by
    have hI := hL.isGaussian_map
    refine IsGaussian.ext ?_ ?_
    · rw [integral_id_multivariateGaussian', integral_map hZL.aemeasurable (by fun_prop)]
      ext x
      have h := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm (μ := P) (φ := fun ω => WithLp.toLp 2 (Z ω)) (hL.memLp_two.integrable one_le_two)
      exact h.symm.trans (h0 x)
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun X ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply, covarianceBilin_multivariateGaussian hS,
        covarianceBilin_apply_pi (X := fun x ω => Z ω x) hZ2]
      simp [hc, dotProduct, Matrix.mulVec]
  rw [centredGaussian, ← key, Measure.map_map (WithLp.measurable_ofLp 2 _) hZL]
  rfl

/-- The covariance matrix of one variable of a Gaussian noise is positive semidefinite, and it determines the law of the variable. -/
theorem map_noise {S : Set ℝ} {C : ℝ → ℝ → X → X → ℝ} {ζ : ℝ → Ω → X → ℝ} (hn : IsGaussianNoise S C ζ P) {u : ℝ} (hu : u ∈ S) (hm : Measurable (ζ u)) :
    (Matrix.of (C u u)).PosSemidef ∧ P.map (ζ u) = centredGaussian (Matrix.of (C u u)) := by
  have hP := hn.gaussian.isProbabilityMeasure
  have hG : IsGaussianProcess (fun x ω => ζ u ω x) P := hn.gaussian.comp_right fun x : X => ((⟨u, hu⟩ : S), x)
  have hZ2 (x : X) : MemLp (fun ω => ζ u ω x) 2 P := (hG.hasGaussianLaw_eval x).memLp_two
  have hS : (Matrix.of (C u u)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun x y => ?_) fun v => ?_
    · rw [Matrix.of_apply, Matrix.of_apply, ← hn.covariance u hu u hu, ← hn.covariance u hu u hu, covariance_comm]
      rfl
    · have h1 : star v ⬝ᵥ (Matrix.of (C u u) *ᵥ v) = Var[fun ω => ∑ x, v x * ζ u ω x; P] := by
        rw [← covariance_self (memLp_finsetSum _ fun x _ => (hZ2 x).const_mul (v x)).aestronglyMeasurable.aemeasurable,
          covariance_fun_sum_fun_sum (fun x => (hZ2 x).const_mul (v x)) fun x => (hZ2 x).const_mul (v x)]
        simp only [covariance_const_mul_left, covariance_const_mul_right, hn.covariance u hu u hu, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, star_trivial]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [h1]
      exact variance_nonneg _ _
  exact ⟨hS, map_eq_centredGaussian hm hG (hn.mean_zero u hu) hS fun x y => hn.covariance u hu u hu x y⟩

end LowerChainPath

/-- **The mean given a finer observation** (`Phi44Eps.CoarseMeanGivenFine.Stmt`). -/
theorem coarseMeanGivenFine : Phi44Eps.CoarseMeanGivenFine.Stmt := by
  intro N _ ε g lam hε hε1 hg Ω _ P φ H hch r u hr hru
  have hP := hch.isProbabilityMeasure
  obtain ⟨hS, hn, hind⟩ := observationChainCoarse N ε g lam ⊤ 0 hε hε1 hg ⟨ENNReal.zero_lt_top, fun _ => rfl⟩ Ω P φ H hch r hr ENNReal.ofReal_lt_top
  have hu : u ∈ coarseLengths r ⊤ := ⟨hru, le_top⟩
  set A : Matrix (TorusSite N) (TorusSite N) ℝ := torusWindowMatrix N ε u ⊤ * (torusWindowMatrix N ε r ⊤)⁻¹ with hA
  have hHu : Measurable (H u) := hch.measurable_obs u ⟨hr.trans_le hru, le_top⟩
  have hHr : Measurable (H r) := hch.measurable_obs r ⟨hr, le_top⟩
  have hZ : Measurable (coarseNoise N ε r ⊤ 0 H u) := (hHu.sub_const 0).sub ((Chain.measurable_mulVec A).comp (hHr.sub_const 0))
  obtain ⟨hpsd, hlaw⟩ := LowerChainPath.map_noise hn hu hZ
  have hC : Matrix.of (torusWindowMatrix N ε (max u u) ⊤ - A * torusWindowMatrix N ε u ⊤) = torusWindowMatrix N ε u ⊤ - A * torusWindowMatrix N ε u ⊤ := by
    rw [max_self]
    rfl
  rw [← hA] at hpsd hlaw
  refine ⟨hS, hC ▸ hpsd, fun f hf hi => ?_⟩
  have hw : Measurable fun ω => (φ ω, obsPath H (Ioc 0 r) ω) := hch.measurable_field.prodMk (Measurable.of_eval fun s => hch.measurable_obs s ⟨s.2.1, le_top⟩)
  have hr' : r ∈ Ioc 0 r := ⟨hr, le_rfl⟩
  have hev : Measurable fun w : TorusField N × (Ioc 0 r → TorusField N) => w.2 ⟨r, hr'⟩ := (measurable_pi_apply _).comp measurable_snd
  have hF : Measurable fun p : (TorusField N × (Ioc 0 r → TorusField N)) × TorusField N => f (A *ᵥ p.1.2 ⟨r, hr'⟩ + p.2) :=
    hf.comp (((Chain.measurable_mulVec A).comp (hev.comp measurable_fst)).add measurable_snd)
  have hind' : IndepFun (fun ω => (φ ω, obsPath H (Ioc 0 r) ω)) (coarseNoise N ε r ⊤ 0 H u) P := hind.comp measurable_id (measurable_pi_apply (⟨u, hu⟩ : coarseLengths r ⊤))
  have he (ω : Ω) : f (A *ᵥ H r ω + coarseNoise N ε r ⊤ 0 H u ω) = f (H u ω) := by
    rw [coarseNoise, sub_zero, sub_zero, ← hA, add_sub_cancel]
  have h1 := LowerChainPath.condExp_indep hw hZ hind' hF (hi.congr (.of_forall fun ω => (he ω).symm))
  rw [hlaw, hC] at h1
  have h2 : (fun ω => f (A *ᵥ obsPath H (Ioc 0 r) ω ⟨r, hr'⟩ + coarseNoise N ε r ⊤ 0 H u ω)) = fun ω => f (H u ω) := funext he
  simp only [h2] at h1
  exact h1

end Phi44Eps.Proofs
