module

public import Phi44Eps.Statements.S9.ChainStatements
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The law of the field and one observation

Paper `paper/phi44eps.tex`, line 2957. The target is `observationPairLaw`. The noise `ζ_r` of a chain is a centred Gaussian vector with the covariance matrix `D_{r,R}`, so its law is
`centredGaussian D_{r,R}`, since a Gaussian law is determined by its mean and its covariance. It is independent of the field, so the pair has the product law.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Phi44Eps.Proofs

namespace ChainExists

/-- A centred Gaussian vector with the covariance matrix `S` has the law `centredGaussian S`. -/
private theorem map_eq_centredGaussian {X Ω : Type} [Fintype X] [DecidableEq X] [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → X → ℝ} (hZ : Measurable Z)
    (hG : IsGaussianProcess (fun x ω => Z ω x) P) (h0 : ∀ x, ∫ ω, Z ω x ∂P = 0) {S : Matrix X X ℝ} (hS : S.PosSemidef)
    (hc : ∀ x y, cov[fun ω => Z ω x, fun ω => Z ω y; P] = S x y) : P.map Z = centredGaussian S := by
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

private theorem posSemidef_window {N : ℕ} [NeZero N] {ε r : ℝ} {R : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : r ∈ chainLengths R) :
    (torusWindowMatrix N ε r R).PosSemidef := by
  rcases hr.2.lt_or_eq with h | h
  · exact (ObsEnergy.torusWindowMatrix_posDef hε (by linarith) hr.1 h).posSemidef
  · have e : torusWindowMatrix N ε r R = 0 := by
      funext x y
      rw [torusWindowMatrix, ← h, torusWindowKernel_ofReal N ε r hr.1, sub_self]
      rfl
    rw [e]
    exact Matrix.PosSemidef.zero

end ChainExists

/-- **The law of the field and one observation** (`Phi44Eps.ObservationPairLaw.Stmt`). -/
theorem observationPairLaw : Phi44Eps.ObservationPairLaw.Stmt := by
  intro N _ ε g lam R h hε hε1 _ _ Ω _ P φ H hch r hr
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  let S := torusWindowMatrix N ε r R
  let Z : Ω → TorusField N := obsNoise (fun r => torusWindowMatrix N ε r R) (fun _ => h) φ H r
  have hφ := hch.measurable_field
  have hSφ : Measurable fun ω => S *ᵥ φ ω := Measurable.of_eval fun x =>
    Finset.measurable_fun_sum _ fun y _ => ((measurable_pi_apply y).comp hφ).const_mul (S x y)
  have hZe (ω : Ω) : Z ω = H r ω - h - S *ᵥ φ ω := by
    funext x
    simp only [Z, obsNoise, tsum_fintype, Pi.sub_apply, Matrix.mulVec, dotProduct, S]
  have hZ : Measurable Z := by
    rw [funext hZe]
    exact ((hch.measurable_obs r hr).sub_const h).sub hSφ
  have hlaw : P.map Z = centredGaussian S := ChainExists.map_eq_centredGaussian hZ (hch.noise.gaussian.comp_right fun x : TorusSite N => ((⟨r, hr⟩ : chainLengths R), x))
    (hch.noise.mean_zero r hr) (ChainExists.posSemidef_window hε hε1 hr) fun x y => by
      rw [hch.noise.covariance r hr r hr x y, max_self]
  have hind : IndepFun φ Z P := hch.indep.comp measurable_id (measurable_pi_apply (⟨r, hr⟩ : chainLengths R))
  have hprod := hind.map_prod_eq_prod_map_map hφ.aemeasurable hZ.aemeasurable
  rw [hch.field_law, hlaw] at hprod
  have hm : Measurable fun p : TorusField N × TorusField N => (p.1, h + S *ᵥ p.1 + p.2) := by
    refine measurable_fst.prodMk (Measurable.add (Measurable.const_add ?_ h) measurable_snd)
    have hy (y : TorusSite N) : Measurable fun p : TorusField N × TorusField N => p.1 y := (measurable_pi_apply y).comp measurable_fst
    exact Measurable.of_eval fun x => Finset.measurable_fun_sum _ fun y _ => (hy y).const_mul (S x y)
  rw [torusObsPairLaw, ← hprod, Measure.map_map hm (hφ.prodMk hZ)]
  congr 1
  funext ω
  simp only [Function.comp_apply, hZe]
  congr 1
  abel

end Phi44Eps.Proofs
