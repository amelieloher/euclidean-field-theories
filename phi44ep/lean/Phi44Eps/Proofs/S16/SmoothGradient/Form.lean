module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Variance.Mixture

/-!
# The gradient of a mean is bounded by the variance

Paper `paper/phi44eps.tex`, lines 6230–6237. The covariance matrix of `η` is `A + A G_s(h) A` with `A = θΣ_s`, and `∂E_{s,h}[F] = A⁻¹ cov(η,F)`. So the Cauchy–Schwarz inequality gives
`⟨v, ∂E_{s,h}[F]⟩² ≤ ⟨v, (A⁻¹ + G_s(h)) v⟩ Var_{s,h}(F)` (`sq_meanGradPair_le`). Also: the variance of a linear observable as a quadratic form.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.SmoothGrad

/-- The variance of a linear combination. -/
private theorem variance_linear {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : X → Ω → ℝ} (hY : ∀ x, MemLp (Y x) 2 μ)
    {S : Matrix X X ℝ} (hS : ∀ x y, cov[Y x, Y y; μ] = S x y) (a : X → ℝ) : Var[fun ω => ∑ x, a x * Y x ω; μ] = a ⬝ᵥ (S *ᵥ a) := by
  have h1 (x : X) : MemLp (fun ω => a x * Y x ω) 2 μ := (hY x).const_mul _
  rw [← covariance_self (memLp_finsetSum _ fun x _ => h1 x).aestronglyMeasurable.aemeasurable, covariance_fun_sum_fun_sum h1 h1]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hS, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- `0 ≤ G_s(h) ≤ G_s` entry by entry. -/
theorem covAt_bounds (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (h : M.Fld) (x y : TorusSite M.N) :
    0 ≤ M.covAt (.ofReal s) h x y ∧ M.covAt (.ofReal s) h x y ≤ M.cov (.ofReal s) x y := by
  have e (k : M.Fld) : M.covAt (.ofReal s) k = fieldCov (torusCutLaw M.N M.ε M.g M.lam s k) := by rw [ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hs]
  rw [ObsModel.cov, e, e]
  exact SourceTangent.fieldCov_bounds hM.ε_nonneg hM.ε_le hM.param hs h x y

/-- The variance of `X_b` is a quadratic form (e.obs.Xi, line 6035). -/
theorem variance_obs (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) :
    Var[M.obs b; M.etaLaw R h] = b ⬝ᵥ ((M.θ⁻¹ • M.mobility R + M.mobility R * M.covAt R h * M.mobility R) *ᵥ b) := by
  obtain ⟨h1, h2⟩ := obsCovariance M hM R h hb
  have hμ : IsProbabilityMeasure (M.etaLaw R h) := ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 M.s₀ R h
  rw [← variance_linear (fun x => h1 (Pi.single x 1) 2 (by simp)) (fun x y => (h2 x y).1) b]
  congr 1
  funext η
  simp only [ObsModel.obs, single_one_dotProduct]
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **The gradient of a mean is bounded by the variance** (line 6234). -/
theorem sq_meanGradPair_le (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) (h : M.Fld) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw (.ofReal s) h)) (v : M.Fld) :
    (v ⬝ᵥ M.meanGradPair (.ofReal s) F h) ^ 2 ≤ (v ⬝ᵥ (((M.θ • M.mobility (.ofReal s))⁻¹ + M.covAt (.ofReal s) h) *ᵥ v)) * Var[F; M.fieldEtaLaw (.ofReal s) h] := by
  have hb := MeanDeriv.isBase_ofReal hM hs h
  have hA := MeanDeriv.posDef_mobility hM hb
  have hμ : IsProbabilityMeasure (M.fieldEtaLaw (.ofReal s) h) := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM _ h
  have hY (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => p.2 x) 2 (M.fieldEtaLaw (.ofReal s) h) := MeanDeriv.memLp_snd hM hb x
  have hu := ObsLaws.isUnit_det hA
  have hW : M.window M.s₀ (.ofReal s) = M.θ • M.mobility (.ofReal s) := (M.θ_smul_mobility (ObsLaws.θ_pos hM).ne' _).symm
  have hcov (x y : TorusSite M.N) : cov[fun p => p.2 x, fun p => p.2 y; M.fieldEtaLaw (.ofReal s) h] =
      (M.θ • M.mobility (.ofReal s) + M.θ • M.mobility (.ofReal s) * M.covAt (.ofReal s) h * (M.θ • M.mobility (.ofReal s))) x y := by
    have h1 := covariance_map_fun (μ := M.fieldEtaLaw (.ofReal s) h) (Z := Prod.snd) (X := fun η : M.Fld => η x) (Y := fun η : M.Fld => η y)
      (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable measurable_snd.aemeasurable
    refine h1.symm.trans ((ObsLaws.cov_obsLaw hM.param.1 (ObsLaws.posSemidef_window hM.ε_nonneg hM.ε_le hM.s₀_pos hb.lt.le) h x y).trans ?_)
    rw [← hW]
    rfl
  rw [((meanDerivative M hM s h hs).1 F hF).2]
  set A := M.θ • M.mobility (.ofReal s) with hAdef
  set G := M.covAt (.ofReal s) h
  have hAt : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hAt' : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAt]
  set a := A⁻¹ *ᵥ v with ha
  have hAa : A *ᵥ a = v := by rw [ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have e1 : v ⬝ᵥ (A⁻¹ *ᵥ fun x => cov[fun p => p.2 x, F; M.fieldEtaLaw (.ofReal s) h]) = cov[fun p => ∑ x, a x * p.2 x, F; M.fieldEtaLaw (.ofReal s) h] := by
    rw [covariance_fun_sum_left (fun x => (hY x).const_mul (a x)) hF, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt', ← ha]
    simp only [covariance_const_mul_left, dotProduct]
  have e2 : a ⬝ᵥ ((A + A * G * A) *ᵥ a) = v ⬝ᵥ ((A⁻¹ + G) *ᵥ v) := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hAa, dotProduct_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a A, ← Matrix.mulVec_transpose, hAt, hAa, Matrix.add_mulVec,
      dotProduct_add, ← ha, dotProduct_comm a v]
  rw [e1, ← e2, ← variance_linear hY hcov a]
  exact ObsVariance.sq_covariance_le (memLp_finsetSum _ fun x _ => (hY x).const_mul (a x)) hF

end Phi44Eps.Proofs.SmoothGrad
