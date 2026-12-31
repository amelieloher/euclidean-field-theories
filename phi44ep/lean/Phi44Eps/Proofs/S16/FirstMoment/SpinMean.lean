module

public import Phi44Eps.Statements.S16.Identity
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OrderedCoupling.Coupling
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S16.Coupling.Mean
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Stationary.Coupled

/-!
# The mean of the spins given `η`

Paper `paper/phi44eps.tex`, line 6630: "The function `m_{s₀}(η) = E[φ | η]` is increasing". It is `spinMean M x η` at the site `x`. It is square integrable, and the covariance of `φ(x)` with a function of `η` is that
of `m_{s₀}(η)(x)` (`covariance_spinMean`), for every base. For the linear observables this covariance is `(G_R(h) Σ_R b)(x)` (`covariance_spinMean_obs`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FirstMoment

open ObsForm

/-- `m_{s₀}(η)(x)`, the mean of the spin at `x` under `E_{s₀,η}`. -/
@[expose] noncomputable def spinMean (M : ObsModel) (x : TorusSite M.N) (η : M.Fld) : ℝ := ∫ φ, φ x ∂torusCutLaw M.N M.ε M.g M.lam M.s₀ η

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- The mean of the spins increases with the field. -/
private theorem fieldMean_le {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {h h' : X → ℝ} (hh : h ≤ h') (x : X) :
    ∫ φ, φ x ∂ferroLaw g b J h ≤ ∫ φ, φ x ∂ferroLaw g b J h' := by
  obtain ⟨F, _, Q, T, hQ, hTm, hTl, hmono⟩ := orderedCoupling X g b J hgb hJ
  have hi (k : X → ℝ) (x : X) : Integrable (fun ω => T k ω x) Q ∧ ∫ ω, T k ω x ∂Q = ∫ φ, φ x ∂ferroLaw g b J k := by
    have hP := isProbabilityMeasure_ferroLaw hgb.1 b J k
    exact StationaryPair.hasLaw_eval (hTl k) ((ObsCoupling.memLp_spin hgb.1 b J k x).integrable one_le_two)
  rw [← (hi h x).2, ← (hi h' x).2]
  exact integral_mono (hi h x).1 (hi h' x).1 fun ω => hmono ω h h' hh x

/-- `m_{s₀}` is increasing. -/
theorem spinMean_mono (hM : M.IsAdmissible) (x : TorusSite M.N) : Monotone (spinMean M x) := fun k k' hk => by
  have hJ : IsFerromagnetic (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε (.ofReal M.s₀))) :=
    ((interactionIncreases M.ε ⟨hM.ε_nonneg, hM.ε_le⟩ M.lam).2.2 M.N).1 _ (ENNReal.ofReal_pos.2 hM.s₀_pos)
  rw [torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hM.s₀_pos.le] at hJ
  exact fieldMean_le hM.param hJ hk x

/-- `m_{s₀}(η)(x)` is square integrable. -/
theorem memLp_spinMean (hM : M.IsAdmissible) (hb : M.IsBase R h) (x : TorusSite M.N) : MemLp (spinMean M x) 2 (M.etaLaw R h) := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := M.N) M.ε hM.param.1 M.lam M.s₀
  have hP := isProbabilityMeasure_etaLaw hM R h
  have e : M.spinLaw R h = Chain.fieldKernel M.N M.ε M.g M.lam M.s₀ ∘ₘ M.etaLaw R h := by
    rw [← MeanDeriv.map_fst_fieldEtaLaw hM, ← Measure.snd_compProd]
    have h1 : (M.fieldEtaLaw R h).map Prod.swap = M.etaLaw R h ⊗ₘ Chain.fieldKernel M.N M.ε M.g M.lam M.s₀ :=
      Chain.pairLaw_swap hM.ε_nonneg hM.ε_le hM.param.1 M.lam ⟨hM.s₀_pos, hb.lt.le⟩ h
    rw [← h1, Measure.snd, Measure.map_map measurable_snd measurable_swap]
    rfl
  have h2 : MemLp (fun φ : M.Fld => φ x) 2 (M.spinLaw R h) := ObsCoupling.memLp_spin hM.param.1 _ _ h x
  exact ObsResponse.memLp_mean (e ▸ h2)

/-- **The covariance of a spin with a function of `η`**: the spin can be replaced by its mean given `η` (line 6630). -/
theorem covariance_spinMean (hM : M.IsAdmissible) (hb : M.IsBase R h) (x : TorusSite M.N) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw R h)) :
    cov[fun p => p.1 x, fun p => F p.2; M.fieldEtaLaw R h] = cov[spinMean M x, F; M.etaLaw R h] := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  have hP' := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM R h
  have h1 := MeanDeriv.memLp_fst hM R h x
  have h2 := MeanDeriv.memLp_comp_snd hF
  rw [covariance_eq_sub h1 h2, covariance_eq_sub (memLp_spinMean hM hb x) hF]
  have e1 : ∫ p, ((fun p : M.Fld × M.Fld => p.1 x) * fun p : M.Fld × M.Fld => F p.2) p ∂M.fieldEtaLaw R h = ∫ η, (spinMean M x * F) η ∂M.etaLaw R h := by
    rw [MeanDeriv.integral_fieldEtaLaw hM hb (h1.integrable_mul h2)]
    exact integral_congr_ae (.of_forall fun η => integral_mul_const (F η) fun φ : M.Fld => φ x)
  have e2 : ∫ p : M.Fld × M.Fld, p.1 x ∂M.fieldEtaLaw R h = ∫ η, spinMean M x η ∂M.etaLaw R h := MeanDeriv.integral_fieldEtaLaw hM hb (h1.integrable one_le_two)
  have e3 : ∫ p : M.Fld × M.Fld, F p.2 ∂M.fieldEtaLaw R h = ∫ η, F η ∂M.etaLaw R h := by
    rw [MeanDeriv.integral_fieldEtaLaw hM hb (h2.integrable one_le_two)]
    have hPs (η : M.Fld) : IsProbabilityMeasure (torusCutLaw M.N M.ε M.g M.lam M.s₀ η) := isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
    exact integral_congr_ae (.of_forall fun η => by simp)
  rw [e1, e2, e3]

/-- `X_b` has the gradient `b`. -/
theorem obs_hasGradient (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) : M.HasGradient R h (M.obs b) fun _ => b := by
  have h1 := (gradientUnique M hM R h hb _ _ _ _ (centred_hasGradient hM hb b) (ObsResponse.hasGradient_const hM hb (∫ η', M.obs b η' ∂M.etaLaw R h))).2.2.2 1 1
  simpa [ObsModel.centred] using h1

/-- `cov_{R,h}(X_y, X_b)` as a matrix (e.obs.Xi, line 6035). -/
theorem covariance_obs (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) (y : TorusSite M.N) :
    cov[M.obs (Pi.single y 1), M.obs b; M.etaLaw R h] = ((M.θ⁻¹ • M.mobility R + M.mobility R * M.covAt R h * M.mobility R) *ᵥ b) y := by
  obtain ⟨h1, h2⟩ := obsCovariance M hM R h hb
  have hμ := isProbabilityMeasure_etaLaw hM R h
  have e : M.obs b = fun η => ∑ z, b z * M.obs (Pi.single z 1) η := by
    funext η
    simp only [ObsModel.obs, single_one_dotProduct]
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h3 (z : TorusSite M.N) : MemLp (M.obs (Pi.single z 1)) 2 (M.etaLaw R h) := h1 _ 2 (by simp)
  rw [e, covariance_fun_sum_right (fun z => (h3 z).const_mul _) (h3 y)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [covariance_const_mul_right, (h2 y z).1, mul_comm]

/-- **The covariance of a spin and a linear observable**: `cov_{R,h}(φ(x), X_b) = (G_R(h) Σ_R b)(x)` (line 6631). -/
theorem covariance_spinMean_obs (hM : M.IsAdmissible) (hb : M.IsBase R h) (b : M.Fld) (x : TorusSite M.N) :
    cov[spinMean M x, M.obs b; M.etaLaw R h] = ((M.covAt R h * M.mobility R) *ᵥ b) x := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  have hF := memLp_obs hM hb b
  have hθ := (θ_pos hM).ne'
  have h1 := MeanDeriv.mulVec_cov_eq hM hb (obs_hasGradient hM hb b) x
  rw [covariance_spinMean hM hb x hF, integral_const, probReal_univ, one_smul] at h1
  have e : (fun y => cov[fun p => p.2 y, fun p => M.obs b p.2; M.fieldEtaLaw R h]) = M.θ • ((M.θ⁻¹ • M.mobility R + M.mobility R * M.covAt R h * M.mobility R) *ᵥ b) := by
    funext y
    have h2 : cov[fun p => p.2 y, fun p => M.obs b p.2; M.fieldEtaLaw R h] = cov[fun η => η y, M.obs b; M.etaLaw R h] :=
      (covariance_map_fun (μ := M.fieldEtaLaw R h) (Z := Prod.snd) (measurable_pi_apply y).aestronglyMeasurable hF.aestronglyMeasurable measurable_snd.aemeasurable).symm
    have h3 : (fun η : M.Fld => η y) = fun η => M.θ * M.obs (Pi.single y 1) η := by
      funext η
      rw [ObsModel.obs, single_one_dotProduct, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul]
    rw [h2, h3, covariance_const_mul_left, covariance_obs hM hb]
    rfl
  have e2 : (M.θ • M.mobility R)⁻¹ * (M.θ • (M.θ⁻¹ • M.mobility R + M.mobility R * M.covAt R h * M.mobility R)) = M.θ⁻¹ • 1 + M.covAt R h * M.mobility R := by
    have hu' : IsUnit (M.θ • M.mobility R).det := (Matrix.isUnit_iff_isUnit_det _).1 (MeanDeriv.posDef_mobility hM hb).isUnit
    have e3 : M.θ • (M.θ⁻¹ • M.mobility R + M.mobility R * M.covAt R h * M.mobility R) = (M.θ • M.mobility R) * (M.θ⁻¹ • 1 + M.covAt R h * M.mobility R) := by
      rw [mul_add, Matrix.mul_smul, mul_one, Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_comm M.θ⁻¹]
    rw [e3, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
  rw [e, ← Matrix.smul_mulVec, Matrix.mulVec_mulVec, e2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  linarith

/-- `0 ≤ G_s(h) ≤ G_s` entry by entry, for a finite length. -/
theorem covAt_bounds (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (h : M.Fld) (x y : TorusSite M.N) :
    0 ≤ M.covAt (.ofReal s) h x y ∧ M.covAt (.ofReal s) h x y ≤ M.cov (.ofReal s) x y := by
  have e (k : M.Fld) : M.covAt (.ofReal s) k = fieldCov (torusCutLaw M.N M.ε M.g M.lam s k) := by rw [ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hs]
  rw [ObsModel.cov, e, e]
  exact SourceTangent.fieldCov_bounds hM.ε_nonneg hM.ε_le hM.param hs h x y

end Phi44Eps.Proofs.FirstMoment
