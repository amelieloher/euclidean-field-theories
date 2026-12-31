module

public import Phi44Eps.Defs.S16.Response
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.FirstMoment.SpinMean
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws

/-!
# The observable `X_v` and the average `⟨v,φ⟩`

Paper `paper/phi44eps.tex`, e.exist.close (line 7626). Under `E_{R,0}` both variables have mean zero, and the mean square of their difference is
`θ⁻¹⟨v,Σ_R v⟩ + var⟨(1-Σ_R)v,φ⟩` (`integral_sq_centred_sub`). The identity is read off from the covariances of `φ` and `η`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

variable {M : ObsModel} {R : ℝ}

private theorem continuous_dot (v : M.Fld) : Continuous fun φ : M.Fld => v ⬝ᵥ φ := by
  unfold dotProduct
  fun_prop

private theorem continuous_dot_sq (v : M.Fld) : Continuous fun φ : M.Fld => (v ⬝ᵥ φ) ^ 2 := (continuous_dot v).pow 2

private theorem continuous_obs (v : M.Fld) : Continuous (M.obs v) := (continuous_dot v).const_mul M.θ⁻¹

private theorem memLp_spin_pair (hM : M.IsAdmissible) (R : ℝ≥0∞) (h v : M.Fld) : MemLp (fun p : M.Fld × M.Fld => v ⬝ᵥ p.1) 2 (M.fieldEtaLaw R h) :=
  memLp_finsetSum _ fun x _ => (MeanDeriv.memLp_fst hM R h x).const_mul _

private theorem memLp_spin (hM : M.IsAdmissible) (R : ℝ≥0∞) (h v : M.Fld) : MemLp (fun φ : M.Fld => v ⬝ᵥ φ) 2 (M.spinLaw R h) := by
  rw [← MeanDeriv.map_fst_fieldEtaLaw hM]
  exact (memLp_map_measure_iff (continuous_dot v).aestronglyMeasurable measurable_fst.aemeasurable).2 (memLp_spin_pair hM R h v)

/-- `⟨v,φ⟩` has mean zero at the source zero. -/
private theorem integral_spin_zero (hM : M.IsAdmissible) (hR : 0 < R) (v : M.Fld) : ∫ φ, v ⬝ᵥ φ ∂M.spinLaw (.ofReal R) 0 = 0 := by
  have h := integral_map (μ := torusCutLaw M.N M.ε M.g M.lam R 0) (φ := fun φ : M.Fld => -φ) measurable_neg.aemeasurable (f := fun φ : M.Fld => v ⬝ᵥ φ)
    (continuous_dot v).aestronglyMeasurable
  simp only [torusCutLaw, torusLaw, Sources.ferroLaw_map_neg hM.param.1, neg_zero, dotProduct_neg, integral_neg] at h
  rw [ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hR]
  simp only [torusCutLaw, torusLaw]
  linarith only [h]

/-- The variance of `⟨w,φ⟩` as a form. -/
private theorem variance_spin (hM : M.IsAdmissible) (R : ℝ≥0∞) (h w : M.Fld) : Var[fun φ : M.Fld => w ⬝ᵥ φ; M.spinLaw R h] = w ⬝ᵥ (M.covAt R h *ᵥ w) := by
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw hM R h
  have hL (x : TorusSite M.N) : MemLp (fun φ : M.Fld => w x * φ x) 2 (M.spinLaw R h) := by
    have h1 := (memLp_spin hM R h (Pi.single x 1)).const_mul (w x)
    simpa only [single_one_dotProduct] using h1
  rw [← covariance_self (memLp_spin hM R h w).aestronglyMeasurable.aemeasurable]
  simp only [dotProduct]
  rw [covariance_fun_sum_left hL (memLp_finsetSum _ fun x _ => hL x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [covariance_fun_sum_right hL (hL x), Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, ObsModel.covAt, fieldCov]
  ring

/-- `⟨v,φ⟩` as a function of `(φ,η)`: it is square integrable with mean zero, and its square mean is `var⟨v,φ⟩`. -/
theorem spin_pair (hM : M.IsAdmissible) (hR : 0 < R) (v : M.Fld) : MemLp (fun p : M.Fld × M.Fld => v ⬝ᵥ p.1) 2 (M.fieldEtaLaw (.ofReal R) 0) ∧
    ∫ p : M.Fld × M.Fld, (v ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 = Var[fun φ => v ⬝ᵥ φ; torusCutLaw M.N M.ε M.g M.lam R 0] := by
  have hP := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal R) 0
  refine ⟨memLp_spin_pair hM _ 0 v, ?_⟩
  have h1 := memLp_spin hM (.ofReal R) 0 v
  have h2 : ∫ p : M.Fld × M.Fld, (v ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 = ∫ φ, (v ⬝ᵥ φ) ^ 2 ∂M.spinLaw (.ofReal R) 0 := by
    rw [← MeanDeriv.map_fst_fieldEtaLaw hM, integral_map measurable_fst.aemeasurable (continuous_dot_sq v).aestronglyMeasurable]
  have h3 := variance_eq_sub h1
  rw [integral_spin_zero hM hR] at h3
  rw [h2]
  rw [ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hR] at h3 ⊢
  rw [h3]
  simp

/-- **The distance of `X_v` and `⟨v,φ⟩`** (e.exist.close, line 7626). -/
theorem integral_sq_centred_sub (hM : M.IsAdmissible) (hR : M.s₀ < R) (v : M.Fld) :
    ∫ p : M.Fld × M.Fld, (M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1) ^ 2 ∂M.fieldEtaLaw (.ofReal R) 0 =
      M.θ⁻¹ * (v ⬝ᵥ (M.mobility (.ofReal R) *ᵥ v)) + Var[fun φ : M.Fld => (v - M.mobility (.ofReal R) *ᵥ v) ⬝ᵥ φ; M.spinLaw (.ofReal R) 0] := by
  have hR0 := hM.s₀_pos.trans hR
  have hb := MeanDeriv.isBase_ofReal hM hR (0 : M.Fld)
  have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal R) 0
  have hP' := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) 0
  have hX := ObsForm.memLp_obs hM hb v
  have hX' := MeanDeriv.memLp_comp_snd hX
  obtain ⟨hB, eB⟩ := spin_pair hM hR0 v
  have e0 : ∀ p : M.Fld × M.Fld, M.centred (.ofReal R) 0 v p.2 - v ⬝ᵥ p.1 = (M.obs v p.2 - v ⬝ᵥ p.1) - ∫ q : M.Fld × M.Fld, (M.obs v q.2 - v ⬝ᵥ q.1) ∂M.fieldEtaLaw (.ofReal R) 0 := by
    intro p
    have a1 : ∫ q : M.Fld × M.Fld, v ⬝ᵥ q.1 ∂M.fieldEtaLaw (.ofReal R) 0 = 0 := by
      rw [← integral_spin_zero hM hR0 v, ← MeanDeriv.map_fst_fieldEtaLaw hM, integral_map measurable_fst.aemeasurable (continuous_dot v).aestronglyMeasurable]
    have a2 : ∫ q : M.Fld × M.Fld, M.obs v q.2 ∂M.fieldEtaLaw (.ofReal R) 0 = ∫ η, M.obs v η ∂M.etaLaw (.ofReal R) 0 := by
      rw [← MeanDeriv.map_snd_fieldEtaLaw, integral_map measurable_snd.aemeasurable (continuous_obs v).aestronglyMeasurable]
    rw [integral_sub (hX'.integrable one_le_two) (hB.integrable one_le_two), a1, a2, ObsModel.centred]
    ring
  have hd : MemLp (fun p : M.Fld × M.Fld => M.obs v p.2 - v ⬝ᵥ p.1) 2 (M.fieldEtaLaw (.ofReal R) 0) := hX'.sub hB
  rw [integral_congr_ae (.of_forall fun p => congrArg (· ^ 2) (e0 p)), ← variance_eq_integral hd.aestronglyMeasurable.aemeasurable]
  have c1 : Var[fun p : M.Fld × M.Fld => M.obs v p.2; M.fieldEtaLaw (.ofReal R) 0] = v ⬝ᵥ ((M.θ⁻¹ • M.mobility (.ofReal R) + M.mobility (.ofReal R) * M.covAt (.ofReal R) 0 * M.mobility (.ofReal R)) *ᵥ v) := by
    have a1 : Var[fun p : M.Fld × M.Fld => M.obs v p.2; M.fieldEtaLaw (.ofReal R) 0] = Var[M.obs v; M.etaLaw (.ofReal R) 0] :=
      (variance_map (μ := M.fieldEtaLaw (.ofReal R) 0) (Y := Prod.snd) hX.aestronglyMeasurable.aemeasurable measurable_snd.aemeasurable).symm
    have a2 : M.obs v = fun η => ∑ x, v x * M.obs (Pi.single x 1) η := funext fun η => by
      simp only [ObsModel.obs, single_one_dotProduct]
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [a1, ← covariance_self hX.aestronglyMeasurable.aemeasurable]
    conv_lhs => enter [1]; rw [a2]
    rw [covariance_fun_sum_left (fun x => (ObsForm.memLp_obs hM hb (Pi.single x 1)).const_mul (v x)) hX]
    exact Finset.sum_congr rfl fun x _ => by rw [covariance_const_mul_left, FirstMoment.covariance_obs hM hb v x]
  have c2 : cov[fun p : M.Fld × M.Fld => M.obs v p.2, fun p => v ⬝ᵥ p.1; M.fieldEtaLaw (.ofReal R) 0] = v ⬝ᵥ ((M.covAt (.ofReal R) 0 * M.mobility (.ofReal R)) *ᵥ v) := by
    rw [covariance_comm]
    simp only [dotProduct]
    rw [covariance_fun_sum_left (fun x => (MeanDeriv.memLp_fst hM _ 0 x).const_mul (v x)) hX']
    exact Finset.sum_congr rfl fun x _ => by
      rw [covariance_const_mul_left]
      rw [FirstMoment.covariance_spinMean hM hb x hX, FirstMoment.covariance_spinMean_obs hM hb v x]
  have c3 : Var[fun p : M.Fld × M.Fld => v ⬝ᵥ p.1; M.fieldEtaLaw (.ofReal R) 0] = v ⬝ᵥ (M.covAt (.ofReal R) 0 *ᵥ v) := by
    rw [← variance_spin hM, ← MeanDeriv.map_fst_fieldEtaLaw hM]
    exact (variance_map (μ := M.fieldEtaLaw (.ofReal R) 0) (Y := Prod.fst) (X := fun φ : M.Fld => v ⬝ᵥ φ) (continuous_dot v).measurable.aemeasurable measurable_fst.aemeasurable).symm
  have hv : Var[fun p : M.Fld × M.Fld => M.obs v p.2 - v ⬝ᵥ p.1; M.fieldEtaLaw (.ofReal R) 0] = _ := variance_fun_sub hX' hB
  rw [hv, c1, c2, c3, variance_spin hM]
  have hs : (M.mobility (.ofReal R))ᵀ = M.mobility (.ofReal R) := by simpa using (ObsForm.mobility_posDef hM hb).isHermitian.eq
  have hG : (M.covAt (.ofReal R) 0)ᵀ = M.covAt (.ofReal R) 0 := by
    ext x y
    exact covariance_comm _ _
  have hc (A B : M.Mat) (hA : Aᵀ = A) (hB : Bᵀ = B) (a b : M.Fld) : a ⬝ᵥ ((A * B) *ᵥ b) = b ⬝ᵥ ((B * A) *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul, hA, hB, dotProduct_comm]
  have e1 (a b : M.Fld) : (M.mobility (.ofReal R) *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M.mobility (.ofReal R) *ᵥ b) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  have e2 := hc _ _ hs hG v v
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, e1, Matrix.mulVec_mulVec, Matrix.mul_assoc] at e2 ⊢
  rw [e2]
  ring

end Phi44Eps.Proofs.BlockCostProof
