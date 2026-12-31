module

public import Phi44Eps.Proofs.S17.Junction.Derivative
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S16.Variance.Gradient

/-!
# The derivative of the remainder is linear in `u`

Paper `paper/phi44eps.tex`, lines 7418–7428: `F' = ∑ F'_𝖰`, so `∂F'_s = ∑ ∂(F'_𝖰)_s`. The function `b` depends linearly on `u`, and `Y_b` on `b` up to a null set. The means `E_{s,h'}` do not see null sets of the
law `E_{R,h}`, because all laws of `η` have the same null sets.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Junction

variable {M : ObsModel}

/-- `b = K_{r'}^{1/2} b̂` for the function `u` (line 7397). -/
@[expose] noncomputable def wave (M : ObsModel) (J : JunctionConstants) (T κ : ℝ) (u : M.Fld) : M.Fld := M.smooth (M.midLength J T κ) *ᵥ M.cellWave J T κ u

theorem wave_linear (J : JunctionConstants) (T κ : ℝ) (c c' : ℝ) (u u' : M.Fld) : wave M J T κ (c • u + c' • u') = c • wave M J T κ u + c' • wave M J T κ u' := by
  simp only [wave, ObsModel.cellWave, Matrix.mulVec_add, Matrix.mulVec_smul]

private theorem cov_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y Z : Ω → ℝ} (h : Y =ᵐ[μ] Z) : cov[X, Y; μ] = cov[X, Z; μ] := by
  simp only [covariance, integral_congr_ae h]
  exact integral_congr_ae (h.mono fun ω hω => by simp only [hω])

/-- `∂E_{s,q}[Y_b]` is linear in `b`. -/
theorem meanGrad_fast_linear (hM : M.IsAdmissible) {R s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ R) (h q : M.Fld) {κ : ℝ} (hκ : 0 < κ) (c c' : ℝ) (b b' : M.Fld) :
    M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ (c • b + c' • b')) q =
      c • M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) q + c' • M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b') q := by
  have hb := MeanDeriv.isBase_ofReal hM (hs.trans_le hsR) h
  have hq := MeanDeriv.isBase_ofReal hM hs q
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal s) q
  have hPR := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  have hY (v : M.Fld) := fast_memLp hM hs hsR h q hκ v
  have hη (x : TorusSite M.N) : MemLp (fun η : M.Fld => η x) 2 (M.etaLaw (.ofReal s) q) :=
    (memLp_map_measure_iff (μ := M.fieldEtaLaw (.ofReal s) q) (f := Prod.snd) (measurable_pi_apply x).aestronglyMeasurable measurable_snd.aemeasurable).2 (MeanDeriv.memLp_snd hM hq x)
  have hc : ∀ᵐ η ∂M.etaLaw (.ofReal R) h, M.fast (.ofReal R) h κ (c • b + c' • b') η = c * M.fast (.ofReal R) h κ b η + c' * M.fast (.ofReal R) h κ b' η := by
    filter_upwards [((responseBilinear M hM _ h hb κ hκ).2.2 b b' c c')] with η h1
    have i (v : M.Fld) : Integrable (M.obs v) (M.etaLaw (.ofReal R) h) := (ObsForm.memLp_obs hM hb v).integrable one_le_two
    have e (η : M.Fld) : M.obs (c • b + c' • b') η = c * M.obs b η + c' * M.obs b' η := by
      simp only [ObsModel.obs, add_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    have e2 : M.centred (.ofReal R) h (c • b + c' • b') η = c * M.centred (.ofReal R) h b η + c' * M.centred (.ofReal R) h b' η := by
      simp only [ObsModel.centred, e]
      rw [integral_add ((i b).const_mul c) ((i b').const_mul c'), integral_const_mul, integral_const_mul]
      ring
    rw [ObsModel.fast, h1.1, e2, ObsModel.fast, ObsModel.fast]
    ring
  have hc' := (ObsResponse.etaLaw_ac hM hq hb).ae_le hc
  have hd := (meanDerivative M hM s q hs).2.1
  rw [(hd _ (hY _)).2.1, (hd _ (hY b)).2.1, (hd _ (hY b')).2.1, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  congr 1
  funext x
  have e3 : cov[fun η => η x, M.fast (.ofReal R) h κ (c • b + c' • b'); M.etaLaw (.ofReal s) q] =
      cov[fun η => η x, (fun η => c * M.fast (.ofReal R) h κ b η) + fun η => c' * M.fast (.ofReal R) h κ b' η; M.etaLaw (.ofReal s) q] :=
    cov_congr hc'
  rw [e3, covariance_add_right (hη x) ((hY b).const_mul c) ((hY b').const_mul c'), covariance_const_mul_right, covariance_const_mul_right]
  rfl

/-- The function `K_s^{1/2} ∂F'_s(q)`, linear in `u`. -/
theorem exists_linear (hM : M.IsAdmissible) (J : JunctionConstants) (T : ℝ) {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ M.farLength J T κ) (h q : M.Fld) :
    ∃ L : M.Fld →ₗ[ℝ] M.Fld, ∀ u, L u = M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q := by
  have e (u : M.Fld) := (cellDerivative hM J T hκ hs hsR h u).2 q
  have key (c c' : ℝ) (u u' : M.Fld) : M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h (c • u + c' • u')) q =
      c • (M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q) + c' • (M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u') q) := by
    have h1 := wave_linear (M := M) J T κ c c' u u'
    unfold wave at h1
    rw [e, e, e, h1, meanGrad_fast_linear hM hs hsR h q hκ]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    module
  refine ⟨⟨⟨fun u => M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q, fun u u' => ?_⟩, fun c u => ?_⟩, fun u => rfl⟩
  · simpa using key 1 1 u u'
  · simpa using key c 0 u 0

/-- The derivative of the mean of `⟨K_R^{1/2}u, φ⟩ - ℓ^{-α} Y_b`, a function of `(φ,η)`, is that of the remainder. -/
theorem meanGradPair_eq (hM : M.IsAdmissible) (J : JunctionConstants) (T : ℝ) {κ : ℝ} (hκ : 0 < κ) {s : ℝ} (hs : M.s₀ < s) (hsR : s ≤ M.farLength J T κ) (h u q : M.Fld) :
    M.meanGradPair (.ofReal s) (fun p => (M.smooth (M.farLength J T κ) *ᵥ u) ⬝ᵥ p.1 -
      M.length (.ofReal T) κ ^ (-M.α) * M.fast (.ofReal (M.farLength J T κ)) h κ (wave M J T κ u) p.2) q = M.meanGrad (.ofReal s) (M.cellRemainder J T κ h u) q := by
  set R := M.farLength J T κ
  set a := M.smooth R *ᵥ u
  set c := M.length (.ofReal T) κ ^ (-M.α)
  set Y := M.fast (.ofReal R) h κ (wave M J T κ u) with hYdef
  have hq := MeanDeriv.isBase_ofReal hM hs q
  have hP := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal s) q
  have hY : MemLp Y 2 (M.etaLaw (.ofReal s) q) := fast_memLp hM hs hsR h q hκ _
  have hφ (x : TorusSite M.N) := MeanDeriv.memLp_fst hM (.ofReal s) q x
  have hA : MemLp (fun p : M.Fld × M.Fld => a ⬝ᵥ p.1) 2 (M.fieldEtaLaw (.ofReal s) q) := memLp_finsetSum _ fun x _ => (hφ x).const_mul (a x)
  have hB : MemLp (fun p : M.Fld × M.Fld => c * Y p.2) 2 (M.fieldEtaLaw (.ofReal s) q) := (MeanDeriv.memLp_comp_snd hY).const_mul c
  have hd := meanDerivative M hM s q hs
  have h0 (x : TorusSite M.N) : MemLp (fun φ : M.Fld => φ x) 2 (M.spinLaw (.ofReal s) q) := by
    rw [← MeanDeriv.map_fst_fieldEtaLaw hM]
    exact (memLp_map_measure_iff (continuous_apply x).aestronglyMeasurable measurable_fst.aemeasurable).2 (hφ x)
  have h1 : MemLp (fun φ : M.Fld => a ⬝ᵥ φ) 2 (M.spinLaw (.ofReal s) q) := memLp_finsetSum _ fun x _ => (h0 x).const_mul (a x)
  have e1 : M.meanGradPair (.ofReal s) (fun p => a ⬝ᵥ p.1) q = M.covAt (.ofReal s) q *ᵥ a := by
    funext x
    have hP' := MeanDeriv.isProbabilityMeasure_spinLaw hM (.ofReal s) q
    rw [hd.2.2 (fun φ => a ⬝ᵥ φ) h1 x]
    simp only [dotProduct, Matrix.mulVec]
    rw [covariance_fun_sum_right (X := fun y φ => a y * φ y) (fun y => (h0 y).const_mul (a y)) (h0 x)]
    exact Finset.sum_congr rfl fun y _ => by rw [covariance_const_mul_right, mul_comm]; rfl
  have e2 : M.meanGradPair (.ofReal s) (fun p => c * Y p.2) q = c • M.meanGrad (.ofReal s) Y q := by
    rw [(hd.1 _ hB).2, ← (hd.2.1 Y hY).2.2.1, (hd.1 _ (MeanDeriv.memLp_comp_snd hY)).2, ← Matrix.mulVec_smul]
    congr 1
    funext x
    exact covariance_const_mul_right c
  have e3 : M.meanGradPair (.ofReal s) (fun p => a ⬝ᵥ p.1 - c * Y p.2) q =
      M.meanGradPair (.ofReal s) (fun p => a ⬝ᵥ p.1) q - M.meanGradPair (.ofReal s) (fun p => c * Y p.2) q := by
    have h2 := (hd.1 _ (hA.sub hB)).2
    refine h2.trans ?_
    rw [(hd.1 _ hA).2, (hd.1 _ hB).2, ← Matrix.mulVec_sub]
    congr 1
    funext x
    exact covariance_sub_right (MeanDeriv.memLp_snd hM hq x) hA hB
  rw [e3, e1, e2, (cellDerivative hM J T hκ hs hsR h u).2 q]
  rfl

end Phi44Eps.Proofs.Junction
