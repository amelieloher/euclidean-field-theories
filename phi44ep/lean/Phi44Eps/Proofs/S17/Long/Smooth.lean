module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Noise.Mean
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window

/-!
# The comparison function `f_s` is smooth

Paper `paper/phi44eps.tex`, lines 7294–7302 and 7318. `fmn M Y A R h b s` is `h' ↦ E_{s,h'}[Y] - A ⟨b, h' - h - D_{s,R} m_s(h')⟩`; with `Y = Y_b` and `A = ℓ^α` it is the paper's `f_s`. If `Y` has a fourth moment
under `E_{R,h}`, then `f_s` is differentiable for `s₀ < s ≤ R` (`differentiable_fmn`), of class `C¹` for `s < R` (`contDiff_fmn`), and its gradient is e.junc.df (`spinGradient_fmn`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongLengths

/-- `h' ↦ E_{s,h'}[Y] - A ⟨b, h' - h - D_{s,R} m_s(h')⟩`. -/
@[expose] noncomputable def fmn (M : ObsModel) (Y : M.Fld → ℝ) (A R : ℝ) (h b : M.Fld) (s : ℝ) (k : M.Fld) : ℝ :=
  (∫ η, Y η ∂M.etaLaw (.ofReal s) k) - A * (b ⬝ᵥ (k - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) k))

/-- `f_s` is the function `fmn` for `Y = Y_b` and `A = ℓ^α`. -/
theorem fastMinusNoise_eq (M : ObsModel) (T R : ℝ) (h : M.Fld) (κ s : ℝ) (b : M.Fld) :
    M.fastMinusNoise T R h κ s b = fmn M (M.fast (.ofReal R) h κ b) (M.length (.ofReal T) κ ^ M.α) R h b s := rfl

variable {M : ObsModel}

theorem window_symm (hM : M.IsAdmissible) {s : ℝ} {R : ℝ≥0∞} (hs : 0 < s) (hR : .ofReal s ≤ R) : (M.window s R)ᵀ = M.window s R := by
  have h := (ObsLaws.posSemidef_window (N := M.N) hM.ε_nonneg hM.ε_le hs hR).isHermitian.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- A function in `L⁴` is square integrable for a law with an exponential density. -/
private theorem memLp_tilted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f F : Ω → ℝ} (hf : Measurable f) (h2 : Integrable (fun x => Real.exp (2 * f x)) μ) (hF : MemLp F 4 μ) :
    MemLp F 2 (μ.tilted f) := by
  refine (memLp_two_iff_integrable_sq (hF.aestronglyMeasurable.mono_ac (tilted_absolutelyContinuous _ _))).2 ?_
  have h1 : MemLp (fun x => Real.exp (f x)) 2 μ := (memLp_two_iff_integrable_sq hf.exp.aestronglyMeasurable).2 (h2.congr (.of_forall fun x => by
    simp only [sq, ← Real.exp_add]
    ring_nf))
  have h3 : MemLp (fun x => F x ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hF.aestronglyMeasurable.pow 2)).2 ?_
    have h4 := hF.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    refine h4.congr (.of_forall fun x => ?_)
    change |F x| ^ 4 = (F x ^ 2) ^ 2
    rw [(show Even 4 by decide).pow_abs, ← pow_mul]
  by_cases hi : Integrable (fun x => Real.exp (f x)) μ
  · exact (integrable_tilted_iff hi _).2 (h1.integrable_mul h3)
  · rw [tilted_of_not_integrable hi]
    exact integrable_zero_measure

/-- **All laws `E_{s,h'}`.** A function in `L⁴(R,h)` lies in `L²(s,h')` for every `h'` and `s₀ < s ≤ R` (line 7318). -/
theorem memLp_two (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s ≤ R) {h : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 4 (M.etaLaw (.ofReal R) h)) (k : M.Fld) :
    MemLp Y 2 (M.etaLaw (.ofReal s) k) := by
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM (.ofReal R) h
  rcases hsR.lt_or_eq with hlt | rfl
  · exact NoiseLayer.memLp_of_finer hM hs hlt (hY.mono_exponent (by norm_num)) k
  have hb (q : M.Fld) : M.IsBase (.ofReal s) q := MeanDeriv.isBase_ofReal hM hs q
  have hP' := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal s) h
  have h1 (q : M.Fld) := MeanDeriv.fieldEtaLaw_add hM (hb h) (hb (h + q))
  have h2 := h1 (k - h)
  rw [add_sub_cancel] at h2
  have h3 : Integrable (fun p : M.Fld × M.Fld => Real.exp (2 * (((M.θ • M.mobility (.ofReal s))⁻¹ *ᵥ (k - h)) ⬝ᵥ p.2))) (M.fieldEtaLaw (.ofReal s) h) := by
    by_contra hn
    have h4 := h1 ((2 : ℝ) • (k - h))
    rw [tilted_of_not_integrable (by simpa only [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul] using hn)] at h4
    have h5 := MeanDeriv.isProbabilityMeasure_fieldEtaLaw hM (.ofReal s) (h + (2 : ℝ) • (k - h))
    rw [h4] at h5
    exact h5.ne_zero _ rfl
  have h6 : MemLp (fun p : M.Fld × M.Fld => Y p.2) 4 (M.fieldEtaLaw (.ofReal s) h) := by
    rw [← MeanDeriv.map_snd_fieldEtaLaw] at hY
    exact hY.comp_of_map measurable_snd.aemeasurable
  have h7 := memLp_tilted (by fun_prop) h3 h6
  rw [← h2] at h7
  rw [← MeanDeriv.map_snd_fieldEtaLaw] at hY ⊢
  have h8 : (M.fieldEtaLaw (.ofReal s) k).map Prod.snd ≪ (M.fieldEtaLaw (.ofReal s) h).map Prod.snd := by
    rw [h2]
    exact (tilted_absolutelyContinuous _ _).map measurable_snd
  exact (memLp_map_measure_iff (hY.aestronglyMeasurable.mono_ac h8) measurable_snd.aemeasurable).2 h7

/-! ### The mean of the spins -/

/-- The derivative of `m_s` is the covariance matrix `G_s(h')` (line 7300). -/
theorem mean_deriv (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) (k : M.Fld) (y : TorusSite M.N) :
    DifferentiableAt ℝ (fun q => M.mean (.ofReal s) q y) k ∧ ∀ x, spinGradient (fun q => M.mean (.ofReal s) q y) k x = M.covAt (.ofReal s) k x y := by
  have h1 (q : M.Fld) : MemLp (fun φ : M.Fld => φ y) 2 (M.spinLaw (.ofReal s) q) := NaturalSize.integrable_spin hM _ q y
  have e : (fun q => ∫ p, p.1 y ∂M.fieldEtaLaw (.ofReal s) q) = fun q => M.mean (.ofReal s) q y := funext fun q => by
    have h2 := (h1 q).aestronglyMeasurable
    rw [← MeanDeriv.map_fst_fieldEtaLaw hM] at h2
    rw [ObsModel.mean, fieldMean, ← MeanDeriv.map_fst_fieldEtaLaw hM, integral_map measurable_fst.aemeasurable h2]
  obtain ⟨a1, -, a3⟩ := meanDerivative M hM s k hs
  have h3 := (a1 (fun p => p.1 y) (MeanDeriv.memLp_fst hM _ k y)).1
  rw [e] at h3
  refine ⟨h3, fun x => ?_⟩
  have h4 := a3 (fun φ => φ y) (h1 k) x
  rw [ObsModel.meanGradPair, e] at h4
  exact h4

/-- The mean of the spins is of class `C¹` in the observation. -/
theorem contDiff_mean (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) : ContDiff ℝ 1 fun q => M.mean (.ofReal s) q := by
  have hs0 := hM.s₀_pos.trans hs
  have hb (q : M.Fld) : M.IsBase (.ofReal s) q := MeanDeriv.isBase_ofReal hM hs q
  have h1 : ContDiff ℝ 1 fun q : M.Fld => fieldMean (M.etaLaw (.ofReal s) q) := contDiff_pi.2 fun x =>
    NoiseLayer.contDiff_mean hM hs (F := fun η => η x) (fun q => NoiseLayer.memLp_eta hM (hb q) (by simp) x) fun q y =>
      NoiseLayer.memLp_eta_mul hM (hb q) (NoiseLayer.memLp_eta hM (hb q) (by simp) x) y
  have hD : IsUnit (M.window M.s₀ (.ofReal s)).det := ObsLaws.isUnit_det
    (ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos ((ENNReal.ofReal_lt_ofReal_iff hs0).2 hs))
  have e : (fun q => M.mean (.ofReal s) q) = fun q : M.Fld => (M.window M.s₀ (.ofReal s))⁻¹ *ᵥ (fieldMean (M.etaLaw (.ofReal s) q) - q) := funext fun q => by
    rw [ObsModel.etaLaw, (NaturalSize.obs_mean hM M.s₀ (.ofReal s) q).2, add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec]
  rw [e]
  exact ((Matrix.mulVecLin (M.window M.s₀ (.ofReal s))⁻¹).toContinuousLinearMap.contDiff).comp (h1.sub contDiff_id)

/-! ### The function `f_s` -/

section Fmn

variable (hM : M.IsAdmissible) {s R : ℝ} (hs : M.s₀ < s) (hsR : s ≤ R) {h : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 4 (M.etaLaw (.ofReal R) h)) (A : ℝ) (b : M.Fld)

/-- `⟨b, h' - h - D m⟩` as a function of `h'` and `m`. -/
private theorem hasFDerivAt_linear (D : M.Mat) (h b k : M.Fld) {m : M.Fld → M.Fld} {G : M.Mat} (hm : ∀ y, DifferentiableAt ℝ (fun q => m q y) k ∧ ∀ x, spinGradient (fun q => m q y) k x = G x y)
    (hD : Dᵀ = D) :
    DifferentiableAt ℝ (fun q => b ⬝ᵥ (q - h - D *ᵥ m q)) k ∧ spinGradient (fun q => b ⬝ᵥ (q - h - D *ᵥ m q)) k = b - G *ᵥ (D *ᵥ b) := by
  have e : (fun q => b ⬝ᵥ (q - h - D *ᵥ m q)) = fun q => (∑ y, b y * (q y - h y)) - ∑ y, (D *ᵥ b) y * m q y := funext fun q => by
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD]
    rfl
  have h1 (y : TorusSite M.N) : HasFDerivAt (fun q : M.Fld => b y * (q y - h y)) (b y • (ContinuousLinearMap.proj y : M.Fld →L[ℝ] ℝ)) k :=
    ((ContinuousLinearMap.proj y : M.Fld →L[ℝ] ℝ).hasFDerivAt.sub_const (h y)).const_mul (b y)
  have h2 (y : TorusSite M.N) := (hm y).1.hasFDerivAt.const_mul ((D *ᵥ b) y)
  have h3 := (HasFDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => h1 y).fun_sub (HasFDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) => h2 y)
  rw [e]
  refine ⟨h3.differentiableAt, funext fun x => ?_⟩
  have h4 (y : TorusSite M.N) : fderiv ℝ (fun q => m q y) k (Pi.single x 1) = G x y := (hm y).2 x
  rw [spinGradient, h3.fderiv]
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h4, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Pi.sub_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

include hM hs hsR hY

/-- **e.junc.df** (line 7300): `∂f_s(h') = ∂E_{s,h'}[Y] - A (1 - G_s(h')D_{s,R}) b`. -/
theorem spinGradient_fmn (k : M.Fld) : DifferentiableAt ℝ (fmn M Y A R h b s) k ∧
    spinGradient (fmn M Y A R h b s) k = M.meanGrad (.ofReal s) Y k - A • (b - M.covAt (.ofReal s) k *ᵥ (M.window s (.ofReal R) *ᵥ b)) := by
  have h1 := ((meanDerivative M hM s k hs).2.1 Y (memLp_two hM hs hsR hY k)).1
  have hD := window_symm hM (hM.s₀_pos.trans hs) (ENNReal.ofReal_le_ofReal hsR)
  obtain ⟨h2, h3⟩ := hasFDerivAt_linear (M.window s (.ofReal R)) h b k (m := fun q => M.mean (.ofReal s) q) (fun y => mean_deriv hM hs k y) hD
  have h4 := h1.hasFDerivAt.fun_sub (h2.hasFDerivAt.const_mul A)
  refine ⟨h4.differentiableAt, ?_⟩
  rw [← h3]
  funext x
  have h5 := congrArg (fun L : M.Fld →L[ℝ] ℝ => L (Pi.single x 1)) h4.fderiv
  exact h5

theorem differentiable_fmn : Differentiable ℝ (fmn M Y A R h b s) := fun k => (spinGradient_fmn hM hs hsR hY A b k).1

omit hsR in
theorem contDiff_fmn (hlt : s < R) : ContDiff ℝ 1 (fmn M Y A R h b s) := by
  have hb (q : M.Fld) : M.IsBase (.ofReal s) q := MeanDeriv.isBase_ofReal hM hs q
  have h1 : ContDiff ℝ 1 fun q => ∫ η, Y η ∂M.etaLaw (.ofReal s) q :=
    NoiseLayer.contDiff_mean hM hs (fun q => memLp_two hM hs hlt.le hY q) fun q x => NoiseLayer.memLp_eta_mul hM (hb q) (NoiseLayer.memLp_of_finer hM hs hlt hY q) x
  have h2 := contDiff_mean hM hs
  have h3 : ContDiff ℝ 1 fun q : M.Fld => M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) q := ((Matrix.mulVecLin (M.window s (.ofReal R))).toContinuousLinearMap.contDiff).comp h2
  have h4 : ContDiff ℝ 1 fun q : M.Fld => b ⬝ᵥ (q - h - M.window s (.ofReal R) *ᵥ M.mean (.ofReal s) q) :=
    ContDiff.sum fun x _ => contDiff_const.mul (contDiff_pi.1 ((contDiff_id.sub contDiff_const).sub h3) x)
  exact h1.sub (contDiff_const.mul h4)

end Fmn

end Phi44Eps.Proofs.LongLengths
