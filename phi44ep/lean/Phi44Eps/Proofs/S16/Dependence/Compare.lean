module

public import Phi44Eps.Defs.S16.Response
public import Phi44Eps.Proofs.S16.Dependence.Static
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Dependence.Interpolation
import Phi44Eps.Proofs.S16.Dependence.Stationary
import Phi44Eps.Proofs.S16.Dependence.TimeAverage
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart

/-!
# The difference of two smoothed response kernels at one pair of sites

Paper `paper/phi44eps.tex`, lines 6683–6693, in the proof of Lemma 16.12: `|Γ̃_κ^{ρ,h} - Γ̃_κ^{ρ,h'}|(x,y) ≤ C ρ^{α-3} (Θ_x^{1/3} + Θ_y^{1/3})`. At every time the observables of the coupled stationary
diffusions differ in `L¹` by at most `C ρ^{-(3-α)/2} Θ_x`, and their fourth moments are bounded.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs.Dependence

open ObsForm

variable {M : ObsModel}

theorem smooth_nonneg (M : ObsModel) (s : ℝ) (x y : TorusSite M.N) : 0 ≤ M.smooth s x y :=
  Kernels.torusHeatKernel_nonneg M.N (by positivity) (x - y)

private theorem smooth_isSymm (M : ObsModel) (s : ℝ) : (M.smooth s).IsSymm :=
  Matrix.IsSymm.ext fun x y => by
    change torusHeatKernel M.N (s ^ 2 / 2) (y - x) = torusHeatKernel M.N (s ^ 2 / 2) (x - y)
    rw [← neg_sub x y]
    exact (torusFourier M.N).2.2.2.2.2.1 _ _

/-- `K_ρ^{1/2} δ_x`. -/
@[expose] noncomputable def bump (M : ObsModel) (ρ : ℝ) (x : TorusSite M.N) : M.Fld := M.smooth ρ *ᵥ Pi.single x 1

private theorem bump_apply (M : ObsModel) (ρ : ℝ) (x z : TorusSite M.N) : bump M ρ x z = M.smooth ρ x z := by
  rw [bump, Matrix.mulVec_single_one, Matrix.col_apply, (smooth_isSymm M ρ).apply]

/-- `Γ̃_κ^{ρ,h}(x,y) = Γ_κ^{ρ,h}(K_ρ^{1/2} δ_x, K_ρ^{1/2} δ_y)`. -/
theorem smoothResponse_apply (hM : M.IsAdmissible) {ρ : ℝ} {h : M.Fld} (hb : M.IsBase (.ofReal ρ) h) (κ : ℝ) (x y : TorusSite M.N) :
    M.smoothResponse ρ h κ x y = M.response (.ofReal ρ) h κ (bump M ρ x) (bump M ρ y) := by
  have e : M.response (.ofReal ρ) h κ (bump M ρ x) (bump M ρ y) = Pi.single x (1 : ℝ) ⬝ᵥ (M.smoothResponse ρ h κ *ᵥ Pi.single y 1) := by
    rw [response_eq_responseMat hM hb, ObsModel.smoothResponse, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (Pi.single x (1 : ℝ)), ← Matrix.mulVec_transpose,
      (smooth_isSymm M ρ).eq]
    rfl
  rw [e, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]

/-! ### The observables at one time -/

/-- Centring at most doubles the distance in `L¹`. -/
private theorem integral_abs_centred_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {u v : Ω → ℝ} (hu : Integrable u P) (hv : Integrable v P) :
    ∫ ω, |(u ω - ∫ ω', u ω' ∂P) - (v ω - ∫ ω', v ω' ∂P)| ∂P ≤ 2 * ∫ ω, |u ω - v ω| ∂P := by
  have h1 : |∫ ω, u ω ∂P - ∫ ω, v ω ∂P| ≤ ∫ ω, |u ω - v ω| ∂P := by
    rw [← integral_sub hu hv]
    exact abs_integral_le_integral_abs
  have hi := (hu.sub hv).abs
  calc _ ≤ ∫ ω, (|u ω - v ω| + |∫ ω, u ω ∂P - ∫ ω, v ω ∂P|) ∂P := by
        refine integral_mono ((hu.sub (integrable_const _)).sub (hv.sub (integrable_const _))).abs (hi.add (integrable_const _)) fun ω => ?_
        have e : (u ω - ∫ ω', u ω' ∂P) - (v ω - ∫ ω', v ω' ∂P) = (u ω - v ω) - (∫ ω, u ω ∂P - ∫ ω, v ω ∂P) := by ring
        change |(u ω - ∫ ω', u ω' ∂P) - (v ω - ∫ ω', v ω' ∂P)| ≤ _
        rw [e]
        exact abs_sub _ _
    _ = ∫ ω, |u ω - v ω| ∂P + |∫ ω, u ω ∂P - ∫ ω, v ω ∂P| := by
        refine (integral_add hi (integrable_const _)).trans ?_
        rw [integral_const, probReal_univ, one_smul]
        rfl
    _ ≤ _ := by linarith

/-- The distance of the observables `X̃_x` in `L¹`, for two fields with the laws of `(ρ,h)` and `(ρ,h')` (line 6685). -/
private theorem integral_abs_centred_sub_le (hM : M.IsAdmissible) {ρ c₁ C : ℝ} {h h' : M.Fld} (hb : M.IsBase (.ofReal ρ) h) (hb' : M.IsBase (.ofReal ρ) h')
    (hS : ∀ f : M.Fld, 0 ≤ f → ∀ x, (M.smooth ρ *ᵥ ((M.θ⁻¹ • (1 : M.Mat) + M.mobility (.ofReal ρ) * M.cov (.ofReal ρ)) *ᵥ f)) x ≤
      C * ρ ^ (M.α - 3) * ∑ z, decayWeight c₁ ρ (x - z) * f z)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z Z' : Ω → M.Fld} (hZ : Measurable Z) (hZ' : Measurable Z')
    (lZ : P.map Z = M.etaLaw (.ofReal ρ) h) (lZ' : P.map Z' = M.etaLaw (.ofReal ρ) h')
    (hd : ∀ x, Integrable (fun ω => |Z ω x - Z' ω x|) P ∧
      ∫ ω, |Z ω x - Z' ω x| ∂P ≤ ((1 + M.θ • (M.mobility (.ofReal ρ) * M.cov (.ofReal ρ))) *ᵥ absField (h - h')) x) (x : TorusSite M.N) :
    ∫ ω, |M.centred (.ofReal ρ) h (bump M ρ x) (Z ω) - M.centred (.ofReal ρ) h' (bump M ρ x) (Z' ω)| ∂P ≤
      2 * (C * ρ ^ (M.α - 3) * ∑ z, decayWeight c₁ ρ (x - z) * |h z - h' z|) := by
  have hθ := θ_pos hM
  have hP := isProbabilityMeasure_etaLaw hM (.ofReal ρ) h
  have hP' := isProbabilityMeasure_etaLaw hM (.ofReal ρ) h'
  have hobs : Measurable (M.obs (bump M ρ x)) := by
    unfold ObsModel.obs dotProduct
    fun_prop
  have i1 : Integrable (fun ω => M.obs (bump M ρ x) (Z ω)) P := by
    have h1 := (memLp_obs hM hb (bump M ρ x)).integrable one_le_two
    rw [← lZ] at h1
    exact h1.comp_measurable hZ
  have i2 : Integrable (fun ω => M.obs (bump M ρ x) (Z' ω)) P := by
    have h1 := (memLp_obs hM hb' (bump M ρ x)).integrable one_le_two
    rw [← lZ'] at h1
    exact h1.comp_measurable hZ'
  have e1 : ∫ η, M.obs (bump M ρ x) η ∂M.etaLaw (.ofReal ρ) h = ∫ ω, M.obs (bump M ρ x) (Z ω) ∂P := by
    rw [← lZ, integral_map hZ.aemeasurable hobs.aestronglyMeasurable]
  have e2 : ∫ η, M.obs (bump M ρ x) η ∂M.etaLaw (.ofReal ρ) h' = ∫ ω, M.obs (bump M ρ x) (Z' ω) ∂P := by
    rw [← lZ', integral_map hZ'.aemeasurable hobs.aestronglyMeasurable]
  simp only [ObsModel.centred, e1, e2]
  refine (integral_abs_centred_le i1 i2).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hpt (ω : Ω) : |M.obs (bump M ρ x) (Z ω) - M.obs (bump M ρ x) (Z' ω)| ≤ ∑ z, M.θ⁻¹ * M.smooth ρ x z * |Z ω z - Z' ω z| := by
    have e : M.obs (bump M ρ x) (Z ω) - M.obs (bump M ρ x) (Z' ω) = ∑ z, M.θ⁻¹ * M.smooth ρ x z * (Z ω z - Z' ω z) := by
      simp only [ObsModel.obs, dotProduct, bump_apply]
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hθ.le) (smooth_nonneg M ρ x z))]
  have i3 (z : TorusSite M.N) : Integrable (fun ω => M.θ⁻¹ * M.smooth ρ x z * |Z ω z - Z' ω z|) P := (hd z).1.const_mul _
  calc _ ≤ ∫ ω, ∑ z, M.θ⁻¹ * M.smooth ρ x z * |Z ω z - Z' ω z| ∂P := integral_mono (i1.sub i2).abs (integrable_finsetSum _ fun z _ => i3 z) hpt
    _ = ∑ z, M.θ⁻¹ * M.smooth ρ x z * ∫ ω, |Z ω z - Z' ω z| ∂P := by
        rw [integral_finsetSum _ fun z _ => i3 z]
        exact Finset.sum_congr rfl fun z _ => integral_const_mul _ _
    _ ≤ ∑ z, M.θ⁻¹ * M.smooth ρ x z * ((1 + M.θ • (M.mobility (.ofReal ρ) * M.cov (.ofReal ρ))) *ᵥ absField (h - h')) z :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hd z).2 (mul_nonneg (inv_nonneg.2 hθ.le) (smooth_nonneg M ρ x z))
    _ = (M.smooth ρ *ᵥ ((M.θ⁻¹ • (1 : M.Mat) + M.mobility (.ofReal ρ) * M.cov (.ofReal ρ)) *ᵥ absField (h - h'))) x := by
        have e : M.θ⁻¹ • (1 : M.Mat) + M.mobility (.ofReal ρ) * M.cov (.ofReal ρ) = M.θ⁻¹ • (1 + M.θ • (M.mobility (.ofReal ρ) * M.cov (.ofReal ρ))) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
        rw [e, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        generalize (1 + M.θ • (M.mobility (.ofReal ρ) * M.cov (.ofReal ρ))) *ᵥ absField (h - h') = v
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
    _ ≤ _ := hS _ (fun z => abs_nonneg _) x

/-! ### The correlations -/

/-- The correlation at the time `t` as a mean over a coupling. -/
private theorem timeCorr_eq (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (b b' : M.Fld) {t : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z W : Ω → M.Fld}
    (hZ : Measurable Z) (hW : Measurable W) (lZ : P.map Z = M.etaLaw R h) (lW : P.map W = M.etaLaw R h)
    (hc : ∀ f g : Lp ℝ 2 (M.etaLaw R h), ∫ ω, f (Z ω) * g (W ω) ∂P = ∫ η, f η * diffusionSemigroup (M.energyRoot R) (M.etaLaw R h) t g η ∂M.etaLaw R h) :
    timeCorr M R h b b' t = ∫ ω, M.centred R h b (Z ω) * M.centred R h b' (W ω) ∂P := by
  have h3 : ∀ᵐ ω ∂P, obsClass M R h b (Z ω) = M.centred R h b (Z ω) := ae_of_ae_map hZ.aemeasurable (p := fun η => obsClass M R h b η = M.centred R h b η) (by
    rw [lZ]
    exact obsClass_coe hM hb b)
  have h4 : ∀ᵐ ω ∂P, obsClass M R h b' (W ω) = M.centred R h b' (W ω) := ae_of_ae_map hW.aemeasurable (p := fun η => obsClass M R h b' η = M.centred R h b' η) (by
    rw [lW]
    exact obsClass_coe hM hb b')
  rw [timeCorr, inner_eq_integral Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl, ← hc]
  refine integral_congr_ae ?_
  filter_upwards [h3, h4] with ω a1 a2
  rw [a1, a2]

/-- `(2L)^{2/3} L ((2LT)^{1/3} + (2LT')^{1/3}) = 2L² (T^{1/3} + T'^{1/3})`. -/
private theorem constant_eq {L T T' : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (hT' : 0 ≤ T') :
    (2 * L) ^ (2 / 3 : ℝ) * L * ((2 * L * T) ^ (1 / 3 : ℝ) + (2 * L * T') ^ (1 / 3 : ℝ)) = 2 * L ^ 2 * (T ^ (1 / 3 : ℝ) + T' ^ (1 / 3 : ℝ)) := by
  have h2 : 0 < 2 * L := by positivity
  have e : (2 * L) ^ (2 / 3 : ℝ) * (2 * L) ^ (1 / 3 : ℝ) = 2 * L := by
    rw [← Real.rpow_add h2]
    norm_num
  rw [Real.mul_rpow h2.le hT, Real.mul_rpow h2.le hT']
  linear_combination L * (T ^ (1 / 3 : ℝ) + T' ^ (1 / 3 : ℝ)) * e

/-- `Θ_x ≥ 0`. -/
theorem obsDist_nonneg {c₁ ρ : ℝ} (hρ : 0 ≤ ρ) (x : TorusSite M.N) (h h' : M.Fld) : 0 ≤ M.obsDist c₁ ρ x h h' :=
  mul_nonneg (Real.rpow_nonneg hρ _) (Finset.sum_nonneg fun _ _ => mul_nonneg (decayWeight_pos _ _ _).le (abs_nonneg _))

/-- **The difference of two kernels at one pair of sites** (line 6691). -/
theorem abs_smoothResponse_sub_le (hM : M.IsAdmissible) {c₁ C Rmax : ℝ} (hC : 0 < C) (hS : StaticBounds c₁ C M Rmax) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) (hR : ρ ≤ Rmax) {κ : ℝ} (hκ : 0 < κ)
    (h h' : M.Fld) (x y : TorusSite M.N) :
    |M.smoothResponse ρ h κ x y - M.smoothResponse ρ h' κ x y| ≤
      4 * C ^ 2 * ρ ^ (M.α - 3) * (M.obsDist c₁ ρ x h h' ^ (1 / 3 : ℝ) + M.obsDist c₁ ρ y h h' ^ (1 / 3 : ℝ)) := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hb (k : M.Fld) : M.IsBase (.ofReal ρ) k := ⟨⟨ENNReal.ofReal_pos.2 hρ0, fun h => absurd h ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (by linarith)⟩
  obtain ⟨-, hS1, hS2⟩ := hS ρ hρ hR
  set r : ℝ := ρ ^ (-((3 - M.α) / 2)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hρ0 _
  have hrr : r ^ 2 = ρ ^ (M.α - 3) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    congr 1
    push_cast
    ring
  have hΘ (z : TorusSite M.N) : 0 ≤ M.obsDist c₁ ρ z h h' := obsDist_nonneg hρ0.le z h h'
  have hsum (z : TorusSite M.N) : 2 * (C * ρ ^ (M.α - 3) * ∑ w, decayWeight c₁ ρ (z - w) * |h w - h' w|) = 2 * (C * r) * M.obsDist c₁ ρ z h h' := by
    rw [← hrr, ObsModel.obsDist]
    ring
  rw [smoothResponse_apply hM (hb h), smoothResponse_apply hM (hb h')]
  refine (abs_response_sub_le hM (hb h) (hb h') hκ _ _ (D := 2 * (C * r) ^ 2 * (M.obsDist c₁ ρ x h h' ^ (1 / 3 : ℝ) + M.obsDist c₁ ρ y h h' ^ (1 / 3 : ℝ))) fun t ht => ?_).trans_eq ?_
  · obtain ⟨π, hπ, c1, c2, ⟨l1, l2, l3, l4⟩, hd⟩ := exists_stationary_coupling hM hρ h h' ht
    have m1 : Measurable fun p : (M.Fld × M.Fld) × (M.Fld × M.Fld) => p.1.1 := by fun_prop
    have m2 : Measurable fun p : (M.Fld × M.Fld) × (M.Fld × M.Fld) => p.1.2 := by fun_prop
    have m3 : Measurable fun p : (M.Fld × M.Fld) × (M.Fld × M.Fld) => p.2.1 := by fun_prop
    have m4 : Measurable fun p : (M.Fld × M.Fld) × (M.Fld × M.Fld) => p.2.2 := by fun_prop
    rw [timeCorr_eq hM (hb h) _ _ m1 m2 l1 l2 fun f g => (c1 f g).2, timeCorr_eq hM (hb h') _ _ m3 m4 l3 l4 fun f g => (c2 f g).2]
    have hn {Z : (M.Fld × M.Fld) × (M.Fld × M.Fld) → M.Fld} (hZ : Measurable Z) {k : M.Fld} (lZ : π.map Z = M.etaLaw (.ofReal ρ) k) (z : TorusSite M.N) :
        MemLp (fun p => M.centred (.ofReal ρ) k (bump M ρ z) (Z p)) 4 π ∧ eLpNorm (fun p => M.centred (.ofReal ρ) k (bump M ρ z) (Z p)) 4 π ≤ .ofReal (C * r) := by
      have hm : Measurable (M.centred (.ofReal ρ) k (bump M ρ z)) := by
        unfold ObsModel.centred ObsModel.obs dotProduct
        fun_prop
      have h1 : eLpNorm (fun p => M.centred (.ofReal ρ) k (bump M ρ z) (Z p)) 4 π ≤ .ofReal (C * r) := by
        have h2 : eLpNorm (M.centred (.ofReal ρ) k (bump M ρ z)) 4 (M.etaLaw (.ofReal ρ) k) ≤ .ofReal (C * r) := hS2 k z
        rw [← lZ, eLpNorm_map_measure hm.aestronglyMeasurable hZ.aemeasurable] at h2
        exact h2
      exact ⟨h1.trans_lt ENNReal.ofReal_lt_top, h1⟩
    have a1 := (integral_abs_centred_sub_le hM (hb h) (hb h') hS1 m1 m3 l1 l3 (fun z => ⟨(hd z).1, (hd z).2.2.1⟩) x).trans_eq (hsum x)
    have a2 := (integral_abs_centred_sub_le hM (hb h) (hb h') hS1 m2 m4 l2 l4 (fun z => ⟨(hd z).2.1, (hd z).2.2.2⟩) y).trans_eq (hsum y)
    have hCr : 0 < C * r := by positivity
    refine (abs_integral_mul_sub_le hCr.le (mul_nonneg (by positivity) (hΘ x)) (mul_nonneg (by positivity) (hΘ y)) (hn m1 l1 x).1 (hn m3 l3 x).1 (hn m2 l2 y).1 (hn m4 l4 y).1
      (hn m1 l1 x).2 (hn m3 l3 x).2 (hn m2 l2 y).2 (hn m4 l4 y).2 a1 a2).trans_eq ?_
    exact constant_eq hCr (hΘ x) (hΘ y)
  · rw [mul_pow, hrr]
    ring

end Phi44Eps.Proofs.Dependence
