module

public import Phi44Eps.Proofs.S17.Upper.CellDerivative
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S15.GoodTori.Source
import Mathlib.Analysis.Calculus.MeanValue

/-! # The nonlinear part of the mean

Paper line 7464. The uniform source estimate for the covariance controls
the derivative of the deviation from the zero-source linear response.
The mean value theorem along the segment from zero to the source gives
the estimate without an assumption about differentiability in the length.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

private theorem mean_zero (ha : M.IsAdmissible) (R : ℝ≥0∞) (x : TorusSite M.N) : M.mean R 0 x = 0 := by
  have h1 := integral_map (μ := M.spinLaw R 0) (φ := fun φ : M.Fld => -φ) measurable_neg.aemeasurable (f := fun φ : M.Fld => φ x) (measurable_pi_apply x).aestronglyMeasurable
  have h2 : (M.spinLaw R 0).map (fun φ => -φ) = M.spinLaw R 0 := by
    have h3 := Sources.ferroLaw_map_neg ha.param.1 (-M.lam) (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)) 0
    rw [neg_zero] at h3
    exact h3
  rw [h2] at h1
  simp only [Pi.neg_apply, integral_neg] at h1
  change ∫ φ : M.Fld, φ x ∂M.spinLaw R 0 = 0
  linarith

private theorem size_smul_le {s t : ℝ} (hs : 0 ≤ s) (ht : |t| ≤ 1) (k : M.Fld) (x : TorusSite M.N) :
    M.size s x (t • k) ≤ M.size s x k := by
  unfold ObsModel.size obsSize
  apply add_le_add_right
  apply ciSup_le
  intro z
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove z)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  gcongr
  exact mul_le_of_le_one_left (abs_nonneg _) ht

private theorem size_source_bound {s : ℝ} (hs : 0 < s) (k : M.Fld) (x y : TorusSite M.N) :
    |k y| ≤ s ^ (-((3 + M.α) / 2)) * M.size s x k * (1 + torusNorm (x - y) / s) := by
  have hn : 0 ≤ torusNorm (y - x) / s := div_nonneg (norm_nonneg _) hs.le
  have hsize := (abs_le_obsSize (ε := M.ε) hs x y k : s ^ ((3 + M.α) / 2) * |k y| ≤ M.size s x k * √(Real.log (Real.exp 1 + torusNorm (y - x) / s)))
  let a := torusNorm (y - x) / s
  have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have harg : Real.exp 1 + a ≤ Real.exp 1 * (1 + a) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hexp) hn]
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + a) harg
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity : 1 + a ≠ 0), Real.log_exp] at hlog
  have hlinear := Real.log_le_sub_one_of_pos (show 0 < 1 + a by positivity)
  have hw : √(Real.log (Real.exp 1 + a)) ≤ 1 + a := by
    apply Real.sqrt_le_iff.2
    exact ⟨by positivity, by nlinarith only [hlog, hlinear, hn, sq_nonneg a]⟩
  have h2 := hsize.trans (mul_le_mul_of_nonneg_left hw (zero_le_one.trans (one_le_obsSize hs.le x k)))
  have hpow : 0 < s ^ ((3 + M.α) / 2) := Real.rpow_pos_of_pos hs _
  change s ^ ((3 + M.α) / 2) * |k y| ≤ M.size s x k * (1 + a) at h2
  have h3 := (le_div_iff₀ hpow).2 (by simpa only [mul_comm] using h2)
  rw [Real.rpow_neg hs.le]
  have hsym : torusNorm (y - x) = torusNorm (x - y) := by rw [← neg_sub, ObsSize.torusNorm_neg]
  rw [← hsym]
  exact h3.trans_eq (by dsimp [a]; rw [div_eq_mul_inv]; ring)

private theorem mean_ray (ha : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) (k : M.Fld) (x : TorusSite M.N) (t : ℝ) :
    HasDerivAt (fun t => M.mean (.ofReal s) (t • k) x) ((M.covAt (.ofReal s) (t • k) *ᵥ k) x) t := by
  let e : M.Fld := Pi.single x 1
  have hr := gradient_mean ha hs e (t • k)
  have eq (q : M.Fld) : e ⬝ᵥ M.mean (.ofReal s) q = M.mean (.ofReal s) q x := single_one_dotProduct _ _
  simp_rw [eq] at hr
  have hder := hr.1.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const k).congr_deriv (one_smul ℝ k))
  refine hder.congr_deriv ?_
  rw [← GaussianParts.dotProduct_spinGradient, hr.2]
  rw [show e = Pi.single x 1 from rfl, Matrix.mulVec_single_one]
  simp only [dotProduct, Matrix.mulVec, Matrix.col_apply]
  exact sum_congr rfl fun y _ => by rw [mul_comm, ObsModel.covAt, fieldCov, covariance_comm]; rfl

/-- The covariance row estimate with one spatial moment gives line 7464.
Here `C` is the row mass constant, which may contain the coupling factor. -/
theorem nonlinear_mean_bound (ha : M.IsAdmissible) {s C : ℝ} (hs : M.s₀ < s) (hC : 0 ≤ C)
    (hrow : ∀ (k : M.Fld) (x : TorusSite M.N),
      ∑ y, (1 + torusNorm (x - y) / s) * |M.cov (.ofReal s) x y - M.covAt (.ofReal s) k x y| ≤
        C * s ^ M.α * M.size s x k ^ 8) (k : M.Fld) (x : TorusSite M.N) :
    |M.mean (.ofReal s) k x - (M.cov (.ofReal s) *ᵥ k) x| ≤
      C * s ^ (-((3 - M.α) / 2)) * M.size s x k ^ 9 := by
  have hs0 := ha.s₀_pos.trans hs
  let F : ℝ → ℝ := fun t => M.mean (.ofReal s) (t • k) x - t * (M.cov (.ofReal s) *ᵥ k) x
  let F' : ℝ → ℝ := fun t => (M.covAt (.ofReal s) (t • k) *ᵥ k) x - (M.cov (.ofReal s) *ᵥ k) x
  have hd (t : ℝ) : HasDerivAt F (F' t) t := by
    have h := (mean_ray ha hs k x t).sub ((hasDerivAt_id t).mul_const ((M.cov (.ofReal s) *ᵥ k) x))
    have e : F = (fun t => M.mean (.ofReal s) (t • k) x) - (fun t => t * (M.cov (.ofReal s) *ᵥ k) x) := by
      funext t
      simp only [F, Pi.sub_apply]
    rw [e]
    simpa only [F', id_eq, one_mul] using h
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖F' t‖ ≤ C * s ^ (-((3 - M.α) / 2)) * M.size s x k ^ 9 := by
    have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    let B : M.Mat := M.cov (.ofReal s) - M.covAt (.ofReal s) (t • k)
    have he : |F' t| = |(B *ᵥ k) x| := by
      dsimp [F', B]
      rw [Matrix.sub_mulVec, Pi.sub_apply, abs_sub_comm]
    rw [Real.norm_eq_abs, he, Matrix.mulVec, dotProduct]
    let hρ : ℝ := s ^ (-((3 + M.α) / 2))
    have hρ0 : 0 ≤ hρ := Real.rpow_nonneg hs0.le _
    have hsize : 0 ≤ M.size s x k := zero_le_one.trans (one_le_obsSize hs0.le x k)
    have hr := hrow (t • k) x
    have hpow : 0 ≤ s ^ M.α := Real.rpow_nonneg hs0.le _
    calc
      _ ≤ ∑ y, |B x y * k y| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, (hρ * M.size s x k) * ((1 + torusNorm (x - y) / s) * |B x y|) := sum_le_sum fun y _ => by
        rw [abs_mul]
        calc _ ≤ |B x y| * (hρ * M.size s x k * (1 + torusNorm (x - y) / s)) :=
              mul_le_mul_of_nonneg_left (size_source_bound hs0 k x y) (abs_nonneg _)
          _ = _ := by ring
      _ = (hρ * M.size s x k) * ∑ y, (1 + torusNorm (x - y) / s) * |B x y| := (mul_sum _ _ _).symm
      _ ≤ (hρ * M.size s x k) * (C * s ^ M.α * M.size s x (t • k) ^ 8) := mul_le_mul_of_nonneg_left hr (mul_nonneg hρ0 hsize)
      _ ≤ (hρ * M.size s x k) * (C * s ^ M.α * M.size s x k ^ 8) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_obsSize hs0.le x (t • k))) (size_smul_le hs0.le ht' k x) 8) (mul_nonneg hC hpow)) (mul_nonneg hρ0 hsize)
      _ = _ := by
        dsimp [hρ]
        rw [show -((3 - M.α) / 2) = -((3 + M.α) / 2) + M.α by ring, Real.rpow_add hs0]
        ring
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F)
    (fun t _ => (hd t).hasDerivWithinAt) hb (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
  simpa only [F, one_smul, one_mul, zero_smul, zero_mul, mean_zero ha, sub_zero, Real.norm_eq_abs, abs_one, mul_one] using h

/-- The good-torus source estimate gives the nonlinear mean bound with
constant `K.Ck 1` and coupling `gbar`. -/
theorem nonlinear_mean_setting {K : GoodTorusConstants} {Rs εs gbar Rmax : ℝ}
    (hM : ObsSetting K Rs εs gbar Rmax M) (ha : M.IsAdmissible) {s : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ Rmax) (k : M.Fld) (x : TorusSite M.N) :
    |M.mean (.ofReal s) k x - (M.cov (.ofReal s) *ᵥ k) x| ≤
      (K.Ck 1 * gbar) * s ^ (-((3 - M.α) / 2)) * M.size s x k ^ 9 := by
  have hs0 := ha.s₀_pos.trans hs
  refine nonlinear_mean_bound ha hs (mul_nonneg (K.Ck_pos 1).le hM.gbar_pos.le) (fun q y => ?_) k x
  have h1 := hM.good.source_first s ⟨hM.Rstar_le.trans hs.le, hsR⟩ q y 1
  have h2 := hM.coupling_le s hs.le
  have hsize := (obsSizeShift M.N M.ε s q y y hs0).2
  have hamp : 0 ≤ 1 + torusSourceAmplitude M.N M.ε s y q := by
    have := GoodTori.torusSourceAmplitude_nonneg (ε := M.ε) hs0 y q
    linarith
  simp only [pow_one] at h1
  have e (q : M.Fld) : M.covAt (.ofReal s) q = fieldCov (torusCutLaw M.N M.ε M.g M.lam s q) := by
    rw [ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hs0]
  rw [ObsModel.cov, e, e]
  refine h1.trans ?_
  calc _ ≤ (K.Ck 1 * gbar) * s ^ M.α * (1 + torusSourceAmplitude M.N M.ε s y q) ^ 8 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (K.Ck_pos 1).le) (Real.rpow_nonneg hs0.le _)) (by positivity)
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hamp hsize 8) (mul_nonneg (mul_nonneg (K.Ck_pos 1).le hM.gbar_pos.le) (Real.rpow_nonneg hs0.le _))

end Phi44Eps.Proofs.Upper
