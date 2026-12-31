module

public import Phi44Eps.Defs.S16.Setting
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FieldCovariance.Exponential
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S16.Coupling.Main
import Phi44Eps.Proofs.S16.Coupling.Mean
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Means and exponential moments of the linear functions of the spins and of the observation

Paper `paper/phi44eps.tex`, proof of Lemma 16.2 (lines 6103–6119).

* `obs_mean`: `E_{R,h}[h_s] = h + D_{s,R} m_R(h)`, and `abs_mean_le`: `|m_R(h)| ≤ G_R|h|`.
* `spin_exp`: the exponential moments of `⟨f,φ⟩ - E_{R,h}[⟨f,φ⟩]`, from Lemma 5.5(iv).
* `eta_exp`: those of `X_f - E_{R,h}[X_f]`, which is the sum of `⟨Σ_R f, φ - E_{R,h}[φ]⟩` and of `θ⁻¹⟨f,ζ⟩` with an independent Gaussian vector `ζ`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.NaturalSize

/-! ### Gaussian vectors -/

section Gaussian

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The noise is centred. -/
private theorem gauss_apply (S : Matrix X X ℝ) (x : X) : MemLp (fun z : X → ℝ => z x) 2 (centredGaussian S) ∧ ∫ z, z x ∂centredGaussian S = 0 := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  refine ⟨(memLp_pi_iff.1 (IsGaussian.memLp_id (centredGaussian S) 2 (by simp))) x, ?_⟩
  have h1 : Integrable (fun y : EuclideanSpace ℝ X => y) (multivariateGaussian 0 S) := IsGaussian.integrable_id
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm h1
  rw [integral_id_multivariateGaussian] at h2
  have hm : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) (multivariateGaussian 0 S) := (WithLp.measurable_ofLp 2 _).aemeasurable
  rw [centredGaussian, integral_map hm (measurable_pi_apply x).aestronglyMeasurable]
  simpa using h2

/-- The exponential moments of a centred Gaussian vector. -/
private theorem gauss_exp {S : Matrix X X ℝ} (hS : S.PosSemidef) (v : X → ℝ) :
    Integrable (fun z : X → ℝ => Real.exp (v ⬝ᵥ z)) (centredGaussian S) ∧ ∫ z, Real.exp (v ⬝ᵥ z) ∂centredGaussian S = Real.exp (v ⬝ᵥ (S *ᵥ v) / 2) := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  have hL (x : X) := (gauss_apply S x).1
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ x, v x • (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ)
  have e : (fun z : X → ℝ => v ⬝ᵥ z) = L := by
    funext z
    simp only [L, dotProduct, _root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hlaw : HasLaw (fun z : X → ℝ => v ⬝ᵥ z) (gaussianReal (∫ z, v ⬝ᵥ z ∂centredGaussian S) (Var[fun z : X → ℝ => v ⬝ᵥ z; centredGaussian S]).toNNReal) (centredGaussian S) := by
    rw [e]
    exact ⟨L.continuous.aemeasurable, IsGaussian.map_eq_gaussianReal L⟩
  have h0 : ∫ z, v ⬝ᵥ z ∂centredGaussian S = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun x _ => ((hL x).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, (gauss_apply S _).2, mul_zero, Finset.sum_const_zero]
  have hv : Var[fun z : X → ℝ => v ⬝ᵥ z; centredGaussian S] = v ⬝ᵥ (S *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [variance_fun_sum' fun x _ => (hL x).const_mul (v x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, ObsLaws.centredGaussian_cov hS]
    ring
  have h1 := mgf_gaussianReal hlaw 1
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), h0, hv] at h1
  simp only [mgf, one_mul, mul_one, one_pow, zero_add] at h1
  refine ⟨?_, h1⟩
  by_contra hn
  rw [integral_undef hn] at h1
  exact (Real.exp_pos _).ne h1

end Gaussian

/-! ### The spins -/

variable {M : ObsModel}

private theorem ferromagnetic (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : 0 < R) : IsFerromagnetic (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)) :=
  ((interactionIncreases M.ε ⟨hM.ε_nonneg, hM.ε_le⟩ M.lam).2.2 M.N).1 R hR

theorem isProbabilityMeasure_spinLaw (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) : IsProbabilityMeasure (M.spinLaw R h) :=
  isProbabilityMeasure_ferroLaw hM.param.1 _ _ _

theorem integrable_spin (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) (x : TorusSite M.N) : MemLp (fun φ : M.Fld => φ x) 2 (M.spinLaw R h) :=
  ObsCoupling.memLp_spin hM.param.1 _ _ _ _

private theorem mean_zero (hM : M.IsAdmissible) (R : ℝ≥0∞) (x : TorusSite M.N) : M.mean R 0 x = 0 := by
  have h1 := integral_map (μ := M.spinLaw R 0) (φ := fun φ : M.Fld => -φ) measurable_neg.aemeasurable (f := fun φ : M.Fld => φ x) (measurable_pi_apply x).aestronglyMeasurable
  have h2 : (M.spinLaw R 0).map (fun φ => -φ) = M.spinLaw R 0 := by
    have h3 := Sources.ferroLaw_map_neg hM.param.1 (-M.lam) (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)) 0
    rw [neg_zero] at h3
    exact h3
  rw [h2] at h1
  simp only [Pi.neg_apply, integral_neg] at h1
  change ∫ φ : M.Fld, φ x ∂M.spinLaw R 0 = 0
  linarith

private theorem pairMoment_eq (hM : M.IsAdmissible) (R : ℝ≥0∞) (x y : TorusSite M.N) : pairMoment (M.spinLaw R 0) x y = M.cov R x y := by
  have hμ := isProbabilityMeasure_spinLaw hM R 0
  have h0 : ∫ φ : M.Fld, φ x ∂M.spinLaw R 0 = 0 := mean_zero hM R x
  rw [ObsModel.cov, ObsModel.covAt, fieldCov, covariance_eq_sub (integrable_spin hM R 0 x) (integrable_spin hM R 0 y), h0, zero_mul, sub_zero]
  rfl

theorem cov_nonneg (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : 0 < R) (x y : TorusSite M.N) : 0 ≤ M.cov R x y := by
  have h1 := (arbitraryFieldCovariance (TorusSite M.N) M.g (-M.lam) _ 0 hM.param (ferromagnetic hM hR)).2.2 x y
  exact h1.1

/-- `|m_R(h)| ≤ G_R|h|` (line 6104). -/
theorem abs_mean_le (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (x : TorusSite M.N) : |M.mean R h x| ≤ (M.cov R *ᵥ absField h) x := by
  obtain ⟨Ω, _, P, φ, φ', H, H', h1, h2, h3, -, -⟩ := obsNaturalSizeCoupling M hM R h 0 hb ⟨⟨hb.chain.pos, fun _ => rfl⟩, hb.lt⟩
  have hi (k : M.Fld) (ψ : Ω → M.Fld) (hψ : Measurable ψ) (hl : P.map ψ = M.spinLaw R k) : Integrable (fun ω => ψ ω x) P ∧ ∫ ω, ψ ω x ∂P = M.mean R k x := by
    have hμ := isProbabilityMeasure_spinLaw hM R k
    have h4 := (integrable_spin hM R k x).integrable one_le_two
    rw [← hl] at h4
    refine ⟨h4.comp_measurable hψ, ?_⟩
    rw [ObsModel.mean, fieldMean, ← hl, integral_map hψ.aemeasurable (measurable_pi_apply x).aestronglyMeasurable]
  obtain ⟨a1, a2⟩ := hi h φ h1.measurable_field h1.field_law
  obtain ⟨b1, b2⟩ := hi 0 φ' h2.measurable_field h2.field_law
  rw [mean_zero hM] at b2
  have h5 := (abs_integral_le_integral_abs (f := fun ω => φ ω x - φ' ω x) (μ := P)).trans (h3 x).2
  rwa [integral_sub a1 b1, a2, b2, sub_zero, sub_zero] at h5

/-- **The first bound of Lemma 16.2(ii), exponential form**, from Lemma 5.5(iv). -/
theorem spin_exp (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : 0 < R) (h f : M.Fld) :
    Integrable (fun φ : M.Fld => Real.exp (f ⬝ᵥ (φ - M.mean R h))) (M.spinLaw R h) ∧
      ∫ φ, Real.exp (f ⬝ᵥ (φ - M.mean R h)) ∂M.spinLaw R h ≤ Real.exp (absField f ⬝ᵥ (M.cov R *ᵥ absField f) / 2) := by
  obtain ⟨h1, -, h2⟩ := arbitraryFieldExponential (TorusSite M.N) M.g (-M.lam) _ h hM.param (ferromagnetic hM hR)
  have hμ := h1.1
  have e : absQuadratic (M.spinLaw R 0) Finset.univ f = absField f ⬝ᵥ (M.cov R *ᵥ absField f) := by
    simp only [absQuadratic, pairMoment_eq hM, dotProduct, Matrix.mulVec, absField, Finset.mul_sum, mul_assoc]
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ : ∃ C, C = ∑ x, |f x| := ⟨_, rfl⟩
    refine ((h1.2 Finset.univ C).const_mul (Real.exp (-(f ⬝ᵥ M.mean R h)))).mono' (by unfold dotProduct; fun_prop) (ae_of_all _ fun φ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp, dotProduct_sub, sub_eq_neg_add]
    refine add_le_add le_rfl ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => (le_abs_self _).trans ?_
    rw [abs_mul, hC]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) (abs_nonneg _)
  · rw [← e]
    exact h2 Finset.univ f

/-! ### The observation -/

/-- The law of the observation as an image of a product (e.obs.forward). -/
private theorem obsLaw_eq (s : ℝ) (R : ℝ≥0∞) (h : M.Fld) :
    M.obsLaw s R h = ((M.spinLaw R h).prod (centredGaussian (M.window s R))).map fun p => h + M.window s R *ᵥ p.1 + p.2 :=
  ObsEnergy.torusObsLaw_eq_map _ _ _ _ _ _

private theorem measurable_shift (s : ℝ) (R : ℝ≥0∞) (h : M.Fld) : Measurable fun p : M.Fld × M.Fld => h + M.window s R *ᵥ p.1 + p.2 :=
  (by fun_prop : Continuous fun p : M.Fld × M.Fld => h + M.window s R *ᵥ p.1 + p.2).measurable

/-- `E_{R,h}[h_s] = h + D_{s,R} m_R(h)` (line 6104). -/
theorem obs_mean (hM : M.IsAdmissible) (s : ℝ) (R : ℝ≥0∞) (h : M.Fld) :
    (∀ x, Integrable (fun k : M.Fld => k x) (M.obsLaw s R h)) ∧ fieldMean (M.obsLaw s R h) = h + M.window s R *ᵥ M.mean R h := by
  have hμ := isProbabilityMeasure_spinLaw hM R h
  have hν := ObsEnergy.isGaussian_centredGaussian (M.window s R)
  have hφ (y : TorusSite M.N) := (integrable_spin hM R h y).integrable one_le_two
  have i1 (x : TorusSite M.N) : Integrable (fun p : M.Fld × M.Fld => ∑ y, M.window s R x y * p.1 y) ((M.spinLaw R h).prod (centredGaussian (M.window s R))) :=
    integrable_finsetSum _ fun y _ => ((hφ y).comp_fst _).const_mul _
  have i2 (x : TorusSite M.N) : Integrable (fun p : M.Fld × M.Fld => p.2 x) ((M.spinLaw R h).prod (centredGaussian (M.window s R))) :=
    ((gauss_apply (M.window s R) x).1.integrable one_le_two).comp_snd _
  refine ⟨fun x => ?_, funext fun x => ?_⟩
  · rw [obsLaw_eq, integrable_map_measure (measurable_pi_apply x).aestronglyMeasurable (measurable_shift s R h).aemeasurable]
    exact ((integrable_const _).add (i1 x)).add (i2 x)
  · rw [fieldMean, obsLaw_eq, integral_map (measurable_shift s R h).aemeasurable (measurable_pi_apply x).aestronglyMeasurable]
    have h1 : ∫ p : M.Fld × M.Fld, p.2 x ∂(M.spinLaw R h).prod (centredGaussian (M.window s R)) = 0 := by
      rw [integral_fun_snd (fun z : M.Fld => z x), probReal_univ, one_smul]
      exact (gauss_apply _ x).2
    have h2 := integral_add ((integrable_const (h x)).add (i1 x)) (i2 x)
    have h3 := integral_add (integrable_const (h x)) (i1 x)
    have h4 := integral_finsetSum (μ := (M.spinLaw R h).prod (centredGaussian (M.window s R))) Finset.univ (f := fun y p => M.window s R x y * p.1 y)
      fun y _ => ((hφ y).comp_fst _).const_mul _
    rw [integral_const, probReal_univ, one_smul, h4] at h3
    refine (h2.trans (congrArg₂ _ h3 h1)).trans ?_
    rw [add_zero, Pi.add_apply]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [integral_const_mul, integral_fun_fst (fun φ : M.Fld => φ y), probReal_univ, one_smul]
    rfl

/-- `X_f - E_{R,h}[X_f] = θ⁻¹⟨f, η - E_{R,h}[η]⟩`. -/
theorem centred_eq (hM : M.IsAdmissible) (R : ℝ≥0∞) (h f η : M.Fld) : M.centred R h f η = M.θ⁻¹ * (f ⬝ᵥ (η - fieldMean (M.etaLaw R h))) := by
  have h1 (x : TorusSite M.N) : Integrable (fun k : M.Fld => k x) (M.etaLaw R h) := (obs_mean hM M.s₀ R h).1 x
  rw [ObsModel.centred, ObsModel.obs, dotProduct_sub, mul_sub]
  congr 1
  simp only [ObsModel.obs]
  rw [integral_const_mul]
  congr 1
  simp only [dotProduct]
  rw [integral_finsetSum _ fun x _ => (h1 x).const_mul _]
  exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _

/-- **The second bound of Lemma 16.2(ii), exponential form** (line 6117). -/
theorem eta_exp (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) (f : M.Fld) :
    Integrable (fun η => Real.exp (M.centred R h f η)) (M.etaLaw R h) ∧
      ∫ η, Real.exp (M.centred R h f η) ∂M.etaLaw R h ≤ Real.exp (absField f ⬝ᵥ (M.xi R *ᵥ absField f) / 2) := by
  have hR := hb.chain.pos
  have hθ := ObsLaws.θ_pos hM
  have hμ := isProbabilityMeasure_spinLaw hM R h
  have hν := ObsEnergy.isGaussian_centredGaussian (M.window M.s₀ R)
  have hS : (M.window M.s₀ R).PosSemidef := ObsLaws.posSemidef_window hM.ε_nonneg hM.ε_le hM.s₀_pos hb.lt.le
  have hSs : (M.window M.s₀ R)ᵀ = M.window M.s₀ R := by simpa using hS.isHermitian.eq
  have hD0 (x y : TorusSite M.N) : 0 ≤ M.window M.s₀ R x y := ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hb.lt x y
  have hB0 (x y : TorusSite M.N) : 0 ≤ M.mobility R x y := mul_nonneg (inv_nonneg.2 hθ.le) (hD0 x y)
  have hBs : (M.mobility R)ᵀ = M.mobility R := by rw [ObsModel.mobility, Matrix.transpose_smul, hSs]
  -- the two exponents
  set u : M.Fld := M.mobility R *ᵥ f with hu
  set v : M.Fld := M.θ⁻¹ • f with hv
  obtain ⟨a1, a2⟩ := spin_exp hM hR h u
  obtain ⟨b1, b2⟩ := gauss_exp hS v
  have e (p : M.Fld × M.Fld) : Real.exp (M.centred R h f (h + M.window M.s₀ R *ᵥ p.1 + p.2)) = Real.exp (u ⬝ᵥ (p.1 - M.mean R h)) * Real.exp (v ⬝ᵥ p.2) := by
    rw [centred_eq hM, ObsModel.etaLaw, (obs_mean hM M.s₀ R h).2, ← Real.exp_add, hv, smul_dotProduct, smul_eq_mul]
    congr 1
    have h1 : h + M.window M.s₀ R *ᵥ p.1 + p.2 - (h + M.window M.s₀ R *ᵥ M.mean R h) = M.window M.s₀ R *ᵥ (p.1 - M.mean R h) + p.2 := by
      rw [Matrix.mulVec_sub]
      abel
    have h2 : u ⬝ᵥ (p.1 - M.mean R h) = M.θ⁻¹ * (f ⬝ᵥ (M.window M.s₀ R *ᵥ (p.1 - M.mean R h))) := by
      rw [hu, ObsModel.mobility, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSs]
    rw [h1, h2, dotProduct_add, mul_add]
  have hm : AEStronglyMeasurable (fun η => Real.exp (M.centred R h f η)) (M.obsLaw M.s₀ R h) := by
    refine Continuous.aestronglyMeasurable ?_
    simp only [centred_eq hM, dotProduct]
    fun_prop
  -- comparison of the variances
  have hab (x : TorusSite M.N) : absField u x ≤ (M.mobility R *ᵥ absField f) x := by
    rw [hu, absField, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hB0 x y), absField]
  have q1 : absField u ⬝ᵥ (M.cov R *ᵥ absField u) ≤ absField f ⬝ᵥ ((M.mobility R * M.cov R * M.mobility R) *ᵥ absField f) := by
    have h1 : absField f ⬝ᵥ ((M.mobility R * M.cov R * M.mobility R) *ᵥ absField f) = (M.mobility R *ᵥ absField f) ⬝ᵥ (M.cov R *ᵥ (M.mobility R *ᵥ absField f)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBs]
    have h2 (x : TorusSite M.N) : 0 ≤ absField u x := abs_nonneg _
    rw [h1]
    refine Finset.sum_le_sum fun x _ => mul_le_mul (hab x) (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hab y) (cov_nonneg hM hR x y))
      (Finset.sum_nonneg fun y _ => mul_nonneg (cov_nonneg hM hR x y) (h2 y)) ((h2 x).trans (hab x))
  have q2 : v ⬝ᵥ (M.window M.s₀ R *ᵥ v) ≤ absField f ⬝ᵥ ((M.θ⁻¹ • M.mobility R) *ᵥ absField f) := by
    have h1 : v ⬝ᵥ (M.window M.s₀ R *ᵥ v) = f ⬝ᵥ ((M.θ⁻¹ • M.mobility R) *ᵥ f) := by
      rw [hv, ObsModel.mobility, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (M.θ⁻¹ • M.mobility R) x y from mul_nonneg (inv_nonneg.2 hθ.le) (hB0 x y))]
    rfl
  constructor
  · rw [ObsModel.etaLaw, obsLaw_eq] at *
    rw [integrable_map_measure hm (measurable_shift _ R h).aemeasurable]
    refine (a1.mul_prod b1).congr (ae_of_all _ fun p => (e p).symm)
  · rw [ObsModel.etaLaw]
    rw [obsLaw_eq] at hm ⊢
    rw [integral_map (measurable_shift _ R h).aemeasurable hm]
    simp only [e]
    rw [integral_prod_mul (fun φ : M.Fld => Real.exp (u ⬝ᵥ (φ - M.mean R h))) fun z : M.Fld => Real.exp (v ⬝ᵥ z), b2]
    refine (mul_le_mul_of_nonneg_right a2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, ObsModel.xi, Matrix.add_mulVec, dotProduct_add]
    linarith

end Phi44Eps.Proofs.NaturalSize
