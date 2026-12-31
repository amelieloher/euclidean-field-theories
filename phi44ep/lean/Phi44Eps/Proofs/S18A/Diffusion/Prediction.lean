module

public import Phi44Eps.Defs.S18A.StaticCorrelation
public import Phi44Eps.Statements.Foundations.FndB.Energies
import Phi44Eps.Proofs.Foundations.FormDomain.Multiplier
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S18A.Diffusion.Variance
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.Sources.Finite

/-!
# The energy of a block and the predicted average

Paper `paper/phi44eps.tex`, lines 7571–7583. The law of `h_r` under `𝔼_R` is `e^{-U}` with `U = blockEnergy`, the case `(R,0)` of `ObservationEnergy.Stmt`. The function `f(h) = ⟨v, m_r(h)⟩` is
`⟨v, D_{r,R}⁻¹ h - ∂U(h)⟩`, so it is continuous and grows at most polynomially. It is odd and `U` is even, so its mean is zero. If `f` vanished almost everywhere it would vanish everywhere, and so would its
derivative `∑ v(y) G_r(0)(x,y)`; but `v ≥ 0`, `∑ v = 1`, the entries of `G_r` are nonnegative and `G_r(0)(x,x) > 0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs.BlockDiffusion

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r R : ℝ}

/-- The energy of the observation `h_r` under `𝔼_R`. -/
@[expose] noncomputable def blockEnergy (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam r R : ℝ) : TorusField N → ℝ := Phi44Eps.observationEnergy N ε g lam r (ENNReal.ofReal R) 0

/-- `ObservationEnergy.Stmt` for a block. -/
theorem blockEnergy_facts (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) :
    (blockWindow N ε r R).PosDef ∧ IsGibbsEnergy (blockEnergy N ε g lam r R) ∧ blockObsLaw N ε g lam r R = gibbsMeasure (blockEnergy N ε g lam r R) ∧
      ∀ k, spinGradient (blockEnergy N ε g lam r R) k = (blockWindow N ε r R)⁻¹ *ᵥ k - fieldMean (torusCutLaw N ε g lam r k) ∧
        spinHessian (blockEnergy N ε g lam r R) k = (blockWindow N ε r R)⁻¹ - Matrix.of (fieldCov (torusCutLaw N ε g lam r k)) := by
  have hR : 0 < R := hr.trans hrR
  obtain ⟨h1, -, h2, -, h3, h4⟩ := Phi44Eps.Proofs.observationEnergy N ε g lam (ENNReal.ofReal R) 0 r hε.1 hε.2 hg ⟨ENNReal.ofReal_pos.2 hR, fun h => absurd h ENNReal.ofReal_ne_top⟩ hr
    ((ENNReal.ofReal_lt_ofReal_iff hR).2 hrR)
  refine ⟨h1, h2, h3, fun k => ⟨?_, (h4 k).2.1⟩⟩
  have h5 := (h4 k).1
  rwa [sub_zero] at h5

/-! ### The root of the mobility -/

theorem blockRoot_transpose : (blockRoot N ε r R)ᵀ = blockRoot N ε r R := GaussianParts.sqrt_transpose _

theorem blockRoot_sq (hD : (blockWindow N ε r R).PosDef) : (blockRoot N ε r R)ᵀ * blockRoot N ε r R = blockWindow N ε r R := by
  rw [blockRoot_transpose]
  exact blockRoot_mul_self N ε hD.posSemidef

theorem blockRoot_det (hD : (blockWindow N ε r R).PosDef) : IsUnit (blockRoot N ε r R).det := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit
  rw [← blockRoot_mul_self N ε hD.posSemidef, Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- The drift of the diffusion with the energy `U` is that of e.exist.diffusion, line 7575. -/
theorem diffusionDrift_eq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) :
    diffusionDrift (blockRoot N ε r R) (blockEnergy N ε g lam r R) = blockDrift N ε g lam r R := by
  obtain ⟨hD, -, -, h⟩ := blockEnergy_facts (N := N) hε hg hr hrR
  funext k
  rw [diffusionDrift, blockRoot_sq hD, (h k).1, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit), Matrix.one_mulVec, blockDrift]
  abel

/-! ### Regularity and moments of the prediction -/

theorem farPrediction_eq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) (k : TorusField N) :
    farPrediction N ε g lam r R k = farWave N R ⬝ᵥ ((blockWindow N ε r R)⁻¹ *ᵥ k - spinGradient (blockEnergy N ε g lam r R) k) := by
  rw [((blockEnergy_facts hε hg hr hrR).2.2.2 k).1, sub_sub_cancel, farPrediction]

theorem contDiff_farPrediction (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) : ContDiff ℝ 1 (farPrediction N ε g lam r R) := by
  have hU := (blockEnergy_facts (N := N) hε hg hr hrR).2.1.contDiff
  have hd (x : TorusSite N) : ContDiff ℝ 1 fun k => spinGradient (blockEnergy N ε g lam r R) k x := (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [funext (farPrediction_eq (N := N) hε hg hr hrR)]
  simp only [dotProduct, Pi.sub_apply, Matrix.mulVec]
  fun_prop

private theorem abs_dotProduct_le {X : Type*} [Fintype X] (v w : X → ℝ) : |v ⬝ᵥ w| ≤ (∑ x, |v x|) * ‖w‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w x) (abs_nonneg _)

theorem polyGrowth_farPrediction (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) :
    ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ k, |farPrediction N ε g lam r R k| ≤ C * (1 + ‖k‖) ^ p := by
  obtain ⟨C, p, hC⟩ := (blockEnergy_facts (N := N) hε hg hr hrR).2.1.growth_gradient
  let L : TorusField N →L[ℝ] TorusField N := (Matrix.toLin' (blockWindow N ε r R)⁻¹).toContinuousLinearMap
  have hL (k : TorusField N) : ‖(blockWindow N ε r R)⁻¹ *ᵥ k‖ ≤ ‖L‖ * ‖k‖ := L.le_opNorm k
  have hA : 0 ≤ ∑ x, |farWave N R x| := by positivity
  refine ⟨(∑ x, |farWave N R x|) * (‖L‖ + |C|), p + 1, by positivity, fun k => ?_⟩
  rw [farPrediction_eq hε hg hr hrR, mul_assoc]
  refine (abs_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hA)
  have h1 : 1 ≤ 1 + ‖k‖ := le_add_of_nonneg_right (norm_nonneg k)
  have h2 : ‖k‖ ≤ (1 + ‖k‖) ^ (p + 1) := (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ h1 (Nat.succ_ne_zero p))
  have h3 : (1 + ‖k‖) ^ p ≤ (1 + ‖k‖) ^ (p + 1) := pow_le_pow_right₀ h1 (Nat.le_succ p)
  rw [add_mul]
  refine add_le_add ((hL k).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg L))) ((hC k).trans ?_)
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg C))

/-- A continuous function which grows at most polynomially has all moments. -/
private theorem memLp_of_polyGrowth {X : Type*} [Fintype X] [DecidableEq X] {U : (X → ℝ) → ℝ} (hU : IsGibbsEnergy U) {F : (X → ℝ) → ℝ} (hF : Continuous F) {C : ℝ} {p : ℕ} (hC : 0 ≤ C)
    (h : ∀ k, |F k| ≤ C * (1 + ‖k‖) ^ p) {q : ℝ≥0∞} (hq : q ≠ ⊤) : MemLp F q (gibbsMeasure U) := by
  have hμ := hU.isProbabilityMeasure
  obtain ⟨n, hn⟩ := exists_nat_ge q.toReal
  have hqn : q ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hn.trans (by push_cast; linarith))
  refine MemLp.mono_exponent ?_ hqn
  have h0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  rw [← integrable_norm_rpow_iff hF.aestronglyMeasurable h0 (ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  have hi : Integrable (fun k : X → ℝ => C ^ (n + 1) * (2 ^ (p * (n + 1) - 1) * (1 + ‖k‖ ^ (p * (n + 1))))) (gibbsMeasure U) :=
    (((integrable_const 1).add (hU.moments _)).const_mul _).const_mul _
  refine hi.mono' (by fun_prop) (ae_of_all _ fun k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖F k‖ ^ (n + 1) ≤ (C * (1 + ‖k‖) ^ p) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) (h k) _
    _ = C ^ (n + 1) * (1 + ‖k‖) ^ (p * (n + 1)) := by rw [mul_pow, ← pow_mul]
    _ ≤ C ^ (n + 1) * (2 ^ (p * (n + 1) - 1) * (1 + ‖k‖ ^ (p * (n + 1)))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := add_pow_le (zero_le_one' ℝ) (norm_nonneg k) (p * (n + 1))
      rwa [one_pow] at h1

theorem memLp_farPrediction (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    MemLp (farPrediction N ε g lam r R) q (gibbsMeasure (blockEnergy N ε g lam r R)) := by
  obtain ⟨C, p, hC, h⟩ := polyGrowth_farPrediction (N := N) hε hg hr hrR
  exact memLp_of_polyGrowth (blockEnergy_facts hε hg hr hrR).2.1 (contDiff_farPrediction hε hg hr hrR).continuous hC h hq

/-! ### The mean is zero -/

private theorem ferroExponent_neg_neg {X : Type*} [Fintype X] (J : Matrix X X ℝ) (h φ : X → ℝ) : ferroExponent J (-h) (-φ) = ferroExponent J h φ := by
  simp only [ferroExponent, Pi.neg_apply, mul_neg, neg_mul, neg_neg]

private theorem torusZ_neg (hg : IsFerroParam g (-lam)) (k : TorusField N) : torusZ N ε g lam r (-k) = torusZ N ε g lam r k := by
  have hs : (torusLaw N ε g lam 0 0).map (fun φ => -φ) = torusLaw N ε g lam 0 0 := by
    have h := Sources.ferroLaw_map_neg hg.1 (-lam) (torusMatrix N ε lam 0) 0
    rwa [neg_zero] at h
  have hc (h : TorusField N) : Continuous fun φ : TorusField N => Real.exp (ferroExponent (-fun x y => torusCutKernel N ε r (x - y)) h φ) := by
    unfold ferroExponent
    fun_prop
  have h1 := integral_map (μ := torusLaw N ε g lam 0 0) (φ := fun φ : TorusField N => -φ) measurable_neg.aemeasurable (hc (-k)).aestronglyMeasurable
  rw [hs] at h1
  exact h1.trans (integral_congr_ae (ae_of_all _ fun φ => congrArg Real.exp (ferroExponent_neg_neg _ k φ)))

private theorem blockEnergy_neg (hg : IsFerroParam g (-lam)) (k : TorusField N) : blockEnergy N ε g lam r R (-k) = blockEnergy N ε g lam r R k := by
  simp only [blockEnergy, Phi44Eps.observationEnergy, torusZ_neg hg, gaussianDensity, sub_zero, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem farPrediction_neg (hg : IsFerroParam g (-lam)) (k : TorusField N) : farPrediction N ε g lam r R (-k) = -farPrediction N ε g lam r R k := by
  have h : fieldMean (torusCutLaw N ε g lam r (-k)) = -fieldMean (torusCutLaw N ε g lam r k) := by
    funext x
    have h1 := integral_map (μ := torusCutLaw N ε g lam r k) (φ := fun φ : TorusField N => -φ) measurable_neg.aemeasurable (f := fun φ : TorusField N => φ x)
      (measurable_pi_apply x).aestronglyMeasurable
    have h2 : (torusCutLaw N ε g lam r k).map (fun φ => -φ) = torusCutLaw N ε g lam r (-k) := Sources.ferroLaw_map_neg hg.1 _ _ _
    rw [h2] at h1
    simp only [Pi.neg_apply, integral_neg] at h1
    exact h1
  rw [farPrediction, h, dotProduct_neg, farPrediction]

theorem integral_farPrediction (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) :
    ∫ h, farPrediction N ε g lam r R h ∂gibbsMeasure (blockEnergy N ε g lam r R) = 0 := by
  have hU := (blockEnergy_facts (N := N) hε hg hr hrR).2.1.contDiff.continuous
  have hf := (contDiff_farPrediction (N := N) hε hg hr hrR).continuous
  have hm : Measurable fun k => ENNReal.ofReal (Real.exp (-blockEnergy N ε g lam r R k)) := (Real.measurable_exp.comp hU.measurable.neg).ennreal_ofReal
  have hs : (gibbsMeasure (blockEnergy N ε g lam r R)).map (fun k => -k) = gibbsMeasure (blockEnergy N ε g lam r R) := by
    ext A hA
    rw [Measure.map_apply measurable_neg hA, gibbsMeasure, withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA,
      ← (Measure.measurePreserving_neg (volume : Measure (TorusField N))).setLIntegral_comp_preimage hA hm]
    simp only [blockEnergy_neg hg]
  have h1 := integral_map (μ := gibbsMeasure (blockEnergy N ε g lam r R)) (φ := fun k => -k) measurable_neg.aemeasurable hf.aestronglyMeasurable
  rw [hs] at h1
  simp only [farPrediction_neg hg, integral_neg] at h1
  linarith

/-! ### The variance is positive -/

theorem integral_farPrediction_sq_pos (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) :
    0 < ∫ h, farPrediction N ε g lam r R h ^ 2 ∂gibbsMeasure (blockEnergy N ε g lam r R) := by
  obtain ⟨hD, hU, -, hd⟩ := blockEnergy_facts (N := N) hε hg hr hrR
  have hfc := contDiff_farPrediction (N := N) hε hg hr hrR
  refine (integral_nonneg fun h => sq_nonneg _).lt_of_ne fun h0 => ?_
  -- `f` vanishes everywhere
  have h1 := (integral_eq_zero_iff_of_nonneg (fun h => sq_nonneg (farPrediction N ε g lam r R h)) (memLp_farPrediction hε hg hr hrR ENNReal.ofNat_ne_top).integrable_sq).1 h0.symm
  have h2 : farPrediction N ε g lam r R =ᵐ[volume] fun _ => 0 := by
    filter_upwards [FormDomain.ac_gibbsMeasure hU.contDiff.continuous h1] with k hk
    exact pow_eq_zero_iff two_ne_zero |>.1 hk
  have h3 : farPrediction N ε g lam r R = fun _ => 0 := Continuous.ae_eq_iff_eq volume hfc.continuous continuous_const |>.1 h2
  -- the derivative at `0`
  have hdU (y : TorusSite N) : DifferentiableAt ℝ (fun k => spinGradient (blockEnergy N ε g lam r R) k y) 0 :=
    ((hU.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero 0
  have hsymm : ((blockWindow N ε r R)⁻¹)ᵀ = (blockWindow N ε r R)⁻¹ := by simpa using hD.inv.isHermitian.eq
  have h4 (x : TorusSite N) : ∑ y, farWave N R y * fieldCov (torusCutLaw N ε g lam r 0) x y = 0 := by
    let A : TorusSite N → TorusField N →L[ℝ] ℝ := fun y => ∑ z, (blockWindow N ε r R)⁻¹ y z • ContinuousLinearMap.proj z
    have hA (y : TorusSite N) (k : TorusField N) : ((blockWindow N ε r R)⁻¹ *ᵥ k) y = A y k := by
      simp [A, Matrix.mulVec, dotProduct]
    have h5 : HasFDerivAt (farPrediction N ε g lam r R) (∑ y, farWave N R y • (A y - fderiv ℝ (fun k => spinGradient (blockEnergy N ε g lam r R) k y) 0)) 0 := by
      rw [funext (farPrediction_eq (N := N) hε hg hr hrR)]
      simp only [dotProduct, Pi.sub_apply, hA]
      exact HasFDerivAt.fun_sum fun y _ => (((A y).hasFDerivAt).sub (hdU y).hasFDerivAt).const_mul _
    have h6 := h5.fderiv
    rw [h3, fderiv_fun_const] at h6
    have h7 := congrArg (fun T : TorusField N →L[ℝ] ℝ => T (Pi.single x 1)) h6
    rw [Pi.zero_apply, zero_apply, sum_apply] at h7
    rw [h7]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_apply, sub_apply, smul_eq_mul]
    congr 1
    have h8 := congrFun (congrFun (hd 0).2 x) y
    rw [Matrix.sub_apply, Matrix.of_apply, spinHessian] at h8
    rw [h8, ← hA, Matrix.mulVec_single_one, Matrix.col_apply, ← Matrix.transpose_apply (blockWindow N ε r R)⁻¹, hsymm]
    ring
  -- a site at which `v` is positive
  have hv0 (y : TorusSite N) : 0 ≤ farWave N R y := Kernels.torusHeatKernel_nonneg N (sq_nonneg R) y
  obtain ⟨y, -, hy⟩ : ∃ y ∈ Finset.univ, 0 < farWave N R y := by
    refine Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) ?_
    rw [show ∑ y, farWave N R y = 1 from Kernels.sum_torusHeatKernel N (R ^ 2), Finset.sum_const_zero]
    exact one_pos
  have hG (x y : TorusSite N) : 0 ≤ fieldCov (torusCutLaw N ε g lam r 0) x y :=
    ((arbitraryFieldCovariance (TorusSite N) g (-lam) _ 0 hg (ObsEnergy.isFerromagnetic_torusMatrix_cut hε lam hr)).2.2 x y).1
  have h9 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hv0 z) (hG y z)).1 (h4 y) y (Finset.mem_univ y)
  exact (mul_pos hy (fieldCov_self_pos hg _ y)).ne' h9

end Phi44Eps.Proofs.BlockDiffusion
