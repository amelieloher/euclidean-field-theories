module

public import Phi44Eps.Statements.Foundations.FndB.Energies
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.QuadraticLaw
import Phi44Eps.Proofs.Foundations.Partition.Torus
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The energy of an observation

Paper `paper/phi44eps.tex`, lines 6032–6040, 6135–6146, 7568–7577 and 8100–8107. The targets are `observationEnergy` and `observationLawDensity`. The energy is
`U(k) = ½⟨k - h, D⁻¹(k - h)⟩ - log Z_r(k) + c` with `D = D_{r,R}`, so `∂U(k) = D⁻¹(k - h) - m_r(k)` and `∂²U(k) = D⁻¹ - G_r(k)`. By Lemma 5.5(ii) `0 ≤ G_r(k) ≤ G_r(0)` entry by entry. So
`∂²U ≥ -∑G_r(0)`, the mean `m_r` grows at most linearly, and the entries of `D ∂²U = 1 - D G_r(k)` off the diagonal are at most zero.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix ContDiff

namespace Phi44Eps.Proofs

namespace ObsEnergy

/-! ### Matrices -/

section Matrices

variable {X : Type*} [Fintype X]

/-- A quadratic form with entries at most `B` is bounded by the sum of `B`. -/
private theorem quadratic_le {M B : Matrix X X ℝ} (hM : ∀ x y, |M x y| ≤ B x y) (d : X → ℝ) : d ⬝ᵥ (M *ᵥ d) ≤ (∑ i, ∑ j, B i j) * (d ⬝ᵥ d) := by
  have hs (i : X) : d i ^ 2 ≤ d ⬝ᵥ d := by
    rw [dotProduct, pow_two]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (d j)) (Finset.mem_univ i)
  generalize d ⬝ᵥ d = q at hs ⊢
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h1 : |d i * d j| ≤ q := by
    rw [abs_mul]
    nlinarith only [hs i, hs j, sq_abs (d i), sq_abs (d j), sq_nonneg (|d i| - |d j|)]
  calc d i * (M i j * d j) = M i j * (d i * d j) := by ring
    _ ≤ |M i j| * |d i * d j| := (le_abs_self _).trans (abs_mul _ _).le
    _ ≤ B i j * q := mul_le_mul (hM i j) h1 (abs_nonneg _) ((abs_nonneg _).trans (hM i j))

private theorem abs_mulVec_le {M B : Matrix X X ℝ} (hM : ∀ x y, |M x y| ≤ B x y) (v : X → ℝ) (x : X) : |(M *ᵥ v) x| ≤ (∑ i, ∑ j, B i j) * ‖v‖ := by
  have hB (i j : X) : 0 ≤ B i j := (abs_nonneg _).trans (hM i j)
  calc |(M *ᵥ v) x| ≤ ∑ y, |M x y * v y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, B x y * ‖v‖ := Finset.sum_le_sum fun y _ => by
      rw [abs_mul]
      exact mul_le_mul (hM x y) (norm_le_pi_norm v y) (abs_nonneg _) (hB x y)
    _ = (∑ y, B x y) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun x => ∑ y, B x y) (fun _ _ => Finset.sum_nonneg fun _ _ => hB _ _) (Finset.mem_univ x)) (norm_nonneg v)

end Matrices

variable {N : ℕ} [NeZero N]

/-! ### The mean and the covariance at the length `r` -/

/-- `0 ≤ G_r(k)(x,y) ≤ G_r(0)(x,y)`. -/
private theorem cov_bounds {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam r : ℝ} (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (k : TorusField N) (x y : TorusSite N) :
    0 ≤ fieldCov (torusCutLaw N ε g lam r k) x y ∧ fieldCov (torusCutLaw N ε g lam r k) x y ≤ pairMoment (torusCutLaw N ε g lam r 0) x y :=
  (arbitraryFieldCovariance (TorusSite N) g (-lam) _ k hgb (isFerromagnetic_torusMatrix_cut hε lam hr)).2.2 x y

/-- The mean `m_r` grows at most linearly. -/
private theorem abs_mean_le {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam r : ℝ} (hgb : IsFerroParam g (-lam)) (hr : 0 < r) (k : TorusField N) (x : TorusSite N) :
    |fieldMean (torusCutLaw N ε g lam r k) x| ≤
      ‖fieldMean (torusCutLaw N ε g lam r 0)‖ + (∑ x, ∑ y, pairMoment (torusCutLaw N ε g lam r 0) x y) * ‖k‖ := by
  let m : ℝ → ℝ := fun t => fieldMean (torusCutLaw N ε g lam r (t • k)) x
  let m' : ℝ → ℝ := fun t => (Matrix.of (fieldCov (torusCutLaw N ε g lam r (t • k))) *ᵥ k) x
  have hd (t : ℝ) : HasDerivAt m (m' t) t := by
    have h1 := (fieldDerivatives (TorusSite N) g (-lam) _ (t • k) k hgb (isFerromagnetic_torusMatrix_cut hε lam hr).1).2.1 x
    have h2 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h3 := HasDerivAt.comp_of_eq t h1 h2 (sub_self t).symm
    rw [mul_one] at h3
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [m, Function.comp_apply, ← add_smul, add_sub_cancel]
    rfl
  have hb (t : ℝ) : ‖m' t‖ ≤ (∑ x, ∑ y, pairMoment (torusCutLaw N ε g lam r 0) x y) * ‖k‖ :=
    abs_mulVec_le (B := Matrix.of (pairMoment (torusCutLaw N ε g lam r 0)))
      (fun x y => (abs_of_nonneg (cov_bounds hε hgb hr _ x y).1).trans_le (cov_bounds hε hgb hr _ x y).2) k x
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.mem_univ 0) (Set.mem_univ 1)
  simp only [m, sub_zero, norm_one, mul_one, one_smul, zero_smul, Real.norm_eq_abs] at h
  have h0 : |fieldMean (torusCutLaw N ε g lam r 0) x| ≤ ‖fieldMean (torusCutLaw N ε g lam r 0)‖ := norm_le_pi_norm (fieldMean (torusCutLaw N ε g lam r 0)) x
  have h1 := abs_sub_abs_le_abs_sub (fieldMean (torusCutLaw N ε g lam r k) x) (fieldMean (torusCutLaw N ε g lam r 0) x)
  linarith

/-! ### The formula and the derivatives -/

/-- `U(k) = ½⟨k - h, D⁻¹(k - h)⟩ + c - log Z_r(k)`. -/
private theorem observationEnergy_eq {g : ℝ≥0∞} (hg : 0 < g) (ε lam r : ℝ) (R : ℝ≥0∞) (h : TorusField N) (hS : (torusWindowMatrix N ε r R).PosDef) :
    ∃ c : ℝ, Phi44Eps.observationEnergy N ε g lam r R h = fun k => ((k - h) ⬝ᵥ ((torusWindowMatrix N ε r R)⁻¹ *ᵥ (k - h)) / 2 + c) - torusLogZ N ε g lam r k := by
  have hdet : 0 < ((2 * Real.pi) • torusWindowMatrix N ε r R).det := (hS.smul (by positivity : (0 : ℝ) < 2 * Real.pi)).det_pos
  refine ⟨Real.log (torusZTop N ε g lam R h) - Real.log (√((2 * Real.pi) • torusWindowMatrix N ε r R).det)⁻¹, funext fun k => ?_⟩
  have hZ := torusZ_pos hg ε lam r k
  have hZ' := torusZTop_pos hg ε lam R h
  rw [Phi44Eps.observationEnergy, gaussianDensity, Real.log_mul (div_pos hZ hZ').ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_div hZ.ne' hZ'.ne', Real.log_exp, torusLogZ]
  ring

private theorem contDiff_quadratic (S : Matrix (TorusSite N) (TorusSite N) ℝ) (h : TorusField N) (c : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n fun k : TorusField N => (k - h) ⬝ᵥ (S *ᵥ (k - h)) / 2 + c := by
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  fun_prop

end ObsEnergy

open ObsEnergy

/-- **The energy of an observation** (`Phi44Eps.ObservationEnergy.Stmt`, lines 6032–6040, 6135–6146, 7568–7577, 8100–8107). -/
theorem observationEnergy : Phi44Eps.ObservationEnergy.Stmt := by
  intro N _ ε g lam R h r hε hε5 hgb _ hr hrR
  have hε1 : ε < 1 := by linarith
  have hεI : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε, hε5⟩
  have hg := hgb.1
  have hS : (torusWindowMatrix N ε r R).PosDef := torusWindowMatrix_posDef hε hε1 hr hrR
  have hnn := torusWindowMatrix_nonneg (N := N) hε hε1 hr hrR
  have hlaw := torusObsLaw_eq_gibbsMeasure hg ε lam r R h hS
  obtain ⟨hZ, hZd, -⟩ := torusPartitionFunction N ε g lam r hε hε5 hgb hr
  obtain ⟨c, hU⟩ := observationEnergy_eq hg ε lam r R h hS
  set D := torusWindowMatrix N ε r R with hD
  set U := Phi44Eps.observationEnergy N ε g lam r R h with hUdef
  have hsmooth : ContDiff ℝ ∞ U := by
    rw [hU]
    exact (contDiff_quadratic _ h c).sub hZ
  have hgrad (k : TorusField N) : spinGradient U k = D⁻¹ *ᵥ (k - h) - fieldMean (torusCutLaw N ε g lam r k) := by
    rw [← OrnsteinUhlenbeck.spinGradient_quadratic hS.inv h c k, ← (hZd k).2.2.1, hU]
    funext x
    simp only [spinGradient, Pi.sub_apply]
    rw [fderiv_fun_sub ((contDiff_quadratic _ h c).differentiable one_ne_zero k) (hZ.differentiable (by simp) k), sub_apply]
  have hsymm : (D⁻¹)ᵀ = D⁻¹ := by simpa using hS.inv.isHermitian.eq
  have hhess (k : TorusField N) : spinHessian U k = D⁻¹ - Matrix.of (fieldCov (torusCutLaw N ε g lam r k)) := by
    rw [← (hZd k).2.2.2]
    ext x y
    have e : (fun ψ => spinGradient U ψ y) = fun ψ => ∑ z, D⁻¹ y z * (ψ z - h z) - spinGradient (torusLogZ N ε g lam r) ψ y := by
      funext ψ
      rw [hgrad, ← (hZd ψ).2.2.1]
      rfl
    have h1 : HasFDerivAt (fun ψ : TorusField N => ∑ z, D⁻¹ y z * (ψ z - h z))
        (∑ z, D⁻¹ y z • (ContinuousLinearMap.proj z : TorusField N →L[ℝ] ℝ)) k :=
      HasFDerivAt.fun_sum fun z _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite N => ℝ) z).hasFDerivAt.sub_const (h z)).const_mul _
    have h2 : DifferentiableAt ℝ (fun ψ => spinGradient (torusLogZ N ε g lam r) ψ y) k :=
      (((hZ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable one_ne_zero) k
    rw [spinHessian, e, fderiv_fun_sub h1.differentiableAt h2, h1.fderiv, sub_apply, Matrix.sub_apply, spinHessian]
    congr 1
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x (fun z _ hz => by rw [Pi.single_eq_of_ne hz, mul_zero]) (by simp), Pi.single_eq_same, mul_one, ← Matrix.transpose_apply (D⁻¹), hsymm]
  set G₀ : Matrix (TorusSite N) (TorusSite N) ℝ := Matrix.of (pairMoment (torusCutLaw N ε g lam r 0)) with hG₀
  have hG (k : TorusField N) (x y : TorusSite N) : |(Matrix.of (fieldCov (torusCutLaw N ε g lam r k)) : Matrix _ _ ℝ) x y| ≤ G₀ x y :=
    (abs_of_nonneg (cov_bounds hεI hgb hr k x y).1).trans_le (cov_bounds hεI hgb hr k x y).2
  have hG₀' (x y : TorusSite N) : 0 ≤ G₀ x y := (abs_nonneg _).trans (hG 0 x y)
  refine ⟨hS, hnn, ⟨contDiff_infty.mp hsmooth 2, ⟨∑ x, ∑ y, G₀ x y, fun k => ?_⟩, ?_, ?_, fun p => ?_⟩, hsmooth, hlaw, fun k => ⟨hgrad k, hhess k, fun x y hxy => ?_⟩⟩
  · -- `∂²U ≥ -∑G_r(0)`
    rw [hhess k]
    have e : D⁻¹ - Matrix.of (fieldCov (torusCutLaw N ε g lam r k)) - -(∑ x, ∑ y, G₀ x y) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) =
        D⁻¹ + ((∑ x, ∑ y, G₀ x y) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) - Matrix.of (fieldCov (torusCutLaw N ε g lam r k))) := by
      rw [neg_smul]
      abel
    rw [e]
    refine hS.inv.posSemidef.add (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun d => ?_)
    · have hc : (Matrix.of (fieldCov (torusCutLaw N ε g lam r k)))ᵀ = Matrix.of (fieldCov (torusCutLaw N ε g lam r k)) := by
        ext x y
        exact covariance_comm _ _
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hc]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      exact sub_nonneg.mpr (quadratic_le (hG k) d)
  · -- the growth of the gradient
    set A := ∑ x, ∑ y, |D⁻¹ x y| with hA
    set K := ∑ x, ∑ y, G₀ x y with hK
    set M := ‖fieldMean (torusCutLaw N ε g lam r 0)‖ with hM
    have hA0 : 0 ≤ A := by positivity
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hG₀' x y
    have hM0 : 0 ≤ M := norm_nonneg _
    refine ⟨A * (1 + ‖h‖) + M + K, 1, fun k => ?_⟩
    have hk := norm_nonneg k
    have hh := norm_nonneg h
    rw [hgrad k, pow_one]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    have h1 : |(D⁻¹ *ᵥ (k - h)) x| ≤ A * (‖k‖ + ‖h‖) :=
      (abs_mulVec_le (B := Matrix.of fun x y => |D⁻¹ x y|) (fun _ _ => le_rfl) (k - h) x).trans (mul_le_mul_of_nonneg_left (norm_sub_le k h) hA0)
    have h2 : |fieldMean (torusCutLaw N ε g lam r k) x| ≤ M + K * ‖k‖ := abs_mean_le hεI hgb hr k x
    calc ‖(D⁻¹ *ᵥ (k - h) - fieldMean (torusCutLaw N ε g lam r k)) x‖ ≤ |(D⁻¹ *ᵥ (k - h)) x| + |fieldMean (torusCutLaw N ε g lam r k) x| := abs_sub _ _
      _ ≤ A * (‖k‖ + ‖h‖) + (M + K * ‖k‖) := add_le_add h1 h2
      _ ≤ (A * (1 + ‖h‖) + M + K) * (1 + ‖k‖) := by
        nlinarith only [mul_nonneg hA0 (mul_nonneg hh hk), mul_nonneg hM0 hk, hA0, hK0]
  · -- the total mass
    rw [← hlaw, torusObsLaw_eq_map]
    have hμ : IsProbabilityMeasure (torusCutLawTop N ε g lam R h) := isProbabilityMeasure_ferroLaw hg _ _ _
    have hν := isGaussian_centredGaussian (torusWindowMatrix N ε r R)
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  · rw [← hlaw]
    exact integrable_norm_pow_torusObsLaw hg ε lam r R h p
  · -- the order
    rw [hhess k, Matrix.mul_sub, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit), Matrix.sub_apply, Matrix.one_apply_ne hxy, zero_sub, neg_nonpos]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hnn x z) (cov_bounds hεI hgb hr k z y).1

/-- **The law of an observation has a density** (`Phi44Eps.ObservationLawDensity.Stmt`, line 9257). -/
theorem observationLawDensity : Phi44Eps.ObservationLawDensity.Stmt := by
  intro N _ ε g lam r hε hε5 hgb hr
  rw [(observationEnergy N ε g lam ⊤ 0 r hε hε5 hgb ⟨ENNReal.zero_lt_top, fun _ => rfl⟩ hr ENNReal.ofReal_lt_top).2.2.2.2.1]
  exact withDensity_absolutelyContinuous _ _

end Phi44Eps.Proofs
