module

public import Phi44Eps.Statements.Foundations.FndB.Energies
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Phi44Eps.Proofs.Foundations.Partition.Family
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The partition function on the torus

Paper `paper/phi44eps.tex`, lines 199–210 and 5877. The target is `torusPartitionFunction`. With `J_R = -(A + lam + D_R)` and the integrals `I_F` of `Partition/Family.lean`,
`Z_R(h) = I_1(J_R,h) / I_1(J_∞,0)` and `Z_R(h) E_{R,h}[F] = I_F(J_R,h) / I_1(J_∞,0)`. The derivatives in `h` multiply `F` by spins. The derivative in `R` multiplies `F` by
`-½⟨φ,(∂_R D_R)φ⟩`, and `-R ∂_R D_R = α d_R K_R` (line 201), which is proved here on the torus.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

namespace Phi44Eps.Proofs

namespace Partition

/-! ### The derivative of `D_R` on the torus -/

/-- `-R ∂_R D_R = α d_R K_R` on the torus (line 201). -/
theorem hasDerivAt_torusCutKernel (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {R : ℝ} (hR : 0 < R) (x : TorusSite N) :
    HasDerivAt (fun r => torusCutKernel N ε r x) (-(alphaExp ε * cutMass ε R * torusSmoothingKernel N R x) / R) R := by
  have hα : alphaExp ε = 2 * (alphaExp ε / 2) := by ring
  set β := alphaExp ε / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef, alphaExp]; linarith
  have hβ1 : β < 1 := by rw [hβdef, alphaExp]; linarith
  have hG : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hR2 : 0 < R ^ 2 := by positivity
  have hcont : Continuous fun t => torusHeatKernel N t x := by
    unfold torusHeatKernel torusLaplaceKernel
    fun_prop
  have hle {t : ℝ} (ht : 0 ≤ t) : torusHeatKernel N t x ≤ 1 := by
    rw [← Kernels.sum_torusHeatKernel N t]
    exact Finset.single_le_sum (f := torusHeatKernel N t) (fun y _ => Kernels.torusHeatKernel_nonneg N ht y) (Finset.mem_univ x)
  have hint (a : ℝ) (ha : 0 < a) : IntegrableOn (fun t => torusHeatKernel N t x * t ^ (-1 - β)) (Ioi a) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - β) (by linarith) ha)
      (hcont.measurable.mul (by fun_prop)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
    have ht0 : 0 < t := ha.trans ht
    have hp : 0 ≤ t ^ (-1 - β) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (Kernels.torusHeatKernel_nonneg N ht0.le x) hp)]
    exact mul_le_of_le_one_left hp (hle ht0.le)
  have hc : ContinuousOn (fun t => torusHeatKernel N t x * t ^ (-1 - β)) (Ioi 0) := fun t ht =>
    (hcont.continuousAt.mul (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht)))).continuousWithinAt
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by simpa using hasDerivAt_pow 2 R
  have h := HasDerivAt.comp (h := fun r : ℝ => r ^ 2) R (Kernels.hasDerivAt_integral_Ioi hc hint hR2) hsq
  refine (h.const_mul (subordConst ε)).congr_deriv ?_
  have hp : (R ^ 2) ^ (-1 - β) = R ^ (-(2 * β)) / R ^ 2 := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, show ((2 : ℕ) : ℝ) * (-1 - β) = -(2 * β) - (2 : ℕ) by push_cast; ring,
      Real.rpow_sub_natCast hR.ne', Real.rpow_natCast]
  rw [hp, subordConst, cutMass, torusSmoothingKernel, ← hβdef, hα]
  field_simp

/-! ### The gradient and the Hessian of the integrals -/

section General

private theorem fderiv_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E → ℝ} {A' B' : E →L[ℝ] ℝ} {h : E}
    (hA : HasFDerivAt A A' h) (hB : HasFDerivAt B B' h) (hne : B h ≠ 0) (v : E) :
    fderiv ℝ (fun k => A k / B k) h v = (A' v * B h - A h * B' v) / B h ^ 2 := by
  have hq : DifferentiableAt ℝ (fun k => A k / B k) h := by
    simp only [div_eq_mul_inv]
    exact hA.differentiableAt.fun_mul (hB.differentiableAt.fun_inv hne)
  have hline : HasDerivAt (fun t : ℝ => h + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add h
  have h0 : h = h + (0 : ℝ) • v := by simp
  have h1 := hA.comp_hasDerivAt_of_eq 0 hline h0
  have h2 := hB.comp_hasDerivAt_of_eq 0 hline h0
  have h3 := h1.fun_div h2 (by simpa using hne)
  have h4 := hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0
  simpa using h4.unique h3

variable {X : Type*} [Fintype X] [DecidableEq X] {g : ℝ≥0∞}

private theorem spinGradient_ferroIntegral (hg : 0 < g) (b : ℝ) {F : (X → ℝ) → ℝ} (hF : QuadBounded F) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    fderiv ℝ (ferroIntegral g b F J) h (Pi.single x 1) = ferroIntegral g b (fun φ => F φ * φ x) J h := by
  rw [(hasFDerivAt_ferroIntegral hg b hF J h).fderiv]
  simp [_root_.sum_apply, Pi.single_apply]

omit [DecidableEq X] in
private theorem ferroIntegral_one_pos (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : 0 < ferroIntegral g b (fun _ => 1) J h := by
  simpa only [ferroIntegral, one_mul] using integral_exp_ferroExponent_pos hg b J h

omit [DecidableEq X] in
private theorem integral_eq_ferroIntegral (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    ∫ φ, F φ ∂ferroLaw g b J h = ferroIntegral g b F J h / ferroIntegral g b (fun _ => 1) J h := by
  simp only [integral_ferroLaw hg, ferroIntegral, one_mul]

/-- `∂² (c I_F)` multiplies `F` by two spins. -/
private theorem spinHessian_ferroIntegral (hg : 0 < g) (b c : ℝ) {F : (X → ℝ) → ℝ} (hF : QuadBounded F) (J : Matrix X X ℝ) (h : X → ℝ) (x y : X) :
    spinHessian (fun k => ferroIntegral g b F J k / c) h x y = ferroIntegral g b (fun φ => F φ * φ y * φ x) J h / c := by
  have hd {G : (X → ℝ) → ℝ} (hG : QuadBounded G) (k : X → ℝ) (z : X) :
      fderiv ℝ (fun k => ferroIntegral g b G J k / c) k (Pi.single z 1) = ferroIntegral g b (fun φ => G φ * φ z) J k / c := by
    simp only [div_eq_mul_inv]
    rw [fderiv_mul_const (hasFDerivAt_ferroIntegral hg b hG J k).differentiableAt, smul_apply, spinGradient_ferroIntegral hg b hG, smul_eq_mul,
      mul_comm]
  unfold spinHessian spinGradient
  simp only [hd hF]
  exact hd (quadBounded_mul_apply hF y) h x

private theorem spinGradient_log (hg : 0 < g) (b : ℝ) {c : ℝ} (hc : c ≠ 0) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    spinGradient (fun k => Real.log (ferroIntegral g b (fun _ => 1) J k / c)) h x =
      ferroIntegral g b (fun φ => φ x) J h / ferroIntegral g b (fun _ => 1) J h := by
  have hpos := ferroIntegral_one_pos hg b J
  have he : (fun k => Real.log (ferroIntegral g b (fun _ => 1) J k / c)) =
      fun k => Real.log (ferroIntegral g b (fun _ => 1) J k) - Real.log c :=
    funext fun k => Real.log_div (hpos k).ne' hc
  have hd := (hasFDerivAt_ferroIntegral hg b quadBounded_one J h).differentiableAt
  rw [spinGradient, he, fderiv_sub_const, fderiv.log hd (hpos h).ne', smul_apply, spinGradient_ferroIntegral hg b quadBounded_one, smul_eq_mul,
    inv_mul_eq_div]
  simp only [one_mul]

private theorem spinHessian_log (hg : 0 < g) (b : ℝ) {c : ℝ} (hc : c ≠ 0) (J : Matrix X X ℝ) (h : X → ℝ) (x y : X) :
    spinHessian (fun k => Real.log (ferroIntegral g b (fun _ => 1) J k / c)) h x y = fieldCov (ferroLaw g b J h) x y := by
  have hpos := (ferroIntegral_one_pos hg b J h).ne'
  have hy : QuadBounded fun φ : X → ℝ => φ y := by simpa only [one_mul] using quadBounded_mul_apply (quadBounded_one (X := X)) y
  have hb (z : X) : ExpBounded fun φ : X → ℝ => φ z := by
    refine ⟨1, fun φ => ?_⟩
    have h1 : |φ z| ≤ ∑ w, |φ w| := Finset.single_le_sum (f := fun w => |φ w|) (fun w _ => abs_nonneg _) (Finset.mem_univ z)
    linarith [Real.add_one_le_exp (1 * ∑ w, |φ w|)]
  have hyD := hasFDerivAt_ferroIntegral hg b hy J h
  have h1D := hasFDerivAt_ferroIntegral hg b (quadBounded_one (X := X)) J h
  have hgrad : (fun k => spinGradient (fun k => Real.log (ferroIntegral g b (fun _ => 1) J k / c)) k y) =
      fun k => ferroIntegral g b (fun φ => φ y) J k / ferroIntegral g b (fun _ => 1) J k :=
    funext fun k => spinGradient_log hg b hc J k y
  rw [spinHessian, hgrad, fderiv_div_apply hyD h1D hpos, ← hyD.fderiv, ← h1D.fderiv, spinGradient_ferroIntegral hg b hy,
    spinGradient_ferroIntegral hg b quadBounded_one, fieldCov,
    covariance_ferroLaw hg b J h (continuous_apply x) (hb x) (continuous_apply y) (hb y)]
  simp only [integral_eq_ferroIntegral hg, mul_comm (_ : ℝ) (_ : ℝ)]
  field_simp

end General

/-! ### The torus -/

/-- `Z_R(h) = I_1(J_R,h) / I_1(J_∞,0)`. -/
private theorem torusZ_eq (N : ℕ) [NeZero N] (ε : ℝ) {g : ℝ≥0∞} (hg : 0 < g) (lam R : ℝ) (h : TorusField N) :
    torusZ N ε g lam R h = ferroIntegral g (-lam) (fun _ => 1) (torusMatrix N ε lam (torusCutKernel N ε R)) h /
      ferroIntegral g (-lam) (fun _ => 1) (torusMatrix N ε lam 0) 0 := by
  unfold torusZ tiltPartition torusLaw
  rw [integral_eq_ferroIntegral hg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [one_mul]
  rw [← Real.exp_add]
  congr 1
  simp only [ferroExponent, torusMatrix, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [add_right_comm, ← add_div, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change -torusCutKernel N ε R (x - y) * φ x * φ y + _ = _
  ring

/-- `Z_R(h) E_{R,h}[F] = I_F(J_R,h) / I_1(J_∞,0)`. -/
private theorem torusZ_mul_integral (N : ℕ) [NeZero N] (ε : ℝ) {g : ℝ≥0∞} (hg : 0 < g) (lam R : ℝ) (F : TorusField N → ℝ) (h : TorusField N) :
    torusZ N ε g lam R h * ∫ φ, F φ ∂torusCutLaw N ε g lam R h =
      ferroIntegral g (-lam) F (torusMatrix N ε lam (torusCutKernel N ε R)) h / ferroIntegral g (-lam) (fun _ => 1) (torusMatrix N ε lam 0) 0 := by
  have h1 := (ferroIntegral_one_pos hg (-lam) (torusMatrix N ε lam (torusCutKernel N ε R)) h).ne'
  rw [torusZ_eq N ε hg, torusCutLaw, torusLaw, integral_eq_ferroIntegral hg]
  field_simp

end Partition

open Partition

/-- **The partition function on a torus** (`Phi44Eps.TorusPartitionFunction.Stmt`, lines 199–210, 5877): the derivatives of `log Z_R` in the field are the mean and the
covariance, and `Z_R` and the unnormalised means solve the heat equation e.heatflow in the length. -/
theorem torusPartitionFunction : Phi44Eps.TorusPartitionFunction.Stmt := by
  intro N _ ε g lam R hε hε5 hgb hR
  have hg := hgb.1
  have hc := ferroIntegral_one_pos hg (-lam) (torusMatrix N ε lam 0) 0
  have hpos := ferroIntegral_one_pos hg (-lam) (torusMatrix N ε lam (torusCutKernel N ε R))
  have hlog : torusLogZ N ε g lam R = fun k => Real.log (ferroIntegral g (-lam) (fun _ => 1) (torusMatrix N ε lam (torusCutKernel N ε R)) k /
      ferroIntegral g (-lam) (fun _ => 1) (torusMatrix N ε lam 0) 0) := funext fun k => by rw [torusLogZ, torusZ_eq N ε hg]
  refine ⟨?_, fun h => ⟨?_, isProbabilityMeasure_ferroLaw hg _ _ h, ?_, ?_⟩, fun F hFm hFb => ?_⟩
  · rw [hlog]
    exact ((contDiff_ferroIntegral hg _ quadBounded_one _).div_const _).log fun k => (div_pos (hpos k) hc).ne'
  · rw [torusZ_eq N ε hg]
    exact div_pos (hpos h) hc
  · rw [hlog]
    funext x
    rw [spinGradient_log hg _ hc.ne', fieldMean, torusCutLaw, torusLaw, integral_eq_ferroIntegral hg]
  · rw [hlog]
    ext x y
    exact spinHessian_log hg _ hc.ne' _ h x y
  · have hF := quadBounded_of_norm hFm hFb
    simp only [torusZ_mul_integral N ε hg]
    refine ⟨fun h => integrable_ferroLaw_of_quadBounded hg _ hF _ h, (contDiff_ferroIntegral hg _ hF _).div_const _, fun h => ?_⟩
    have hJ (x y : TorusSite N) : HasDerivAt (fun r => torusMatrix N ε lam (torusCutKernel N ε r) x y)
        (alphaExp ε * cutMass ε R * torusSmoothingKernel N R (x - y) / R) R :=
      (((hasDerivAt_torusCutKernel N hε (by linarith) hR (x - y)).const_add _).fun_neg).congr_deriv (by ring)
    refine ((hasDerivAt_ferroIntegral_matrix hg (-lam) hF (J' := fun x y => alphaExp ε * cutMass ε R * torusSmoothingKernel N R (x - y) / R)
      hJ h).div_const _).congr_deriv ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [spinHessian_ferroIntegral hg _ _ hF]
    simp only [mul_right_comm (F _)]
    field_simp

end Phi44Eps.Proofs
