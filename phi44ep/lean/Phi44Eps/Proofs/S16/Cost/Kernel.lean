module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Phi44Eps.Statements.S9.ObservationBounds
public import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.MobilityBounds.HeatSums
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S9.Tangent.Flow
import Phi44Eps.Proofs.S9.Tangent.Kernel
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The kernel of the growth of the cost

Paper `paper/phi44eps.tex`, lines 6525–6540. The kernel `Q = e^{(R²-r²)Δ/2} Π_{r,R}` is nonnegative and has the range `R`: `∑ₓ e^{c|x|/R}Q(x) ≤ C j` with `j = ∑ₓ Q(x) = exp(∫_r^R α d_uχ_u du/u)` (`exists_kernel_bound`), and
`j ≤ (R/r)^{α(1+C₁ḡ)}` if `d_uχ_u ≤ 1 + C₁ḡ` (`mass_le_rpow`). The size `ς_{R,y}(h)` is at most `C e^{c|x-y|/R}ς_{R,x}(h)` (`exists_size_shift`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.CostBounds

open MobilityBounds

/-- The weighted sum of the heat kernel, also for times smaller than one. -/
private theorem heat_mass_le (N : ℕ) [NeZero N] {a t : ℝ} (ht : 0 ≤ t) (ha0 : 0 ≤ a) (ha : a * √(t + 1) ≤ 1) : mass a (heat N t) ≤ momentConst * momentConst := by
  have hC := momentConst_pos
  have ha1 : a * √1 ≤ 1 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) ha0).trans ha
  have h1 := heat_moment_le N le_rfl ha1
  have h2 := heat_moment_le N (show (1 : ℝ) ≤ t + 1 by linarith) ha
  have hp (x : TorusSite N) : 0 ≤ torusHeatKernel N 1 x := Kernels.torusHeatKernel_nonneg N zero_le_one x
  have hq (x : TorusSite N) : 0 ≤ torusHeatKernel N t x := Kernels.torusHeatKernel_nonneg N ht x
  -- `∑ e^{-a|y|}p_1(y) ≥ 1/C`
  have h3 : momentConst⁻¹ ≤ ∑ y : TorusSite N, Real.exp (-(a * torusNorm y)) * torusHeatKernel N 1 y := by
    have h4 (y : TorusSite N) : 2 * momentConst⁻¹ * torusHeatKernel N 1 y - momentConst⁻¹ ^ 2 * (Real.exp (a * torusNorm y) * torusHeatKernel N 1 y) ≤
        Real.exp (-(a * torusNorm y)) * torusHeatKernel N 1 y := by
      have h5 : 2 * momentConst⁻¹ - momentConst⁻¹ ^ 2 * Real.exp (a * torusNorm y) ≤ Real.exp (-(a * torusNorm y)) := by
        have h6 := Real.exp_pos (a * torusNorm y)
        rw [Real.exp_neg]
        have h7 : (Real.exp (a * torusNorm y))⁻¹ - (2 * momentConst⁻¹ - momentConst⁻¹ ^ 2 * Real.exp (a * torusNorm y)) =
            (Real.exp (a * torusNorm y))⁻¹ * (1 - momentConst⁻¹ * Real.exp (a * torusNorm y)) ^ 2 := by
          field_simp
          ring
        have h8 : 0 ≤ (Real.exp (a * torusNorm y))⁻¹ * (1 - momentConst⁻¹ * Real.exp (a * torusNorm y)) ^ 2 := by positivity
        linarith
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right h5 (hp y))
      ring
    refine le_trans ?_ (Finset.sum_le_sum fun y _ => h4 y)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Kernels.sum_torusHeatKernel]
    have h9 := mul_le_mul_of_nonneg_left h1 (sq_nonneg momentConst⁻¹)
    have h10 : momentConst⁻¹ ^ 2 * momentConst = momentConst⁻¹ := by field_simp
    linarith
  -- `C ≥ ∑ e^{a|x|}p_{t+1}(x) ≥ ∑ e^{a|x|}p_t(x) ∑ e^{-a|y|}p_1(y)`
  have h4 : mass a (heat N t) * ∑ y : TorusSite N, Real.exp (-(a * torusNorm y)) * torusHeatKernel N 1 y ≤ momentConst := by
    refine le_trans ?_ h2
    have h5 (x : TorusSite N) : torusHeatKernel N (t + 1) x = ∑ y, torusHeatKernel N t (x - y) * torusHeatKernel N 1 y := by
      rw [add_comm, ← Kernels.torusHeatKernel_mul N 1 t x]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    have e : ∑ x, Real.exp (a * torusNorm x) * torusHeatKernel N (t + 1) x = ∑ y, ∑ x, Real.exp (a * torusNorm (x + y)) * (torusHeatKernel N t x * torusHeatKernel N 1 y) := by
      simp only [h5, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight y)]
      exact Finset.sum_congr rfl fun x _ => by rw [Equiv.coe_addRight, add_sub_cancel_right]
    rw [e, mass, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
    have h6 : Real.exp (a * torusNorm x) * Real.exp (-(a * torusNorm y)) ≤ Real.exp (a * torusNorm (x + y)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h7 := FiniteSet.torusNorm_add_le (x + y) (-y)
      rw [add_neg_cancel_right, ObsSize.torusNorm_neg] at h7
      nlinarith
    rw [heat_apply_zero]
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right h6 (mul_nonneg (hq x) (hp y)))
    ring
  have h5 : 0 ≤ mass a (heat N t) := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (heat_nonneg ht x 0)
  have h6 := (mul_le_mul_of_nonneg_left h3 h5).trans h4
  rwa [← div_eq_mul_inv, div_le_iff₀ hC] at h6

/-- The product of the heat kernel at the time `(R²-r²)/2` and a nonnegative convolution `P` of the range `R`. -/
private theorem heat_mul_kernel {N : ℕ} [NeZero N] {P : Matrix (TorusSite N) (TorusSite N) ℝ} (hP : IsConv P) (hP0 : ∀ x y, 0 ≤ P x y) {r R c D : ℝ} (hr : 2 ≤ r) (hrR : r ≤ R) (hc : 0 < c)
    (h2 : ∑ x, Real.exp (c * torusNorm x / R) * P x 0 ≤ D * ∑ x, P x 0) :
    IsConv (heat N ((R ^ 2 - r ^ 2) / 2) * P) ∧ (∀ x y, 0 ≤ (heat N ((R ^ 2 - r ^ 2) / 2) * P) x y) ∧ mass 0 (heat N ((R ^ 2 - r ^ 2) / 2) * P) = ∑ x, P x 0 ∧
      mass (min c 1 / R) (heat N ((R ^ 2 - r ^ 2) / 2) * P) ≤ momentConst * momentConst * (|D| + 1) * ∑ x, P x 0 := by
  have hR0 : 0 < R := by linarith
  have ht : 0 ≤ (R ^ 2 - r ^ 2) / 2 := by nlinarith
  have hH := isConv_heat (N := N) ((R ^ 2 - r ^ 2) / 2)
  have h8 : 0 ≤ ∑ x, P x 0 := Finset.sum_nonneg fun x _ => hP0 x 0
  refine ⟨hH.mul hP, fun x y => ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (heat_nonneg ht x z) (hP0 z y)
  · simp only [mass, zero_mul, Real.exp_zero, one_mul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    have h4 : ∑ x, heat N ((R ^ 2 - r ^ 2) / 2) x z = 1 := by
      rw [← Kernels.sum_torusHeatKernel N ((R ^ 2 - r ^ 2) / 2), ← Equiv.sum_comp (Equiv.addRight z)]
      exact Finset.sum_congr rfl fun x _ => by rw [hH, Equiv.coe_addRight, add_sub_cancel_right, heat_apply_zero]
    rw [h4, one_mul]
  · have ha0 : 0 ≤ min c 1 / R := div_nonneg (le_min hc.le zero_le_one) hR0.le
    have h5 : min c 1 / R * √((R ^ 2 - r ^ 2) / 2 + 1) ≤ 1 := by
      have h6 : √((R ^ 2 - r ^ 2) / 2 + 1) ≤ R := Real.sqrt_le_iff.2 ⟨hR0.le, by nlinarith⟩
      calc min c 1 / R * √((R ^ 2 - r ^ 2) / 2 + 1) ≤ 1 / R * R := mul_le_mul (div_le_div_of_nonneg_right (min_le_right _ _) hR0.le) h6 (Real.sqrt_nonneg _) (by positivity)
        _ = 1 := by field_simp
    have h7 : mass (min c 1 / R) P ≤ (|D| + 1) * ∑ x, P x 0 := by
      refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h2.trans (mul_le_mul_of_nonneg_right ((le_abs_self D).trans (by linarith)) h8))
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hP0 x 0)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (FiniteSet.torusNorm_nonneg x)) hR0.le
    have h9 : 0 ≤ mass (min c 1 / R) P := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hP0 x 0)
    rw [mul_assoc]
    exact (hH.mass_mul_le (fun x => heat_nonneg ht x 0) (fun x => hP0 x 0) ha0).trans (mul_le_mul (heat_mass_le N ht ha0 h5) h7 h9 (mul_pos momentConst_pos momentConst_pos).le)

/-- **The kernel `Q = e^{(R²-r²)Δ/2} Π_{r,R}`**: it is a nonnegative convolution of the range `R`. -/
theorem exists_kernel_bound {c₁ : ℝ} (hc₁ : 0 < c₁) (C₁ : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, 0 < D ∧ ∀ (M : ObsModel) (r R : ℝ), M.IsAdmissible → 2 ≤ r → r ≤ R →
    (∀ u ∈ Set.Icc r R, ∑ x, M.cov (.ofReal u) x 0 * Real.exp (8 * c₁ * torusNorm x / u) ≤ C₁ * u ^ M.α) →
    ∃ Q : M.Mat, Q = heat M.N ((R ^ 2 - r ^ 2) / 2) * chainPropagator M.N M.ε M.g M.lam r R ∧ (∀ x y, 0 ≤ chainPropagator M.N M.ε M.g M.lam r R x y) ∧
      IsConv Q ∧ (∀ x y, 0 ≤ Q x y) ∧ mass 0 Q = Real.exp (∫ u in r..R, M.α * M.d u * M.chi (.ofReal u) / u) ∧ mass (c / R) Q ≤ D * mass 0 Q := by
  obtain ⟨c, hc, D, h⟩ := chainTangentKernel (8 * c₁) (by positivity) C₁
  have hC := momentConst_pos
  refine ⟨min c 1, lt_min hc one_pos, momentConst * momentConst * (|D| + 1), by positivity, fun M r R hM hr hrR hG => ?_⟩
  have hr0 : 0 < r := by linarith
  have e {u : ℝ} (hu : 0 < u) (x : TorusSite M.N) : twoPoint (torusCutLaw M.N M.ε M.g M.lam u 0) x = M.cov (.ofReal u) x 0 := by
    rw [ObsModel.cov, ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hu, SourceTangent.fieldCov_zero_eq_twoPoint hM.param]
  obtain ⟨h1, h2, h3⟩ := h M.N M.ε M.g M.lam r R hM.ε_nonneg hM.ε_le hM.param (by linarith) hrR fun u hu => by
    refine (le_of_eq ?_).trans (hG u hu)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [e (hr0.trans_le hu.1), mul_comm]
  have hj : ∑ x, chainPropagator M.N M.ε M.g M.lam r R x 0 = Real.exp (∫ u in r..R, M.α * M.d u * M.chi (.ofReal u) / u) := by
    have e' (u : ℝ) (hu : u ∈ Set.uIcc r R) : alphaExp M.ε * cutMass M.ε u * (∑ x, twoPoint (torusCutLaw M.N M.ε M.g M.lam u 0) x) / u = M.α * M.d u * M.chi (.ofReal u) / u := by
      rw [Set.uIcc_of_le hrR] at hu
      rw [Finset.sum_congr rfl fun x _ => e (hr0.trans_le hu.1) x, ObsModel.α, ObsModel.d, ObsModel.chi]
    exact h3.trans (congrArg Real.exp (intervalIntegral.integral_congr e'))
  obtain ⟨k1, k2, k3, k4⟩ := heat_mul_kernel (fun x y => (h1 x y).2) (fun x y => (h1 x y).1) hr hrR hc h2
  exact ⟨_, rfl, fun x y => (h1 x y).1, k1, k2, k3.trans hj, k3 ▸ k4⟩

/-- `exp(∫_r^R α d_uχ_u du/u) ≤ (R/r)^{α b}` if `d_uχ_u ≤ b`. -/
theorem mass_le_rpow {M : ObsModel} (hM : M.IsAdmissible) {r R b : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hb : ∀ u ∈ Set.Icc r R, M.d u * M.chi (.ofReal u) ≤ b) :
    Real.exp (∫ u in r..R, M.α * M.d u * M.chi (.ofReal u) / u) ≤ (R / r) ^ (M.α * b) := by
  have hR := hr.trans_le hrR
  have hα := ObsSlopes.α_pos hM
  have h1 : ∫ u in r..R, M.α * M.d u * M.chi (.ofReal u) / u ≤ ∫ u in r..R, M.α * b * u⁻¹ := by
    have hc : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc r R) := continuousOn_id.inv₀ fun u hu => (hr.trans_le hu.1).ne'
    refine intervalIntegral.integral_mono_on hrR ?_ ?_ fun u hu => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hrR]
      have h2 (u : ℝ) (hu : u ∈ Set.Icc r R) : M.α * M.d u * M.chi (.ofReal u) / u = (∑ x, chainResponse M.N M.ε M.g M.lam u 0 x 0) / u := by
        have hu0 := hr.trans_le hu.1
        congr 1
        have e (z : TorusSite M.N) : fieldCov (torusCutLaw M.N M.ε M.g M.lam u 0) z 0 = M.cov (.ofReal u) z 0 := by
          rw [ObsModel.cov, ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hu0]
        simp only [chainResponse, e]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight z)]
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        rw [show ∑ x, torusSmoothingKernel M.N u x = 1 from Kernels.sum_torusHeatKernel M.N _, one_mul]
      refine ContinuousOn.congr ?_ h2
      refine ContinuousOn.div (continuousOn_finsetSum _ fun x _ => ?_) continuousOn_id fun u hu => (hr.trans_le hu.1).ne'
      exact ((Continuous.matrix_elem continuous_id x 0).comp_continuousOn
        (SourceTangent.continuousOn_response (N := M.N) (V := fun _ => 0) hM.ε_nonneg hM.ε_le hM.param hR continuousOn_const)).mono fun u hu => ⟨hr.trans_le hu.1, hu.2⟩
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hrR]
      exact continuousOn_const.mul hc
    · rw [mul_assoc, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb u hu) hα.le) (hr.trans_le hu.1).le
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr hR] at h1
  rw [Real.rpow_def_of_pos (div_pos hR hr), mul_comm (Real.log _)]
  exact Real.exp_le_exp.2 h1

/-- `ς_{R,y}(h) ≤ C e^{c|x-y|/R}ς_{R,x}(h)`, for every `c > 0`. -/
theorem exists_size_shift {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ (M : ObsModel) (R : ℝ) (h : M.Fld) (x y : TorusSite M.N), 0 < R →
    M.size R y h ≤ C * Real.exp (c / R * torusNorm (x - y)) * M.size R x h := by
  refine ⟨Real.exp 1 + c⁻¹, by positivity, fun M R h x y hR => ?_⟩
  have h1 := (obsSizeShift M.N M.ε R h y x hR).1
  have h2 : 0 ≤ M.size R x h := zero_le_one.trans (one_le_obsSize hR.le x h)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ h2)
  have e : torusNorm (y - x) = torusNorm (x - y) := by rw [← ObsSize.torusNorm_neg, neg_sub]
  rw [e]
  set z := torusNorm (x - y) / R with hz
  have hz0 : 0 ≤ z := div_nonneg (FiniteSet.torusNorm_nonneg _) hR.le
  have h3 : 1 ≤ Real.exp 1 + z := by linarith [Real.add_one_le_exp 1]
  have h4 : √(Real.log (Real.exp 1 + z)) ≤ Real.exp 1 + z := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h5 := Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 + z by linarith)
    nlinarith
  have h6 : c / R * torusNorm (x - y) = c * z := by rw [hz]; ring
  rw [h6]
  have h7 := Real.add_one_le_exp (c * z)
  have h8 : 1 ≤ Real.exp (c * z) := Real.one_le_exp (by positivity)
  have h9 : z ≤ c⁻¹ * Real.exp (c * z) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    linarith
  have h10 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos 1).le
  linarith

end Phi44Eps.Proofs.CostBounds
