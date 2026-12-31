module

public import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
public import Phi44Eps.Proofs.S16.MobilityBounds.HeatSums
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Mixture

/-!
# Weighted masses of `Σ_R` and of `e^{TΔ}(1 - Σ_R)`

Paper `paper/phi44eps.tex`, lines 6045, 6066 and 6074–6084.

* `mass_mobility_le`: `∑ₓ e^{a|x|} Σ_R(x) ≤ C` for `aR ≤ 1`, on every torus.
* `exists_defect_le`: for `2s₀ ≤ s ≤ R < ∞` and `s²/4 ≤ T ≤ s²/2` the kernel `q` of `e^{TΔ}(1 - Σ_R)` has `∑ₓ e^{a|x|} |q(x)| ≤ C (s₀/s)^α` for `aR ≤ 1/2`. The paper bounds the integrand in
  (e.obs.mixture) by `C(t/s)²` for `t ≤ s` and by a constant for `t ≥ s`. We do the same for `∑ₓ w(x) q(x)` with the weight `w(x) = e^{a|x|} sign q(x)`.
-/

public section

open Finset
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.MobilityBounds

variable {M : ObsModel}

/-- `Σ_R(x) = θ⁻¹ D_{s₀,R}(x)`. -/
theorem mobility_apply_zero (R : ℝ≥0∞) (x : TorusSite M.N) : M.mobility R x 0 = M.θ⁻¹ * torusWindowKernel M.N M.ε M.s₀ R x := by
  simp only [ObsModel.mobility, ObsModel.window, Matrix.smul_apply, torusWindowMatrix, sub_zero, smul_eq_mul]

theorem mobility_nonneg (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : .ofReal M.s₀ < R) (x y : TorusSite M.N) : 0 ≤ M.mobility R x y :=
  mul_nonneg (inv_nonneg.2 (ObsLaws.θ_pos hM).le) (ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hR x y)

/-- `∑ₓ e^{a|x|} Σ_R(x) ≤ C`. -/
theorem mass_mobility_le (hM : M.IsAdmissible) (h1 : 1 ≤ M.s₀) {R a : ℝ} (hR : M.s₀ ≤ R) (ha : 0 ≤ a) (haR : a * R ≤ 1) :
    mass a (M.mobility (.ofReal R)) ≤ momentConst := by
  have hθ := ObsLaws.θ_pos hM
  have hR0 : 0 < R := hM.s₀_pos.trans_le hR
  have h := sum_mul_window_le (N := M.N) hM.ε_nonneg hM.ε_le hM.s₀_pos hR (fun x => Real.exp (a * torusNorm x)) (A := momentConst) (B := 0) le_rfl fun t ht htR => by
    rw [zero_mul, add_zero]
    refine heat_moment_le M.N (by nlinarith) (le_trans (mul_le_mul_of_nonneg_left ?_ ha) haR)
    exact (Real.sqrt_le_sqrt htR).trans_eq (Real.sqrt_sq hR0.le)
  have hd : 0 ≤ cutMass M.ε R := Mobility.cutMass_nonneg (by linarith [hM.ε_le]) hR0
  calc mass a (M.mobility (.ofReal R)) = M.θ⁻¹ * ∑ x, Real.exp (a * torusNorm x) * torusWindowKernel M.N M.ε M.s₀ (.ofReal R) x := by
        rw [mass, mul_sum]
        exact sum_congr rfl fun x _ => by rw [mobility_apply_zero]; ring
    _ ≤ M.θ⁻¹ * (momentConst * M.θ) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (inv_nonneg.2 hθ.le)
        rw [mul_zero, zero_mul, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ momentConst_pos.le
        change M.θ - _ ≤ _
        linarith
    _ = momentConst := by field_simp

/-- **The weighted `ℓ¹` norm of `e^{TΔ}(1 - Σ_R)`** (lines 6074–6084). -/
theorem exists_defect_le : ∃ C : ℝ, 0 < C ∧ ∀ M : ObsModel, M.IsAdmissible → 1 ≤ M.s₀ → ∀ s R T a : ℝ, 2 * M.s₀ ≤ s → s ≤ R → s ^ 2 / 4 ≤ T → T ≤ s ^ 2 / 2 → 0 ≤ a → a * R ≤ 1 / 2 →
    ∑ x, Real.exp (a * torusNorm x) * |(heat M.N T * (1 - M.mobility (.ofReal R))) x 0| ≤ C * (M.s₀ / s) ^ M.α := by
  obtain ⟨C, hC, hdiff⟩ := exists_heat_diff_le
  refine ⟨2 * momentConst + 16 * C, by have := momentConst_pos; positivity, fun M hM h1 s R T a hs hR hT hT2 ha haR => ?_⟩
  have h0 := hM.s₀_pos
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have hθ := ObsLaws.θ_pos hM
  have hC0 := momentConst_pos
  set q : TorusField M.N := fun x => (heat M.N T * (1 - M.mobility (.ofReal R))) x 0 with hq
  let σ (x : TorusSite M.N) : ℝ := SignType.sign (q x)
  have hσ (x : TorusSite M.N) : |σ x| ≤ 1 := by
    simp only [σ]
    rcases SignType.trichotomy (SignType.sign (q x)) with h | h | h <;> simp [h]
  let w (x : TorusSite M.N) : ℝ := Real.exp (a * torusNorm x) * σ x
  have hw (x : TorusSite M.N) : |w x| ≤ Real.exp (a * torusNorm x) := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hσ x)
  -- the functional of the heat kernels
  let F (t : ℝ) : ℝ := ∑ x, w x * torusHeatKernel M.N t x
  have hT1 : 1 ≤ T := by nlinarith
  have hF (t : ℝ) (ht : 1 ≤ t) (hta : a * √t ≤ 1) : |F t| ≤ momentConst := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => ?_).trans (heat_moment_le M.N ht hta))
    have hp := Kernels.torusHeatKernel_nonneg M.N (zero_le_one.trans ht) x
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (hw x) hp
  have hsqrt (t : ℝ) (ht : t ≤ (2 * R) ^ 2) : a * √t ≤ 1 := by
    have h2 : √t ≤ 2 * R := (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_sq (by positivity))
    have := mul_le_mul_of_nonneg_left h2 ha
    linarith
  have hFT := hF T hT1 (hsqrt T (by nlinarith))
  have hF1 (t : ℝ) (ht : 0 < t) (hts : t ≤ s ^ 2) : -F (T + t) ≤ -F T + 4 * C / s ^ 2 * t := by
    have h2 := hdiff M.N (s / 2) T t (by linarith) (by linarith [show (s / 2) ^ 2 = s ^ 2 / 4 by ring]) (by linarith [show 4 * (s / 2) ^ 2 = s ^ 2 by ring, sq_nonneg s]) ht.le
      (by linarith [show 4 * (s / 2) ^ 2 = s ^ 2 by ring])
    have h3 : F T - F (T + t) ≤ ∑ x : TorusSite M.N, Real.exp (torusNorm x / (s / 2)) * |torusHeatKernel M.N T x - torusHeatKernel M.N (T + t) x| := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((hw x).trans (Real.exp_le_exp.2 ?_)) (abs_nonneg _)
      rw [le_div_iff₀ (by positivity)]
      have h4 : a * s ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hR ha).trans haR
      have := mul_le_mul_of_nonneg_right h4 (FiniteSet.torusNorm_nonneg x)
      linarith [FiniteSet.torusNorm_nonneg x]
    have h5 : C * (t / (s / 2) ^ 2) = 4 * C / s ^ 2 * t := by field_simp; ring
    linarith
  have hF2 (t : ℝ) (ht : 0 < t) (htR : t ≤ R ^ 2) : -F (T + t) ≤ momentConst + 0 * t := by
    have h2 := (neg_le_abs _).trans (hF (T + t) (by linarith) (hsqrt _ (by nlinarith)))
    linarith
  -- the functional of the windows
  let w' (y : TorusSite M.N) : ℝ := -∑ x, w x * torusHeatKernel M.N T (x - y)
  have hw' (t : ℝ) : ∑ y, w' y * torusHeatKernel M.N t y = -F (T + t) := by
    simp only [w', neg_mul, sum_neg_distrib, sum_mul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [add_comm T t, ← Kernels.torusHeatKernel_mul M.N t T x, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have hs1 : M.s₀ ≤ s := by linarith
  have e1 := sum_mul_window_le (N := M.N) hM.ε_nonneg hM.ε_le h0 hs1 w' (A := -F T) (B := 4 * C / s ^ 2) (by positivity) fun t ht hts => by
    rw [hw']
    exact hF1 t ((by positivity : 0 < M.s₀ ^ 2).trans ht) hts
  have e2 := sum_mul_window_le (N := M.N) hM.ε_nonneg hM.ε_le hs0 hR w' (A := momentConst) (B := 0) le_rfl fun t ht hts => by
    rw [hw']
    exact hF2 t ((by positivity : 0 < s ^ 2).trans ht) hts
  have hdR : 0 ≤ cutMass M.ε R := Mobility.cutMass_nonneg (by linarith [hM.ε_le]) hR0
  have hds : 0 ≤ cutMass M.ε s := Mobility.cutMass_nonneg (by linarith [hM.ε_le]) hs0
  have e3 : ∑ y, w' y * torusWindowKernel M.N M.ε M.s₀ (.ofReal R) y ≤ -F T * M.θ + (2 * momentConst + 16 * C) * M.d s := by
    have h2 : ∑ y, w' y * torusWindowKernel M.N M.ε M.s₀ (.ofReal R) y =
        ∑ y, w' y * torusWindowKernel M.N M.ε M.s₀ (.ofReal s) y + ∑ y, w' y * torusWindowKernel M.N M.ε s (.ofReal R) y := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [torusWindowKernel_ofReal _ _ _ hR0, torusWindowKernel_ofReal _ _ _ hs0, torusWindowKernel_ofReal _ _ _ hR0]
      ring
    rw [h2]
    refine (add_le_add e1 e2).trans ?_
    change -F T * (M.θ - M.d s) + 4 * (4 * C / s ^ 2) * (s ^ 2 * M.d s) + (momentConst * (M.d s - M.d R) + 4 * 0 * (R ^ 2 * M.d R)) ≤ _
    have h3 : 4 * (4 * C / s ^ 2) * (s ^ 2 * M.d s) = 16 * C * M.d s := by field_simp; ring
    have h4 : F T * M.d s ≤ momentConst * M.d s := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hFT) hds
    have h5 : 0 ≤ momentConst * M.d R := mul_nonneg hC0.le hdR
    rw [h3]
    linarith
  have e4 : ∑ x, w x * q x = F T + M.θ⁻¹ * ∑ y, w' y * torusWindowKernel M.N M.ε M.s₀ (.ofReal R) y := by
    have h2 (x : TorusSite M.N) : q x = torusHeatKernel M.N T x - M.θ⁻¹ * ∑ y, torusHeatKernel M.N T (x - y) * torusWindowKernel M.N M.ε M.s₀ (.ofReal R) y := by
      simp only [hq]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, heat_apply_zero, Matrix.mul_apply, mul_sum]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [mobility_apply_zero, heat, Matrix.circulant_apply]
      ring
    simp only [h2, mul_sub, sum_sub_distrib, w', neg_mul, sum_neg_distrib, mul_neg, ← sub_eq_add_neg]
    congr 1
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
  calc _ = ∑ x, w x * q x := sum_congr rfl fun x _ => by rw [mul_assoc, sign_mul_self]
    _ ≤ F T + M.θ⁻¹ * (-F T * M.θ + (2 * momentConst + 16 * C) * M.d s) := by
        rw [e4]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 hθ.le))
    _ = _ := by
        rw [Mobility.d_eq h0 hs0]
        field_simp
        ring

end Phi44Eps.Proofs.MobilityBounds
