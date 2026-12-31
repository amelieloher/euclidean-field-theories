module

public import YMFlow.Lib.Torus.PF1
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Series.Series01

/-!
# l.quadapprox, helper: the Fourier form of `⟨u, C v⟩` for summable fields

`pairM Γ u v = Σ_{e,e'} u(e) Γ(e,e') v(e')`. For `Γ = covKernel Y` with integrable entries and `u, v ∈ ℓ¹`:
`pairM Γ u v = (2π)⁻⁴ Re ∫_{[-π,π]⁴} û(k)* Y(k) v̂(k) dk` (exchange of the double series with the integral,
`integral_tsum_of_summable_integral_norm`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

/-- `⟨u, Γ v⟩ = Σ_{e,e'} u(e) Γ(e,e') v(e')`. -/
def pairM (Γ : Kern) (u v : Link ℤ → ℝ) : ℝ := ∑' ee : Link ℤ × Link ℤ, u ee.1 * Γ ee.1 ee.2 * v ee.2

/-- The term `(e,e')` of the Fourier form. -/
def phiT (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (u v : Link ℤ → ℝ) (ee : Link ℤ × Link ℤ) (k : Dir → ℝ) : ℂ :=
  ((u ee.1 * v ee.2 : ℝ) : ℂ) * (ewave k ee.1.1 * star (ewave k ee.2.1) * Y k ee.1.2 ee.2.2)

variable {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} {u v : Link ℤ → ℝ}

theorem norm_phiT (ee : Link ℤ × Link ℤ) (k : Dir → ℝ) :
    ‖phiT Y u v ee k‖ = |u ee.1| * |v ee.2| * ‖Y k ee.1.2 ee.2.2‖ := by
  unfold phiT
  rw [norm_mul, norm_mul, norm_mul, norm_star, norm_ewave, norm_ewave, Complex.norm_real, Real.norm_eq_abs,
    abs_mul]
  ring

theorem summable_uv (hu : Lib.Torus.L1 u) (hv : Lib.Torus.L1 v) :
    Summable fun ee : Link ℤ × Link ℤ => |u ee.1| * |v ee.2| :=
  Summable.mul_of_nonneg (f := fun e => |u e|) (g := fun e => |v e|) hu hv (fun _ => abs_nonneg _)
    fun _ => abs_nonneg _

theorem star_ff (w : Link ℤ → ℝ) (k : Dir → ℝ) (i : Dir) :
    star (fourierField w k i) = ∑' x : Pt ℤ, (w (x, i) : ℂ) * ewave k x := by
  unfold fourierField
  rw [Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun x => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_star]

/-- The double series of the terms is the integrand of the Fourier form. -/
theorem tsum_phiT (hu : Lib.Torus.L1 u) (hv : Lib.Torus.L1 v) (k : Dir → ℝ) :
    ∑' ee : Link ℤ × Link ℤ, phiT Y u v ee k = star (fourierField u k) ⬝ᵥ (Y k *ᵥ fourierField v k) := by
  have hs : Summable fun ee : Link ℤ × Link ℤ => phiT Y u v ee k := by
    refine Summable.of_norm_bounded ((summable_uv hu hv).mul_right (∑ i, ∑ j, ‖Y k i j‖)) fun ee => ?_
    rw [norm_phiT]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.single_le_sum (f := fun j => ‖Y k ee.1.2 j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ee.2.2)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖Y k i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ ee.1.2))
  rw [hs.tsum_prod' fun e => hs.prod_factor e]
  have hin : ∀ e : Link ℤ, ∑' e' : Link ℤ, phiT Y u v (e, e') k =
      ((u e : ℂ) * ewave k e.1) * (Y k *ᵥ fourierField v k) e.2 := by
    intro e
    have h1 : ∀ e' : Link ℤ, phiT Y u v (e, e') k =
        ((u e : ℂ) * ewave k e.1) * ((v e' : ℂ) * star (ewave k e'.1) * Y k e.2 e'.2) := fun e' => by
      unfold phiT; push_cast; ring
    simp_rw [h1]
    rw [tsum_mul_left]
    congr 1
    have hs2 : Summable fun e' : Link ℤ => (v e' : ℂ) * star (ewave k e'.1) * Y k e.2 e'.2 := by
      refine Summable.of_norm_bounded (hv.mul_right (∑ j, ‖Y k e.2 j‖)) fun e' => ?_
      rw [norm_mul, norm_mul, norm_star, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ‖Y k e.2 j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ e'.2)) (abs_nonneg _)
    rw [Lib.Series.tsum_link _ hs2]
    simp only [mulVec, dotProduct, fourierField]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← tsum_mul_right]
  simp_rw [hin]
  have hs3 : Summable fun e : Link ℤ => (u e : ℂ) * ewave k e.1 * (Y k *ᵥ fourierField v k) e.2 := by
    refine Summable.of_norm_bounded (hu.mul_right (∑ i, ‖(Y k *ᵥ fourierField v k) i‖)) fun e => ?_
    rw [norm_mul, norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ‖(Y k *ᵥ fourierField v k) j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ e.2)) (abs_nonneg _)
  rw [Lib.Series.tsum_link _ hs3]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_ff, ← tsum_mul_right]

theorem integrable_phiT (hY : ∀ i j, IntegrableOn (fun k => Y k i j) kbox) (ee : Link ℤ × Link ℤ) :
    Integrable (phiT Y u v ee) (volume.restrict kbox) :=
  Lib.Torus.integrable_term Y hY _ _ _ _ _

theorem re_integral_phiT (ee : Link ℤ × Link ℤ) :
    (∫ k in kbox, phiT Y u v ee k).re = (2 * Real.pi) ^ 4 * (u ee.1 * covKernel Y ee.1 ee.2 * v ee.2) := by
  unfold phiT covKernel
  rw [integral_const_mul, Complex.re_ofReal_mul]
  have : (2 * Real.pi) ^ 4 ≠ 0 := by positivity
  field_simp

/-- `⟨u, C v⟩ = (2π)⁻⁴ Re ∫ û* Ĉ v̂`. -/
theorem pairM_eq (hY : ∀ i j, IntegrableOn (fun k => Y k i j) kbox) (hu : Lib.Torus.L1 u)
    (hv : Lib.Torus.L1 v) :
    pairM (covKernel Y) u v =
      ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, star (fourierField u k) ⬝ᵥ (Y k *ᵥ fourierField v k)).re := by
  set B : ℝ := ∑ i, ∑ j, ∫ k in kbox, ‖Y k i j‖
  have hbd : ∀ ee : Link ℤ × Link ℤ, ∫ k in kbox, ‖phiT Y u v ee k‖ ≤ |u ee.1| * |v ee.2| * B := by
    intro ee
    simp_rw [norm_phiT]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.single_le_sum (f := fun j => ∫ k in kbox, ‖Y k ee.1.2 j‖)
      (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ ee.2.2)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ∫ k in kbox, ‖Y k i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
          (Finset.mem_univ ee.1.2))
  have hsn : Summable fun ee : Link ℤ × Link ℤ => ∫ k in kbox, ‖phiT Y u v ee k‖ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hbd
      ((summable_uv hu hv).mul_right B)
  have hex := integral_tsum_of_summable_integral_norm (fun ee => integrable_phiT (u := u) (v := v) hY ee) hsn
  have hsc : Summable fun ee : Link ℤ × Link ℤ => ∫ k in kbox, phiT Y u v ee k :=
    Summable.of_norm_bounded hsn fun ee => norm_integral_le_integral_norm _
  simp_rw [tsum_phiT hu hv] at hex
  rw [← hex, Complex.re_tsum hsc]
  unfold pairM
  rw [← tsum_mul_left]
  refine tsum_congr fun ee => ?_
  rw [re_integral_phiT]
  have : (2 * Real.pi) ^ 4 ≠ 0 := by positivity
  field_simp

end YMFlow.M456.Proofs.QuadApprox
