module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.AngularIntegral
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.PlaneIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Slicing the subtracted plane Green integral

The formula is used for the first asymptotic in L2593 and L2597.
It integrates one coordinate exactly, including the subtraction at the origin.
-/

public section

open MeasureTheory Set Real
open scoped Pointwise

namespace SigmaModel.Bg.GreenBounds

private abbrev intervalUnit : Set ℝ := Icc (-1 / 2) (1 / 2)
private abbrev intervalMomentum : Set ℝ := Icc (-Real.pi) Real.pi

private theorem scale_intervalUnit :
    (2 * Real.pi) • intervalUnit = intervalMomentum := by
  rw [LinearOrderedField.smul_Icc (by positivity : 0 < 2 * Real.pi)]
  congr 1 <;> ring

private theorem normalized_rescale (F : ℝ → ℝ) :
    (∫ u in intervalUnit, F (2 * Real.pi * u)) =
      (2 * Real.pi)⁻¹ * ∫ p in intervalMomentum, F p := by
  simpa only [smul_eq_mul, Module.finrank_self, pow_one, scale_intervalUnit] using
    Measure.setIntegral_comp_smul_of_pos volume F intervalUnit (by positivity : 0 < 2 * Real.pi)

private theorem cube_iterated_left (F : (Fin 2 → ℝ) → ℝ)
    (hF : IntegrableOn F unitMomentumCube) :
    (∫ u in unitMomentumCube, F u) =
      ∫ y in intervalUnit, ∫ x in intervalUnit, F ![x, y] := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hpre : e ⁻¹' (intervalUnit ×ˢ intervalUnit) = unitMomentumCube := by
    ext u
    change (u 0 ∈ intervalUnit ∧ u 1 ∈ intervalUnit) ↔ _
    simp only [unitMomentumCube, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, intervalUnit]
    tauto
  have hm : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hJ : MeasurableSet intervalUnit := measurableSet_Icc
  have hr := hm.restrict_preimage (hJ.prod hJ)
  let G : ℝ × ℝ → ℝ := F ∘ e.symm
  have hEq := hr.integral_comp e.measurableEmbedding G
  have hGE : G ∘ e = F := by funext u; simp [G]
  have hGi := (hr.integrable_comp_emb e.measurableEmbedding).mp
    (show Integrable (G ∘ e) (volume.restrict (e ⁻¹' (intervalUnit ×ˢ intervalUnit))) by
      rw [hGE, hpre]
      exact hF)
  have hV : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl
  rw [hV, ← Measure.prod_restrict] at hEq hGi
  rw [hpre] at hEq
  simp only [G, Function.comp_apply, e.symm_apply_apply] at hEq
  exact hEq.trans (integral_prod_symm G hGi)

/-- The one-dimensional multiplier after integrating the other momentum coordinate. -/
@[expose] noncomputable def sliceMultiplier (m q : ℝ) : ℝ :=
  let b := |Real.sin (q / 2)|
  Real.exp (-(2 * Real.arsinh b) * m) / (4 * b * Real.sqrt (1 + b ^ 2))

private theorem slice_integral (c q : ℝ) (n : ℤ) (hq : |q| ≤ Real.pi) (hq₀ : q ≠ 0) :
    (∫ u in intervalUnit,
      Real.cos (c + (n : ℝ) * (2 * Real.pi * u)) /
        (4 * Real.sin (q / 2) ^ 2 + 2 - 2 * Real.cos (2 * Real.pi * u))) =
      Real.cos c * sliceMultiplier |(n : ℝ)| q := by
  have hs : Real.sin (q / 2) ≠ 0 := by
    have h := abs_le_pi_mul_sin_half hq
    intro hh
    rw [hh, abs_zero, mul_zero] at h
    exact hq₀ (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  let a := 4 * Real.sin (q / 2) ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  change (∫ u in intervalUnit,
    (fun p => Real.cos (c + (n : ℝ) * p) / (a + 2 - 2 * Real.cos p)) (2 * Real.pi * u)) = _
  rw [normalized_rescale (fun p => Real.cos (c + (n : ℝ) * p) / (a + 2 - 2 * Real.cos p)),
    integral_Icc_eq_integral_Ico, greenAngularIntegral ha c n]
  have hroot : Real.sqrt a = 2 * |Real.sin (q / 2)| := by
    dsimp [a]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
    rw [show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hroot, mul_assoc (2 * Real.pi), inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  unfold sliceMultiplier
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hb : a / 4 = |Real.sin (q / 2)| ^ 2 := by dsimp [a]; rw [sq_abs]; ring
  rw [hb]
  ring

private theorem slice_inner_eq (x : Lattice) (v : ℝ) (hv : v ∈ intervalUnit) (hv₀ : v ≠ 0) :
    let q := 2 * Real.pi * v
    (∫ u in intervalUnit, planeGreenIntegrand x ![u, v]) =
      Real.cos ((x 1 : ℝ) * q) * sliceMultiplier |(x 0 : ℝ)| q - sliceMultiplier 0 q := by
  intro q
  have hq : |q| ≤ Real.pi := by
    dsimp [q]
    rw [abs_mul, abs_of_pos (by positivity)]
    have hh : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [hm]
  have hq₀ : q ≠ 0 := mul_ne_zero (by positivity) hv₀
  have hp (t : ℝ) : 0 < 4 * Real.sin (q / 2) ^ 2 + 2 - 2 * Real.cos t := by
    have hs : Real.sin (q / 2) ≠ 0 := by
      intro h
      have hh := abs_le_pi_mul_sin_half hq
      rw [h, abs_zero, mul_zero] at hh
      exact hq₀ (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
    nlinarith only [sq_pos_of_ne_zero hs, Real.cos_le_one t]
  let F (c : ℝ) (n : ℤ) (u : ℝ) := Real.cos (c + (n : ℝ) * (2 * Real.pi * u)) /
    (4 * Real.sin (q / 2) ^ 2 + 2 - 2 * Real.cos (2 * Real.pi * u))
  have hi (c : ℝ) (n : ℤ) : IntegrableOn (F c n) intervalUnit := by
    apply Continuous.integrableOn_Icc
    exact Continuous.div (by fun_prop) (by fun_prop) (fun u => (hp _).ne')
  have hInt (u : ℝ) :
      planeGreenIntegrand x ![u, v] = F ((x 1 : ℝ) * q) (x 0) u - F 0 0 u := by
    unfold planeGreenIntegrand latticeOmega F
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul,
      add_zero, Real.cos_zero, ← sub_div]
    have hcos : 4 * Real.sin (2 * Real.pi * u / 2) ^ 2 =
        2 - 2 * Real.cos (2 * Real.pi * u) := by
      rw [show Real.cos (2 * Real.pi * u) =
        1 - 2 * Real.sin (2 * Real.pi * u / 2) ^ 2 by
        convert Real.cos_two_mul_eq_one_sub (2 * Real.pi * u / 2) using 2; ring]
      ring
    rw [hcos]
    congr 1
    · congr 1
      dsimp [q]
      ring_nf
    · dsimp [q]
      ring
  simp_rw [hInt]
  rw [integral_sub (hi _ _) (hi _ _)]
  unfold F
  rw [slice_integral _ q _ hq hq₀, slice_integral _ q _ hq hq₀]
  simp

/-- The first-coordinate slice of the plane Green function in physical momentum. -/
theorem planeGreen_eq_slice (x : Lattice) :
    planeGreen x =
      (2 * Real.pi)⁻¹ * ∫ q in Icc (-Real.pi) Real.pi,
        Real.cos ((x 1 : ℝ) * q) * sliceMultiplier |(x 0 : ℝ)| q - sliceMultiplier 0 q := by
  unfold planeGreen
  rw [cube_iterated_left _ (planeGreenIntegrand_integrable x), ← normalized_rescale]
  apply integral_congr_ae
  have h₀ : ∀ᵐ v ∂(volume.restrict intervalUnit : Measure ℝ), v ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [ae_restrict_mem measurableSet_Icc, h₀] with v hv hv₀
  exact slice_inner_eq x v hv hv₀

theorem planeGreen_sub_eq_slice (x y : Lattice) :
    planeGreen x - planeGreen y =
      (2 * Real.pi)⁻¹ * ∫ q in Icc (-Real.pi) Real.pi,
        Real.cos ((x 1 : ℝ) * q) * sliceMultiplier |(x 0 : ℝ)| q -
          Real.cos ((y 1 : ℝ) * q) * sliceMultiplier |(y 0 : ℝ)| q := by
  unfold planeGreen
  rw [← integral_sub (planeGreenIntegrand_integrable x) (planeGreenIntegrand_integrable y)]
  have hI : IntegrableOn (fun u => planeGreenIntegrand x u - planeGreenIntegrand y u)
      unitMomentumCube := (planeGreenIntegrand_integrable x).sub (planeGreenIntegrand_integrable y)
  rw [cube_iterated_left _ hI, ← normalized_rescale]
  apply integral_congr_ae
  have h₀ : ∀ᵐ v ∂(volume.restrict intervalUnit : Measure ℝ), v ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [ae_restrict_mem measurableSet_Icc, h₀] with v hv hv₀
  have hin (z : Lattice) : IntegrableOn (fun u => planeGreenIntegrand z ![u, v]) intervalUnit := by
    let q := 2 * Real.pi * v
    have hq : |q| ≤ Real.pi := by
      dsimp [q]
      rw [abs_mul, abs_of_pos (by positivity)]
      have hh : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
      have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * Real.pi by positivity)
      linarith only [hm]
    have hq₀ : q ≠ 0 := mul_ne_zero (by positivity) hv₀
    have hsin : Real.sin (q / 2) ≠ 0 := by
      intro hs
      have hh := abs_le_pi_mul_sin_half hq
      rw [hs, abs_zero, mul_zero] at hh
      exact hq₀ (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
    apply Continuous.integrableOn_Icc
    unfold planeGreenIntegrand
    dsimp only
    apply Continuous.div (by fun_prop) (by unfold latticeOmega; fun_prop)
    intro u
    unfold latticeOmega
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    change 4 * Real.sin (2 * Real.pi * u / 2) ^ 2 + 4 * Real.sin (q / 2) ^ 2 ≠ 0
    positivity
  rw [integral_sub (hin x) (hin y), slice_inner_eq x v hv hv₀, slice_inner_eq y v hv hv₀]
  ring

end SigmaModel.Bg.GreenBounds
