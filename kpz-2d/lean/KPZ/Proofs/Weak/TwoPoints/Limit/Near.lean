module

public import KPZ.Proofs.Weak.TwoPoints.Limit.Cell
public import KPZ.Proofs.Weak.TwoPoints.Limit.PlaneBounds
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Paper 1, Remark 6.7: the part of `σ` near `1`

`∫∫_{cell²} p^l_1(y) p^l_1(z) ∫_1^{1+δ} |K_{d,l}(σ; y, z)| dσ ≤ 24 δ`, uniformly in `d` and
`l ≥ 1`: near `σ = 1` the bracket is at most `p^l_{2(σ-1)}(y - z - w) + 21`, and
`p^l_{2(σ-1)}(y - w - ·)` has mass one on the cell (as in `TwoPoints/Density.lean` on the plane).
The planar counterpart, `∫∫ p_1(y) p_1(z) ∫_1^{1+δ} |integrand| dσ ≤ C δ`, follows from
`KPZ.Weak.TwoPoints.LimitAux.lintegral_integrand_le`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Weak.TwoPoints.LimitAux

variable (η : Mollifier)

/-- `‖K_{d,l}(σ; y, z)‖ ≤ ∫ ρ_d(w) (p^l_{2(σ-1)}(y-z-w) + 21) dw`. -/
theorem enorm_torusK_le {d : ℝ} {l : ℝ≥0∞} (hl : 1 ≤ l) {σ : ℝ} (hσ : 1 ≤ σ) (y z : Plane) :
    ‖torusK η d l σ y z‖ₑ ≤ ∫⁻ w, ENNReal.ofReal (rescale d η.autocorr w) *
      ENNReal.ofReal (periodize l (heatKernel (2 * (σ - 1))) (y - z - w) + 21) := by
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  rw [enorm_mul, Real.enorm_eq_ofReal (resolvent_rescale_autocorr_nonneg η w),
    Real.enorm_eq_ofReal_abs]
  have h := abs_torusBracket_le_near hl hσ y z w
  gcongr

private theorem measurable_rho (d : ℝ) :
    Measurable (fun w : Plane => ENNReal.ofReal (rescale d η.autocorr w)) :=
  (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal

/-- The inner bound of the near estimate: for fixed `y`,
`∫_{cell} p^l_1(z) ‖K‖ dz ≤ 3 + 21 = 24`. -/
theorem lintegral_cell_torusK_le {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {σ : ℝ} (hσ : 1 < σ) (y : Plane) :
    ∫⁻ z in cell l, ENNReal.ofReal (periodize l (heatKernel 1) z) * ‖torusK η d l σ y z‖ₑ ≤ 24 := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hτ : 0 < 2 * (σ - 1) := by linarith
  set τ := 2 * (σ - 1)
  set A : Plane → ℝ≥0∞ := fun z => ∫⁻ w, ENNReal.ofReal (rescale d η.autocorr w) *
    ENNReal.ofReal (periodize l (heatKernel τ) (y - z - w))
  have hmq := Foundations.Killing.measurable_periodized_heat l
  have hm2 : Measurable (fun q : Plane × Plane => ENNReal.ofReal (rescale d η.autocorr q.2) *
      ENNReal.ofReal (periodize l (heatKernel τ) (y - q.1 - q.2))) :=
    ((measurable_rho η d).comp measurable_snd).mul
      (hmq.comp (measurable_const.prodMk ((measurable_const.sub measurable_fst).sub
        measurable_snd))).ennreal_ofReal
  -- pointwise
  have hpt (z : Plane) : ENNReal.ofReal (periodize l (heatKernel 1) z) * ‖torusK η d l σ y z‖ₑ ≤
      3 * A z + 21 * ENNReal.ofReal (periodize l (heatKernel 1) z) := by
    have h1 := enorm_torusK_le η (d := d) hl hσ.le y z
    have hsplit : (∫⁻ w, ENNReal.ofReal (rescale d η.autocorr w) *
        ENNReal.ofReal (periodize l (heatKernel τ) (y - z - w) + 21)) = A z + 21 := by
      have he (w : Plane) : ENNReal.ofReal (rescale d η.autocorr w) *
          ENNReal.ofReal (periodize l (heatKernel τ) (y - z - w) + 21) =
          ENNReal.ofReal (rescale d η.autocorr w) *
            ENNReal.ofReal (periodize l (heatKernel τ) (y - z - w)) +
          21 * ENNReal.ofReal (rescale d η.autocorr w) := by
        rw [ENNReal.ofReal_add (periodize_heat_nonneg l hτ.le _) (by norm_num), mul_add,
          ENNReal.ofReal_ofNat, mul_comm _ (21 : ℝ≥0∞)]
      simp_rw [he]
      rw [lintegral_add_right _ ((measurable_rho η d).const_mul _), lintegral_const_mul' _ _
        (by norm_num), resolvent_lintegral_rescale_autocorr η hd, mul_one]
    rw [hsplit] at h1
    have hq3 : ENNReal.ofReal (periodize l (heatKernel 1) z) ≤ 3 := by
      rw [← ENNReal.ofReal_ofNat 3]
      exact ENNReal.ofReal_le_ofReal (periodize_heat_le_three hl le_rfl z)
    calc ENNReal.ofReal (periodize l (heatKernel 1) z) * ‖torusK η d l σ y z‖ₑ
        ≤ ENNReal.ofReal (periodize l (heatKernel 1) z) * (A z + 21) := by gcongr
      _ = ENNReal.ofReal (periodize l (heatKernel 1) z) * A z +
          21 * ENNReal.ofReal (periodize l (heatKernel 1) z) := by rw [mul_add, mul_comm _ 21]
      _ ≤ 3 * A z + 21 * ENNReal.ofReal (periodize l (heatKernel 1) z) := by
          gcongr
  refine (lintegral_mono hpt).trans ?_
  have hmq1 : Measurable (fun z : Plane => ENNReal.ofReal (periodize l (heatKernel 1) z)) :=
    (hmq.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [lintegral_add_right _ (hmq1.const_mul _), lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num)]
  have hmass1 : ∫⁻ z in cell l, ENNReal.ofReal (periodize l (heatKernel 1) z) = 1 := by
    simpa only [sub_zero] using Contraction.periodicHeat_mass hl0 hlt one_pos 0
  have hA : ∫⁻ z in cell l, A z = 1 := by
    simp only [A]
    rw [lintegral_lintegral_swap (hm2.aemeasurable)]
    have hin (w : Plane) : ∫⁻ z in cell l, ENNReal.ofReal (rescale d η.autocorr w) *
        ENNReal.ofReal (periodize l (heatKernel τ) (y - z - w)) =
        ENNReal.ofReal (rescale d η.autocorr w) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have he (z : Plane) : y - z - w = (y - w) - z := by abel
      simp_rw [he]
      rw [lintegral_cell_periodize_heat hl0 hlt hτ, mul_one]
    simp_rw [hin]
    exact resolvent_lintegral_rescale_autocorr η hd
  rw [hmass1, hA]
  norm_num

/-- **The near estimate on the torus**:
`∫∫_{cell²} p^l_1(y) p^l_1(z) ∫_{(1, 1+δ]} ‖K_{d,l}(σ; y, z)‖ dσ ≤ 24 δ`. -/
theorem lintegral_torus_near_le {d : ℝ} (hd : 0 < d) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (δ : ℝ) :
    ∫⁻ p, ENNReal.ofReal (periodize l (heatKernel 1) p.1 *
      periodize l (heatKernel 1) p.2) * (∫⁻ σ in Ioc 1 (1 + δ), ‖torusK η d l σ p.1 p.2‖ₑ)
      ∂((volume.restrict (cell l)).prod (volume.restrict (cell l))) ≤
      24 * ENNReal.ofReal δ := by
  have hmq := Foundations.Killing.measurable_periodized_heat l
  have hmq1 : Measurable (fun z : Plane => ENNReal.ofReal (periodize l (heatKernel 1) z)) :=
    (hmq.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hK := (stronglyMeasurable_torusK η d l).measurable.enorm
  have hof (p : Plane × Plane) : ENNReal.ofReal (periodize l (heatKernel 1) p.1 *
      periodize l (heatKernel 1) p.2) = ENNReal.ofReal (periodize l (heatKernel 1) p.1) *
      ENNReal.ofReal (periodize l (heatKernel 1) p.2) :=
    ENNReal.ofReal_mul (periodize_heat_nonneg l zero_le_one _)
  simp_rw [hof]
  have hm3 : Measurable (fun q : (Plane × Plane) × ℝ =>
      ENNReal.ofReal (periodize l (heatKernel 1) q.1.1) *
        ENNReal.ofReal (periodize l (heatKernel 1) q.1.2) * ‖torusK η d l q.2 q.1.1 q.1.2‖ₑ) :=
    ((hmq1.comp measurable_fst.fst).mul (hmq1.comp measurable_fst.snd)).mul hK
  have hswap : (∫⁻ p, ENNReal.ofReal (periodize l (heatKernel 1) p.1) *
      ENNReal.ofReal (periodize l (heatKernel 1) p.2) *
        (∫⁻ σ in Ioc 1 (1 + δ), ‖torusK η d l σ p.1 p.2‖ₑ)
        ∂((volume.restrict (cell l)).prod (volume.restrict (cell l)))) =
      ∫⁻ σ in Ioc 1 (1 + δ), ∫⁻ p,
        ENNReal.ofReal (periodize l (heatKernel 1) p.1) *
        ENNReal.ofReal (periodize l (heatKernel 1) p.2) * ‖torusK η d l σ p.1 p.2‖ₑ
        ∂((volume.restrict (cell l)).prod (volume.restrict (cell l))) := by
    rw [← lintegral_lintegral_swap hm3.aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)]
  rw [hswap]
  have hinner : ∀ σ ∈ Ioc (1 : ℝ) (1 + δ), (∫⁻ p,
      ENNReal.ofReal (periodize l (heatKernel 1) p.1) *
      ENNReal.ofReal (periodize l (heatKernel 1) p.2) * ‖torusK η d l σ p.1 p.2‖ₑ
      ∂((volume.restrict (cell l)).prod (volume.restrict (cell l)))) ≤ 24 := by
    intro σ hσ
    have hmeas : Measurable (fun p : Plane × Plane =>
        ENNReal.ofReal (periodize l (heatKernel 1) p.1) *
        ENNReal.ofReal (periodize l (heatKernel 1) p.2) * ‖torusK η d l σ p.1 p.2‖ₑ) :=
      hm3.comp (f := fun p : Plane × Plane => (p, σ)) (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hmeas.aemeasurable]
    have hy (y : Plane) : ∫⁻ z in cell l, ENNReal.ofReal (periodize l (heatKernel 1) y) *
        ENNReal.ofReal (periodize l (heatKernel 1) z) * ‖torusK η d l σ y z‖ₑ ≤
        ENNReal.ofReal (periodize l (heatKernel 1) y) * 24 := by
      simp_rw [mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h := lintegral_cell_torusK_le η hd hl hlt hσ.1 y
      gcongr
    refine (lintegral_mono hy).trans ?_
    rw [lintegral_mul_const' _ _ (by norm_num)]
    have hmass1 : ∫⁻ z in cell l, ENNReal.ofReal (periodize l (heatKernel 1) z) = 1 := by
      simpa only [sub_zero] using
        Contraction.periodicHeat_mass (zero_lt_one.trans_le hl) hlt one_pos 0
    rw [hmass1, one_mul]
  refine (setLIntegral_mono' measurableSet_Ioc hinner).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, mul_comm]

/-- **The near estimate on the plane**: `∫∫ p_1(y) p_1(z) ∫_{(1, 1+δ]} ‖integrand‖ dσ ≤ C δ`,
with `C = 4 (1 + 10 M²)` of `KPZ.Weak.TwoPoints.LimitAux.lintegral_integrand_le`. -/
theorem lintegral_plane_near_le (δ : ℝ) :
    ∫⁻ p : Plane × Plane, ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2) *
      ∫⁻ σ in Ioc 1 (1 + δ), ‖integrand p σ‖ₑ ≤
      4 * (1 + 10 * (momentMass * momentMass)) * ENNReal.ofReal δ := by
  have hP : Measurable (fun p : Plane × Plane => heatKernel 1 p.1 * heatKernel 1 p.2) :=
    ((resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id)).comp
      measurable_fst).mul
      ((resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id)).comp
      measurable_snd)
  have hgm : Measurable (fun q : (Plane × Plane) × ℝ =>
      ENNReal.ofReal (heatKernel 1 q.1.1 * heatKernel 1 q.1.2) * ‖integrand q.1 q.2‖ₑ) :=
    (hP.comp measurable_fst).ennreal_ofReal.mul measurable_integrand.enorm
  have he : (∫⁻ p : Plane × Plane, ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2) *
      ∫⁻ σ in Ioc 1 (1 + δ), ‖integrand p σ‖ₑ) =
      ∫⁻ p : Plane × Plane, ∫⁻ σ in Ioc 1 (1 + δ),
        ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2) * ‖integrand p σ‖ₑ :=
    lintegral_congr fun p => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [he, lintegral_lintegral_swap hgm.aemeasurable]
  have hb : ∀ σ ∈ Ioc (1 : ℝ) (1 + δ), (∫⁻ p : Plane × Plane,
      ENNReal.ofReal (heatKernel 1 p.1 * heatKernel 1 p.2) * ‖integrand p σ‖ₑ) ≤
      4 * (1 + 10 * (momentMass * momentMass)) := by
    intro σ hσ
    refine (lintegral_integrand_le hσ.1).trans ?_
    refine le_trans ?_ (mul_one (4 * (1 + 10 * (momentMass * momentMass)))).le
    gcongr
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply inv_le_one_of_one_le₀
    nlinarith [hσ.1]
  refine (setLIntegral_mono' measurableSet_Ioc hb).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, mul_comm]

end KPZ.Weak.TwoPoints.LimitAux
