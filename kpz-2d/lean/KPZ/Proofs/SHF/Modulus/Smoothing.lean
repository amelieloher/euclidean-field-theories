module

public import KPZ.Proofs.SHF.Modulus.Kernel
import KPZ.Proofs.Common.GaussianKernels
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Heat smoothing of a test function (deterministic part of the time modulus)

For `F ≥ 0` continuous with compact support on `ℝ² × ℝ²` and `G = F` (in `[0, ∞]`), the heat
smoothings `smoothEnd r G` and `smoothStart r G` of Section 3 (Modulus/Kernel) are close to `G`:
there are errors `endError r F`, `startError r F ≥ 0` with
`G ≤ smoothEnd r G + endError r F`, `smoothEnd r G ≤ G + endError r F` (and the same at the
start), and `∫∫ endError r F (x,y) p_u(y-x) dx dy → 0` as `r → 0`, uniformly in `u > 0`
(`endError_small`, `startError_small`). Since `E 𝒵_{s,t}(x,y) = p_{t-s}(y-x)`, these bound the
mean change of the tested kernels under the smoothing.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.ModulusProof

/-- The error of the heat smoothing at the end:
`endError r F (x, z) = ∫ |F(x,y) - F(x,z)| p_r(y - z) dy`. -/
@[expose] public noncomputable def endError (r : ℝ) (F : Plane × Plane → ℝ)
    (z : Plane × Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal |F (z.1, y) - F z| * ENNReal.ofReal (heatKernel r (y - z.2))

/-- The error of the heat smoothing at the start:
`startError r F (z, y) = ∫ |F(x,y) - F(z,y)| p_r(z - x) dx`. -/
@[expose] public noncomputable def startError (r : ℝ) (F : Plane × Plane → ℝ)
    (z : Plane × Plane) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |F (x, z.2) - F z| * ENNReal.ofReal (heatKernel r (z.1 - x))

theorem measurable_heat_sub_right (r : ℝ) (c : Plane) :
    Measurable fun y : Plane => ENNReal.ofReal (heatKernel r (y - c)) := by
  unfold heatKernel
  fun_prop

theorem measurable_heat_sub_left (r : ℝ) (c : Plane) :
    Measurable fun x : Plane => ENNReal.ofReal (heatKernel r (c - x)) := by
  unfold heatKernel
  fun_prop

theorem ofReal_le_add_abs (a b : ℝ) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal |a - b| := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith [le_abs_self (a - b)]

/-- `F ≤ smoothEnd r F + endError r F`. -/
public theorem le_smoothEnd_add {r : ℝ} (hr : 0 < r) {F : Plane × Plane → ℝ}
    (hF : Measurable F) (z : Plane × Plane) :
    ENNReal.ofReal (F z) ≤ smoothEnd r (fun z => ENNReal.ofReal (F z)) z + endError r F z := by
  unfold smoothEnd endError
  have hh := measurable_heat_sub_right r z.2
  have hf : Measurable fun y =>
      ENNReal.ofReal (F (z.1, y)) * ENNReal.ofReal (heatKernel r (y - z.2)) :=
    (ENNReal.measurable_ofReal.comp (hF.comp (measurable_const.prodMk measurable_id))).mul hh
  calc ENNReal.ofReal (F z)
      = ∫⁻ y, ENNReal.ofReal (F z) * ENNReal.ofReal (heatKernel r (y - z.2)) := by
        rw [lintegral_const_mul _ hh, lintegral_heatKernel_sub_right hr z.2, mul_one]
    _ ≤ ∫⁻ y, (ENNReal.ofReal (F (z.1, y)) * ENNReal.ofReal (heatKernel r (y - z.2)) +
          ENNReal.ofReal |F (z.1, y) - F z| * ENNReal.ofReal (heatKernel r (y - z.2))) := by
        refine lintegral_mono fun y => ?_
        rw [← add_mul]
        gcongr
        have := ofReal_le_add_abs (F z) (F (z.1, y))
        rwa [abs_sub_comm] at this
    _ = _ := lintegral_add_left hf _

/-- `smoothEnd r F ≤ F + endError r F`. -/
public theorem smoothEnd_le_add {r : ℝ} (hr : 0 < r) {F : Plane × Plane → ℝ}
    (z : Plane × Plane) :
    smoothEnd r (fun z => ENNReal.ofReal (F z)) z ≤ ENNReal.ofReal (F z) + endError r F z := by
  unfold smoothEnd endError
  have hh := measurable_heat_sub_right r z.2
  calc ∫⁻ y, ENNReal.ofReal (F (z.1, y)) * ENNReal.ofReal (heatKernel r (y - z.2))
      ≤ ∫⁻ y, (ENNReal.ofReal (F z) * ENNReal.ofReal (heatKernel r (y - z.2)) +
          ENNReal.ofReal |F (z.1, y) - F z| * ENNReal.ofReal (heatKernel r (y - z.2))) := by
        refine lintegral_mono fun y => ?_
        rw [← add_mul]
        gcongr
        exact ofReal_le_add_abs _ _
    _ = _ := by
        rw [lintegral_add_left (hh.const_mul _), lintegral_const_mul _ hh,
          lintegral_heatKernel_sub_right hr z.2, mul_one]

/-- `F ≤ smoothStart r F + startError r F`. -/
public theorem le_smoothStart_add {r : ℝ} (hr : 0 < r) {F : Plane × Plane → ℝ}
    (hF : Measurable F) (z : Plane × Plane) :
    ENNReal.ofReal (F z) ≤
      smoothStart r (fun z => ENNReal.ofReal (F z)) z + startError r F z := by
  unfold smoothStart startError
  have hh := measurable_heat_sub_left r z.1
  have hf : Measurable fun x =>
      ENNReal.ofReal (F (x, z.2)) * ENNReal.ofReal (heatKernel r (z.1 - x)) :=
    (ENNReal.measurable_ofReal.comp (hF.comp (measurable_id.prodMk measurable_const))).mul hh
  calc ENNReal.ofReal (F z)
      = ∫⁻ x, ENNReal.ofReal (F z) * ENNReal.ofReal (heatKernel r (z.1 - x)) := by
        rw [lintegral_const_mul _ hh, lintegral_heatKernel_sub_left hr z.1, mul_one]
    _ ≤ ∫⁻ x, (ENNReal.ofReal (F (x, z.2)) * ENNReal.ofReal (heatKernel r (z.1 - x)) +
          ENNReal.ofReal |F (x, z.2) - F z| * ENNReal.ofReal (heatKernel r (z.1 - x))) := by
        refine lintegral_mono fun x => ?_
        rw [← add_mul]
        gcongr
        have := ofReal_le_add_abs (F z) (F (x, z.2))
        rwa [abs_sub_comm] at this
    _ = _ := lintegral_add_left hf _

/-- `smoothStart r F ≤ F + startError r F`. -/
public theorem smoothStart_le_add {r : ℝ} (hr : 0 < r) {F : Plane × Plane → ℝ}
    (z : Plane × Plane) :
    smoothStart r (fun z => ENNReal.ofReal (F z)) z ≤
      ENNReal.ofReal (F z) + startError r F z := by
  unfold smoothStart startError
  have hh := measurable_heat_sub_left r z.1
  calc ∫⁻ x, ENNReal.ofReal (F (x, z.2)) * ENNReal.ofReal (heatKernel r (z.1 - x))
      ≤ ∫⁻ x, (ENNReal.ofReal (F z) * ENNReal.ofReal (heatKernel r (z.1 - x)) +
          ENNReal.ofReal |F (x, z.2) - F z| * ENNReal.ofReal (heatKernel r (z.1 - x))) := by
        refine lintegral_mono fun x => ?_
        rw [← add_mul]
        gcongr
        exact ofReal_le_add_abs _ _
    _ = _ := by
        rw [lintegral_add_left (hh.const_mul _), lintegral_const_mul _ hh,
          lintegral_heatKernel_sub_left hr z.1, mul_one]

/-- The Gaussian tail: `p_r(w) ≤ 2 e^{-ρ²/(4r)} p_{2r}(w)` for `|w| ≥ ρ`. -/
theorem heat_le_two {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) {w : Plane} (hw : ρ ≤ ‖w‖) :
    heatKernel r w ≤ 2 * Real.exp (-(ρ ^ 2) / (4 * r)) * heatKernel (2 * r) w := by
  have he : Real.exp (-‖w‖ ^ 2 / (2 * r)) ≤
      Real.exp (-(ρ ^ 2) / (4 * r)) * Real.exp (-‖w‖ ^ 2 / (2 * (2 * r))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h2 : ρ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hρ hw 2
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    nlinarith
  unfold heatKernel
  calc (2 * Real.pi * r)⁻¹ * Real.exp (-‖w‖ ^ 2 / (2 * r))
      ≤ (2 * Real.pi * r)⁻¹ *
        (Real.exp (-(ρ ^ 2) / (4 * r)) * Real.exp (-‖w‖ ^ 2 / (2 * (2 * r)))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero]

/-- The integrand of the smoothing error, split at the distance `ρ`. -/
theorem error_integrand_le {F : Plane × Plane → ℝ} {ε' ρ B r : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hB : ∀ z, |F z| ≤ B) (huc : ∀ a b : Plane × Plane, dist a b < ρ → |F a - F b| ≤ ε')
    {a b : Plane × Plane} {w : Plane} (hab : dist a b ≤ ‖w‖) :
    ENNReal.ofReal |F a - F b| * ENNReal.ofReal (heatKernel r w) ≤
      ENNReal.ofReal ε' * ENNReal.ofReal (heatKernel r w) +
        ENNReal.ofReal (4 * B * Real.exp (-(ρ ^ 2) / (4 * r))) *
          ENNReal.ofReal (heatKernel (2 * r) w) := by
  by_cases hw : ‖w‖ < ρ
  · refine le_add_right ?_
    gcongr
    exact huc a b (hab.trans_lt hw)
  · push Not at hw
    refine le_add_left ?_
    have hF2 : |F a - F b| ≤ 2 * B := by
      have := abs_sub (F a) (F b)
      linarith [hB a, hB b]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk := heat_le_two hr hρ.le hw
    have hk0 : 0 ≤ heatKernel r w := by unfold heatKernel; positivity
    calc |F a - F b| * heatKernel r w
        ≤ (2 * B) * (2 * Real.exp (-(ρ ^ 2) / (4 * r)) * heatKernel (2 * r) w) :=
          mul_le_mul hF2 hk hk0 (by positivity)
      _ = _ := by ring

/-- The bound `e^{-t} ≤ 1/t`. -/
theorem exp_neg_le_inv {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ t⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ ht ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t))

/-- The tail term of the smoothing error is small for `r ≤ r₀`. -/
theorem tail_small {ρ B c : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hc : 0 < c) {r : ℝ} (hr : 0 < r)
    (hr₀ : r ≤ c * ρ ^ 2 / (16 * (B + 1))) :
    4 * B * Real.exp (-(ρ ^ 2) / (4 * r)) ≤ c := by
  have ht : 0 < ρ ^ 2 / (4 * r) := by positivity
  have he := exp_neg_le_inv ht
  rw [neg_div] at *
  have hle : Real.exp (-(ρ ^ 2 / (4 * r))) ≤ 4 * r / ρ ^ 2 := by
    rwa [inv_div] at he
  calc 4 * B * Real.exp (-(ρ ^ 2 / (4 * r))) ≤ 4 * B * (4 * r / ρ ^ 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ 4 * (B + 1) * (4 * (c * ρ ^ 2 / (16 * (B + 1))) / ρ ^ 2) := by
        gcongr
        linarith
    _ = c := by field_simp; ring

theorem dist_mk_left (x y z : Plane) : dist ((x, y) : Plane × Plane) (x, z) = ‖y - z‖ := by
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]

theorem dist_mk_right (x y z : Plane) : dist ((x, z) : Plane × Plane) (y, z) = ‖y - x‖ := by
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, norm_sub_rev]

/-- The end error is at most `ε' + 4B e^{-ρ²/(4r)}`. -/
theorem endError_le {F : Plane × Plane → ℝ} {ε' ρ B r : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hB : ∀ z, |F z| ≤ B) (huc : ∀ a b : Plane × Plane, dist a b < ρ → |F a - F b| ≤ ε')
    (z : Plane × Plane) :
    endError r F z ≤
      ENNReal.ofReal ε' + ENNReal.ofReal (4 * B * Real.exp (-(ρ ^ 2) / (4 * r))) := by
  unfold endError
  have h1 := measurable_heat_sub_right r z.2
  have h2 := measurable_heat_sub_right (2 * r) z.2
  calc ∫⁻ y, ENNReal.ofReal |F (z.1, y) - F z| * ENNReal.ofReal (heatKernel r (y - z.2))
      ≤ ∫⁻ y, (ENNReal.ofReal ε' * ENNReal.ofReal (heatKernel r (y - z.2)) +
          ENNReal.ofReal (4 * B * Real.exp (-(ρ ^ 2) / (4 * r))) *
            ENNReal.ofReal (heatKernel (2 * r) (y - z.2))) := by
        refine lintegral_mono fun y => error_integrand_le hr hρ hB huc ?_
        rw [dist_mk_left]
    _ = _ := by
        rw [lintegral_add_left (h1.const_mul _), lintegral_const_mul _ h1,
          lintegral_const_mul _ h2, lintegral_heatKernel_sub_right hr,
          lintegral_heatKernel_sub_right (by positivity), mul_one, mul_one]

/-- The start error is at most `ε' + 4B e^{-ρ²/(4r)}`. -/
theorem startError_le {F : Plane × Plane → ℝ} {ε' ρ B r : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hB : ∀ z, |F z| ≤ B) (huc : ∀ a b : Plane × Plane, dist a b < ρ → |F a - F b| ≤ ε')
    (z : Plane × Plane) :
    startError r F z ≤
      ENNReal.ofReal ε' + ENNReal.ofReal (4 * B * Real.exp (-(ρ ^ 2) / (4 * r))) := by
  unfold startError
  have h1 := measurable_heat_sub_left r z.1
  have h2 := measurable_heat_sub_left (2 * r) z.1
  calc ∫⁻ x, ENNReal.ofReal |F (x, z.2) - F z| * ENNReal.ofReal (heatKernel r (z.1 - x))
      ≤ ∫⁻ x, (ENNReal.ofReal ε' * ENNReal.ofReal (heatKernel r (z.1 - x)) +
          ENNReal.ofReal (4 * B * Real.exp (-(ρ ^ 2) / (4 * r))) *
            ENNReal.ofReal (heatKernel (2 * r) (z.1 - x))) := by
        refine lintegral_mono fun x => error_integrand_le hr hρ hB huc ?_
        rw [dist_mk_right]
    _ = _ := by
        rw [lintegral_add_left (h1.const_mul _), lintegral_const_mul _ h1,
          lintegral_const_mul _ h2, lintegral_heatKernel_sub_left hr,
          lintegral_heatKernel_sub_left (by positivity), mul_one, mul_one]

theorem endError_eq_zero {F : Plane × Plane → ℝ} (r : ℝ) {z : Plane × Plane}
    (hz : z.1 ∉ Prod.fst '' tsupport F) : endError r F z = 0 := by
  have h0 : ∀ y, F (z.1, y) = 0 := fun y =>
    image_eq_zero_of_notMem_tsupport fun h => hz ⟨(z.1, y), h, rfl⟩
  simp [endError, h0]

theorem startError_eq_zero {F : Plane × Plane → ℝ} (r : ℝ) {z : Plane × Plane}
    (hz : z.2 ∉ Prod.snd '' tsupport F) : startError r F z = 0 := by
  have h0 : ∀ x, F (x, z.2) = 0 := fun x =>
    image_eq_zero_of_notMem_tsupport fun h => hz ⟨(x, z.2), h, rfl⟩
  simp [startError, h0]

/-- `∫∫ c 1_K(x) p_u(y - x) dx dy = c |K|`. -/
public theorem lintegral_indicator_fst {K : Set Plane} (hK : MeasurableSet K) (c : ℝ≥0∞) {u : ℝ}
    (hu : 0 < u) :
    ∫⁻ z : Plane × Plane, K.indicator (fun _ => c) z.1 *
      ENNReal.ofReal (heatKernel u (z.2 - z.1)) = c * volume K := by
  rw [Measure.volume_eq_prod, lintegral_prod _ ?_]
  · calc ∫⁻ x, ∫⁻ y, K.indicator (fun _ => c) x * ENNReal.ofReal (heatKernel u (y - x))
        = ∫⁻ x, K.indicator (fun _ => c) x := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul _ (measurable_heat_sub_right u x),
            lintegral_heatKernel_sub_right hu, mul_one]
      _ = c * volume K := lintegral_indicator_const hK c
  · exact (((measurable_const.indicator hK).comp measurable_fst).mul
      (measurable_heat u measurable_snd measurable_fst)).aemeasurable

/-- `∫∫ c 1_K(y) p_u(y - x) dx dy = c |K|`. -/
theorem lintegral_indicator_snd {K : Set Plane} (hK : MeasurableSet K) (c : ℝ≥0∞) {u : ℝ}
    (hu : 0 < u) :
    ∫⁻ z : Plane × Plane, K.indicator (fun _ => c) z.2 *
      ENNReal.ofReal (heatKernel u (z.2 - z.1)) = c * volume K := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ ?_]
  · calc ∫⁻ y, ∫⁻ x, K.indicator (fun _ => c) y * ENNReal.ofReal (heatKernel u (y - x))
        = ∫⁻ y, K.indicator (fun _ => c) y := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul _ (measurable_heat_sub_left u y),
            lintegral_heatKernel_sub_left hu, mul_one]
      _ = c * volume K := lintegral_indicator_const hK c
  · exact (((measurable_const.indicator hK).comp measurable_snd).mul
      (measurable_heat u measurable_snd measurable_fst)).aemeasurable

/-- The choice of the constants: for `F` continuous with compact support and `ε > 0`, there are
`ρ, B, ε' > 0` with `|F| ≤ B`, `|F a - F b| ≤ ε'` at distance `< ρ`, and
`(ε' + ε') |K| ≤ ε` for the compact projections `K` of the support. -/
theorem exists_constants {F : Plane × Plane → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) : ∃ ε' ρ B : ℝ, 0 < ε' ∧ 0 < ρ ∧ 0 ≤ B ∧ (∀ z, |F z| ≤ B) ∧
      (∀ a b : Plane × Plane, dist a b < ρ → |F a - F b| ≤ ε') ∧
      ENNReal.ofReal (ε' + ε') * volume (Prod.fst '' tsupport F) ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal (ε' + ε') * volume (Prod.snd '' tsupport F) ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hB⟩ := hFc.bounded_above_of_compact_support hFs
  have hK₁ : IsCompact (Prod.fst '' tsupport F) := hFs.isCompact.image continuous_fst
  have hK₂ : IsCompact (Prod.snd '' tsupport F) := hFs.isCompact.image continuous_snd
  set V := (volume (Prod.fst '' tsupport F)).toReal + (volume (Prod.snd '' tsupport F)).toReal
  have hV : 0 ≤ V := by positivity
  set ε' := ε / (2 * (V + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨ρ, hρ, huc⟩ := Metric.uniformContinuous_iff.1
    (hFs.uniformContinuous_of_continuous hFc) ε' hε'
  have hvol (K : Set Plane) (hK : IsCompact K) (hle : (volume K).toReal ≤ V) :
      ENNReal.ofReal (ε' + ε') * volume K ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (ε' + ε') * (volume K).toReal ≤ (ε' + ε') * (V + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans_eq ?_
    simp only [ε']
    field_simp
    ring
  have hn₁ := ENNReal.toReal_nonneg (a := volume (Prod.fst '' tsupport F))
  have hn₂ := ENNReal.toReal_nonneg (a := volume (Prod.snd '' tsupport F))
  refine ⟨ε', ρ, max B 0, hε', hρ, le_max_right _ _, fun z => (hB z).trans (le_max_left _ _),
    fun a b h => (huc h).le, hvol _ hK₁ ?_, hvol _ hK₂ ?_⟩
  · simp only [V]
    linarith
  · simp only [V]
    linarith

/-- **The end smoothing error is small**, uniformly in the time `u > 0` of the weight. -/
public theorem endError_small {F : Plane × Plane → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r, 0 < r → r ≤ r₀ → ∀ u, 0 < u →
      ∫⁻ z, endError r F z * ENNReal.ofReal (heatKernel u (z.2 - z.1)) ≤ ENNReal.ofReal ε := by
  obtain ⟨ε', ρ, B, hε', hρ, hB0, hB, huc, h₁, -⟩ := exists_constants hFc hFs hε
  refine ⟨ε' * ρ ^ 2 / (16 * (B + 1)), by positivity, fun r hr hr₀ u hu => ?_⟩
  set K := Prod.fst '' tsupport F
  have hKm : MeasurableSet K := (hFs.isCompact.image continuous_fst).measurableSet
  have htail := tail_small hρ hB0 hε' hr hr₀
  have hpt : ∀ z : Plane × Plane, endError r F z ≤
      K.indicator (fun _ => ENNReal.ofReal (ε' + ε')) z.1 := by
    intro z
    by_cases hz : z.1 ∈ K
    · rw [indicator_of_mem hz, ENNReal.ofReal_add hε'.le hε'.le]
      exact (endError_le hr hρ hB huc z).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal htail))
    · rw [endError_eq_zero r hz]
      exact zero_le
  calc ∫⁻ z, endError r F z * ENNReal.ofReal (heatKernel u (z.2 - z.1))
      ≤ ∫⁻ z, K.indicator (fun _ => ENNReal.ofReal (ε' + ε')) z.1 *
          ENNReal.ofReal (heatKernel u (z.2 - z.1)) :=
        lintegral_mono fun z => mul_le_mul_left (hpt z) _
    _ = _ := lintegral_indicator_fst hKm _ hu
    _ ≤ _ := h₁

/-- **The start smoothing error is small**, uniformly in the time `u > 0` of the weight. -/
public theorem startError_small {F : Plane × Plane → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r, 0 < r → r ≤ r₀ → ∀ u, 0 < u →
      ∫⁻ z, startError r F z * ENNReal.ofReal (heatKernel u (z.2 - z.1)) ≤
        ENNReal.ofReal ε := by
  obtain ⟨ε', ρ, B, hε', hρ, hB0, hB, huc, -, h₂⟩ := exists_constants hFc hFs hε
  refine ⟨ε' * ρ ^ 2 / (16 * (B + 1)), by positivity, fun r hr hr₀ u hu => ?_⟩
  set K := Prod.snd '' tsupport F
  have hKm : MeasurableSet K := (hFs.isCompact.image continuous_snd).measurableSet
  have htail := tail_small hρ hB0 hε' hr hr₀
  have hpt : ∀ z : Plane × Plane, startError r F z ≤
      K.indicator (fun _ => ENNReal.ofReal (ε' + ε')) z.2 := by
    intro z
    by_cases hz : z.2 ∈ K
    · rw [indicator_of_mem hz, ENNReal.ofReal_add hε'.le hε'.le]
      exact (startError_le hr hρ hB huc z).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal htail))
    · rw [startError_eq_zero r hz]
      exact zero_le
  calc ∫⁻ z, startError r F z * ENNReal.ofReal (heatKernel u (z.2 - z.1))
      ≤ ∫⁻ z, K.indicator (fun _ => ENNReal.ofReal (ε' + ε')) z.2 *
          ENNReal.ofReal (heatKernel u (z.2 - z.1)) :=
        lintegral_mono fun z => mul_le_mul_left (hpt z) _
    _ = _ := lintegral_indicator_snd hKm _ hu
    _ ≤ _ := h₂

/-- The end smoothing error is measurable. -/
public theorem measurable_endError (r : ℝ) {F : Plane × Plane → ℝ} (hF : Measurable F) :
    Measurable (endError r F) := by
  have h1 : Measurable fun p : (Plane × Plane) × Plane =>
      ENNReal.ofReal |F (p.1.1, p.2) - F p.1| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hF.comp (measurable_fst.fst.prodMk measurable_snd)).sub (hF.comp measurable_fst)))
  have hf : Measurable fun p : (Plane × Plane) × Plane =>
      ENNReal.ofReal |F (p.1.1, p.2) - F p.1| * ENNReal.ofReal (heatKernel r (p.2 - p.1.2)) :=
    h1.mul (measurable_heat r measurable_snd measurable_fst.snd)
  unfold endError
  exact hf.lintegral_prod_right'

/-- The start smoothing error is measurable. -/
public theorem measurable_startError (r : ℝ) {F : Plane × Plane → ℝ} (hF : Measurable F) :
    Measurable (startError r F) := by
  have h1 : Measurable fun p : (Plane × Plane) × Plane =>
      ENNReal.ofReal |F (p.2, p.1.2) - F p.1| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hF.comp (measurable_snd.prodMk measurable_fst.snd)).sub (hF.comp measurable_fst)))
  have hf : Measurable fun p : (Plane × Plane) × Plane =>
      ENNReal.ofReal |F (p.2, p.1.2) - F p.1| * ENNReal.ofReal (heatKernel r (p.1.1 - p.2)) :=
    h1.mul (measurable_heat r measurable_fst.fst measurable_snd)
  unfold startError
  exact hf.lintegral_prod_right'

/-- **The mean of a tested kernel is bounded**, uniformly in the time `u > 0`:
`∫∫ F(x,y) p_u(y-x) dx dy ≤ A < ∞`. -/
public theorem exists_lintegral_heat_le {F : Plane × Plane → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ u, 0 < u →
      ∫⁻ z, ENNReal.ofReal (F z) * ENNReal.ofReal (heatKernel u (z.2 - z.1)) ≤ A := by
  obtain ⟨B, hB⟩ := hFc.bounded_above_of_compact_support hFs
  set K := Prod.fst '' tsupport F
  have hKc : IsCompact K := hFs.isCompact.image continuous_fst
  refine ⟨ENNReal.ofReal B * volume K,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne, fun u hu => ?_⟩
  have hpt : ∀ z : Plane × Plane,
      ENNReal.ofReal (F z) ≤ K.indicator (fun _ => ENNReal.ofReal B) z.1 := by
    intro z
    by_cases hz : z.1 ∈ K
    · rw [indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self (F z)).trans (hB z))
    · rw [indicator_of_notMem hz]
      have h0 : F z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ⟨z, h, rfl⟩
      simp [h0]
  calc ∫⁻ z, ENNReal.ofReal (F z) * ENNReal.ofReal (heatKernel u (z.2 - z.1))
      ≤ ∫⁻ z, K.indicator (fun _ => ENNReal.ofReal B) z.1 *
          ENNReal.ofReal (heatKernel u (z.2 - z.1)) :=
        lintegral_mono fun z => mul_le_mul_left (hpt z) _
    _ = _ := lintegral_indicator_fst hKc.measurableSet _ hu

end KPZ.SHF.ModulusProof
