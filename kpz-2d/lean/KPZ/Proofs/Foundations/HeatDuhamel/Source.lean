module

public import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import KPZ.Proofs.Foundations.HeatDuhamel.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Cell

/-! The centred gradient product from Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators

namespace KPZ.Foundations.HeatDuhamel

@[expose] def source (l : ℝ≥0∞) (s : ℝ) (a b : Height) (x : Plane) : ℝ :=
  let g := fun y => inner ℝ (gradient a y) (gradient b y)
  heatFlow s g x - cellMean l g

private theorem measurable_heatFlow_param {T : Type*} [MeasurableSpace T]
    {g : T → Plane → ℝ} {r : T → ℝ} (hg : Measurable (Function.uncurry g))
    (hr : Measurable r) :
    Measurable (fun z : T × Plane => heatFlow (r z.1) (g z.1) z.2) := by
  have hk : Measurable (fun z : ℝ × Plane => heatKernel z.1 z.2) := by
    unfold heatKernel
    fun_prop
  have hm₁ : Measurable (fun z : (T × Plane) × Plane => (r z.1.1,z.2)) :=
    (hr.comp measurable_fst.fst).prodMk measurable_snd
  have hm₂ : Measurable (fun z : (T × Plane) × Plane => (z.1.1,z.1.2-z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  have hk' : Measurable (fun z : (T × Plane) × Plane => heatKernel (r z.1.1) z.2) := hk.comp hm₁
  have hg' : Measurable (fun z : (T × Plane) × Plane => g z.1.1 (z.1.2-z.2)) := hg.comp hm₂
  have h := hk'.mul hg'
  have ht : MeasurableSet {z : T × Plane | 0 < r z.1} :=
    measurableSet_lt measurable_const (hr.comp measurable_fst)
  unfold heatFlow
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Plane))).measurable.ite ht hg

theorem measurable_source {T : Type*} [MeasurableSpace T]
    {a b : T → Height} {r : T → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hr : Measurable r) (l : ℝ≥0∞) :
    Measurable (fun z : T × Plane => source l (r z.1) (a z.1) (b z.1) z.2) := by
  let g (t : T) (y : Plane) := inner ℝ (gradient (a t) y) (gradient (b t) y)
  have hga : Measurable (fun z : T × Plane => gradient (a z.1) z.2) :=
    measurable_height_gradient.comp ((ha.comp measurable_fst).prodMk measurable_snd)
  have hgb : Measurable (fun z : T × Plane => gradient (b z.1) z.2) :=
    measurable_height_gradient.comp ((hb.comp measurable_fst).prodMk measurable_snd)
  have hi : Continuous (fun z : Plane × Plane => inner ℝ z.1 z.2) := by fun_prop
  have hg : Measurable (Function.uncurry g) :=
    hi.measurable.comp (hga.prodMk hgb)
  have hm : Measurable (fun t => cellMean l (g t)) := by
    unfold cellMean
    exact (hg.stronglyMeasurable.integral_prod_right (ν := volume.restrict (cell l))).measurable.const_mul _
  exact (measurable_heatFlow_param hg hr).sub (hm.comp measurable_fst)

private theorem gradient_contDiff {j : ℕ} {a : Plane → ℝ}
    (ha : ContDiff ℝ ((j+1 : ℕ) : ℕ∞) a) : ContDiff ℝ (j : ℕ∞) (gradient a) := by
  exact (InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.contDiff.comp
    (ha.fderiv_right (by exact_mod_cast le_rfl))

private theorem gradient_periodic {l : ℝ≥0∞} {a : Plane → ℝ} (ha : IsPeriodic l a)
    (v : Plane) (hv : v ∈ lattice l) (x : Plane) : gradient a (x+v) = gradient a x := by
  unfold gradient
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := a) (x := x) v
  rw [funext (ha v hv)] at h
  rw [← h]

private theorem norm_iterated_gradient (i : ℕ) (f : Plane → ℝ) (x : Plane) :
    ‖iteratedFDeriv ℝ i (gradient f) x‖ = ‖iteratedFDeriv ℝ (i+1) f x‖ := by
  change ‖iteratedFDeriv ℝ i ((InnerProductSpace.toDual ℝ Plane).symm ∘ fderiv ℝ f) x‖ = _
  rw [(InnerProductSpace.toDual ℝ Plane).symm.norm_iteratedFDeriv_comp_left,
    norm_iteratedFDeriv_fderiv]

private theorem heatFlow_sub_const {s : ℝ} (hs : 0 < s) {g : Plane → ℝ}
    (hg : Measurable g) {K : ℝ} (hK : ∀ x, |g x| ≤ K) (m : ℝ) :
    heatFlow s (fun x => g x - m) = fun x => heatFlow s g x - m := by
  funext x
  simp only [heatFlow, ite_eq_left hs, mul_sub]
  have hi : Integrable (fun y => heatKernel s y * g (x-y)) := by
    have hk : Integrable (heatKernel s) := by
      change Integrable (fun y : Plane => heatKernel s y)
      simpa only [heatKernel, zero_sub, norm_neg] using HeightHeat.kernel_integrable hs (0 : Plane)
    refine (hk.mul_const K).mono' (Measurable.aestronglyMeasurable ?_)
      (Filter.Eventually.of_forall fun y => ?_)
    · exact (by unfold heatKernel; fun_prop : Measurable (heatKernel s)).mul
        (hg.comp (measurable_const.sub measurable_id))
    · rw [norm_mul, Real.norm_of_nonneg (HeightHeat.kernel_pos hs y).le, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hK _) (HeightHeat.kernel_pos hs _).le
  have hk : Integrable (fun y : Plane => heatKernel s y) := by
    simpa only [heatKernel, zero_sub, norm_neg] using HeightHeat.kernel_integrable hs (0 : Plane)
  have hm : (∫ y : Plane, heatKernel s y) = 1 := by
    simpa only [heatKernel, zero_sub, norm_neg] using HeightHeat.kernel_mass hs (0 : Plane)
  rw [integral_sub hi (hk.mul_const m), integral_mul_const, hm, one_mul]

theorem source_bound {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {j : ℕ} {c D : ℝ} (hD : 1 ≤ D)
    (hgap : ∀ {f : Plane → ℝ}, ContDiff ℝ (j : ℕ∞) f → IsPeriodic l f →
      cellMean l f = 0 → ∀ s : ℝ, 0 ≤ s →
      spatialCnNorm j (heatFlow s f) ≤ ENNReal.ofReal (D * Real.exp (-c * s)) *
        spatialCnNorm j f)
    {a b : Height} (ha : ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (a : Plane → ℝ))
    (hb : ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (b : Plane → ℝ))
    (hpa : IsPeriodic l a) (hpb : IsPeriodic l b) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ (j : ℕ∞) (source l s a b) ∧ IsPeriodic l (source l s a b) ∧
      cellMean l (source l s a b) = 0 ∧
      ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (source l s a b) x‖ ≤
        (D * (2 * 2^j)) * Real.exp (-c*s) *
          (spatialCnNorm (j+1) a).toReal * (spatialCnNorm (j+1) b).toReal := by
  let A := (spatialCnNorm (j+1) a).toReal
  let B := (spatialCnNorm (j+1) b).toReal
  let g (x : Plane) := inner ℝ (gradient a x) (gradient b x)
  let u := fun x => g x - cellMean l g
  let N : ℝ := 2^j * A * B
  have hc : ContDiff ℝ (j : ℕ∞) g :=
    ((innerSL ℝ (E := Plane)).contDiff.comp (gradient_contDiff ha)).clm_apply (gradient_contDiff hb)
  have hp : IsPeriodic l g := by
    intro v hv x
    simp only [g, gradient_periodic hpa v hv x, gradient_periodic hpb v hv x]
  have hgn (i : ℕ) (hi : i ≤ j) (x : Plane) : ‖iteratedFDeriv ℝ i g x‖ ≤ N := by
    refine ((innerSL ℝ (E := Plane)).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (gradient_contDiff ha) (gradient_contDiff hb) x (by exact_mod_cast hi) (norm_innerSL_le ℝ)).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range (i+1), (i.choose k : ℝ) * A * B := by
        apply Finset.sum_le_sum
        intro k hk
        have hki := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        simp only [norm_iterated_gradient]
        gcongr
        · exact norm_iterated_le_toReal (Nat.succ_le_succ (hki.trans hi))
            (spatialCnNorm_lt_top hl hlt ha hpa) x
        · exact norm_iterated_le_toReal (Nat.succ_le_succ ((Nat.sub_le _ _).trans hi))
            (spatialCnNorm_lt_top hl hlt hb hpb) x
      _ = 2^i * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
        norm_num
      _ ≤ N := by
        dsimp only [N]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi) (by positivity)) (by positivity)
  have hgb (x : Plane) : |g x| ≤ N := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hgn 0 (Nat.zero_le j) x
  have hm : |cellMean l g| ≤ N :=
    abs_le.mpr (Tools.cellMean_mem_Icc hl hlt (h := ⟨g, hc.continuous⟩)
      (fun x => (abs_le.mp (hgb x)).1) (fun x => (abs_le.mp (hgb x)).2))
  have hu : ContDiff ℝ (j : ℕ∞) u := hc.sub contDiff_const
  have hup : IsPeriodic l u := fun v hv x => congrArg (fun y => y - cellMean l g) (hp v hv x)
  have hum : cellMean l u = 0 := by
    let : IsFiniteMeasure ((volume : Measure Plane).restrict (cell l)) :=
      KPZ.isFiniteMeasure_cell hl hlt
    have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
    have hv : (volume (cell l)).toReal = l.toReal ^ 2 := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
      rw [Tools.volume_cell hL, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le]
    unfold cellMean u
    rw [integral_sub (integrable_cell_of_bound hl hlt hc.continuous.measurable (fun x => hgb x))
      (integrable_const _), setIntegral_const, Measure.real, hv, smul_eq_mul, cellMean]
    field_simp
    ring
  have hun (i : ℕ) (hi : i ≤ j) (x : Plane) : ‖iteratedFDeriv ℝ i u x‖ ≤ 2*N := by
    by_cases hz : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero]
      exact (norm_sub_le _ _).trans (by simp only [Real.norm_eq_abs]; linarith only [hm, hgb x])
    · have hci : ContDiff ℝ (i : ℕ∞) g := hc.of_le (by exact_mod_cast hi)
      rw [show u = g - fun _ => cellMean l g from rfl, iteratedFDeriv_sub_apply hci.contDiffAt
        contDiffAt_const, iteratedFDeriv_const_of_ne hz]
      simp only [Pi.zero_apply, sub_zero]
      exact (hgn i hi x).trans (by
        have hN : 0 ≤ N := by positivity
        linarith only [hN])
  have he : source l s a b = heatFlow s u := (heatFlow_sub_const hs hc.continuous.measurable hgb _).symm
  rw [he]
  refine ⟨(heatFlow_contDiff_iterated hl hlt hu hup hs).1, heatFlow_periodic hup s, ?_, ?_⟩
  · have hub (x : Plane) : ‖u x‖ ≤ 2*N := by
      simpa only [norm_iteratedFDeriv_zero] using hun 0 (Nat.zero_le j) x
    rw [cellMean_heatFlow hl hlt hu.continuous.measurable hup hub, hum]
  · have hUN : spatialCnNorm j u ≤ ENNReal.ofReal (2*N) := by
      unfold spatialCnNorm
      refine iSup_le fun i => iSup_le fun x => ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hun i (Nat.le_of_lt_succ i.isLt) x)
    intro i hi x
    have hh : ‖iteratedFDeriv ℝ i (heatFlow s u) x‖ₑ ≤
        ENNReal.ofReal (D * Real.exp (-c*s)) * ENNReal.ofReal (2*N) :=
      (iterated_enorm_le_spatialCnNorm hi (heatFlow s u) x).trans
        ((hgap hu hup hum s hs.le).trans (by gcongr))
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D * Real.exp (-c*s)), ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
    convert hh using 1
    dsimp only [N, A, B]
    ring

end KPZ.Foundations.HeatDuhamel
