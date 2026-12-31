module

public import KPZ.Defs.Observations
import KPZ.Proofs.Sec06.Expansion.FreeLaw
import KPZ.Proofs.Sec06.Analysis.HeatRatio
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Common.CellDecomposition

/-! The periodized heat ratio that changes the initial sampling time,
Step 6 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

/-- Ratio of the time-one heat density to the long-initial heat density. -/
@[expose] public noncomputable def shortInitialRatio (l : ℝ≥0∞) (T : ℝ) (x : Plane) : ℝ :=
  periodize l (heatKernel 1) x / periodize l (heatKernel (1+T)) x

private theorem heatKernel_pos {s : ℝ} (hs : 0 < s) (x : Plane) : 0 < heatKernel s x := by
  unfold heatKernel
  positivity [Real.pi_pos]

private theorem heatKernel_measurable (s : ℝ) : Measurable (heatKernel s) := by
  unfold heatKernel
  fun_prop

public theorem heatRatio_planar_bound {T : ℝ} (hT : T ∈ Icc 0 1) (x : Plane) :
    0 < heatKernel 1 x / heatKernel (1+T) x ∧ heatKernel 1 x / heatKernel (1+T) x ≤ 2 := by
  have hs : 0 < 1+T := by linarith only [hT.1]
  refine ⟨div_pos (heatKernel_pos one_pos x) (heatKernel_pos hs x),?_⟩
  apply (div_le_iff₀ (heatKernel_pos hs x)).mpr
  unfold heatKernel
  have h : Real.exp (-‖x‖^2/(2*1)) ≤ Real.exp (-‖x‖^2/(2*(1+T))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [hT.1])
  have hr : (2 * Real.pi * 1)⁻¹ ≤ 2 * (2 * Real.pi * (1+T))⁻¹ := by
    rw [inv_eq_one_div,inv_eq_one_div,← mul_div_assoc,mul_one,mul_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [Real.pi_pos,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hT.2)]
  rw [← mul_assoc]
  exact mul_le_mul hr h (Real.exp_pos _).le (by positivity)

private theorem measurable_periodized_heat (l : ℝ≥0∞) (s : ℝ) :
    Measurable (periodize l (heatKernel s)) := by
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  exact Measurable.tsum (fun β : lattice l =>
    (heatKernel_measurable s).comp (measurable_id.sub_const (β : Plane)))

public theorem shortInitialRatio_data {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Icc 0 1) :
    Measurable (shortInitialRatio l T) ∧ IsPeriodic l (shortInitialRatio l T) ∧
      ∀ x, 0 < shortInitialRatio l T x ∧ shortInitialRatio l T x ≤ 2 := by
  have hs : 0 < 1+T := by linarith only [hT.1]
  have hL := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  refine ⟨(measurable_periodized_heat l _).div (measurable_periodized_heat l _),?_⟩
  constructor
  · intro β hβ x
    unfold shortInitialRatio
    rw [WeightAux.periodize_add_lattice l _ x hβ,WeightAux.periodize_add_lattice l _ x hβ]
  · intro x
    have hden := freeHeat_periodized_pos hL hs x
    refine ⟨div_pos (freeHeat_periodized_pos hL one_pos x) hden,?_⟩
    apply (div_le_iff₀ hden).mpr
    have h₁ := freeHeat_summable hL one_pos x
    have h₂ := freeHeat_summable hL hs x
    change (∑' β : lattice l, heatKernel 1 (x-β)) ≤ 2*(∑' β : lattice l, heatKernel (1+T) (x-β))
    rw [← tsum_mul_left]
    exact h₁.tsum_le_tsum (fun β => (div_le_iff₀ (heatKernel_pos hs _)).mp
      (heatRatio_planar_bound hT (x-β)).2) (h₂.mul_left 2)

/-- The two ratios differ by an exponentially small amount in the central
quarter of the period. -/
public theorem shortInitialRatio_comparison :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ →
      ∀ {T : ℝ}, T ∈ Icc 0 1 → ∀ x, ‖x‖ ≤ l.toReal/4 →
        |shortInitialRatio l T x - heatKernel 1 x / heatKernel (1+T) x| ≤
          C * Real.exp (-c*l.toReal^2) := by
  obtain ⟨c,C,hc,hC,h⟩ := periodisedHeatRatio_partComparison
  refine ⟨c,2*C,hc,by positivity,?_⟩
  intro l hl hlt T hT x hx
  let f (y : Plane) := heatKernel 1 y / heatKernel (1+T) y
  have hfm : Measurable f := (heatKernel_measurable _).div (heatKernel_measurable _)
  have hfb (y) : |f y| ≤ 2 := (abs_of_pos (heatRatio_planar_bound hT y).1).trans_le
    (heatRatio_planar_bound hT y).2
  have hsf : (1+T) ∈ Icc (1:ℝ) 2 := ⟨by linarith only [hT.1],by linarith only [hT.2]⟩
  have h' := (h l hl hlt (1+T) hsf 2 (by norm_num) f hfm hfb).2 x hx
  have hheat : (fun y => heatKernel (1+T) y * f y) = heatKernel 1 := by
    funext y
    dsimp only [f]
    rw [mul_div_cancel₀]
    exact (heatKernel_pos (by linarith only [hT.1] : 0 < 1+T) y).ne'
  rw [hheat,mul_comm C 2] at h'
  exact h'

/-- Folding a nonnegative measurable periodic test times a heat density. -/
public theorem heat_lintegral_periodic {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {g : Plane → ℝ≥0∞} (hg : Measurable g)
    (hp : ∀ (x : Plane) (β : lattice l), g (x+β) = g x) :
    (∫⁻ y, ENNReal.ofReal (heatKernel s y)*g y) =
      ∫⁻ y in cell l, ENNReal.ofReal (periodize l (heatKernel s) y)*g y := by
  have hL := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  have hm : Measurable (fun x => ENNReal.ofReal (heatKernel s x) * g x) :=
    (heatKernel_measurable s).ennreal_ofReal.mul hg
  rw [← KPZ.lintegral_cell_tsum_translate (zero_lt_one.trans_le hl) hm]
  apply lintegral_congr
  intro x
  simp only [hp,ENNReal.tsum_mul_right]
  change moments_periodizeENN l (fun y => ENNReal.ofReal (heatKernel s y)) x * g x = _
  rw [← moments_periodizeENN_ofReal l (fun y => (heatKernel_pos hs y).le)
    (freeHeat_summable hL hs x)]

/-- The periodic sampling density of the lifted maximiser on one cell. -/
public theorem maximiser_lintegral_periodic {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h)
    {g : Plane → ℝ≥0∞} (hg : Measurable g)
    (hp : ∀ (x : Plane) (β : lattice l), g (x+β) = g x) :
    (∫⁻ y, g y ∂maximiser s h 0) = ∫⁻ y in cell l,
      ENNReal.ofReal (periodize l (heatKernel s) y) *
      (ENNReal.ofReal (Real.exp (h y - smoothedHeight s h 0))*g y) := by
  let w (y : Plane) := ENNReal.ofReal (Real.exp (h y - smoothedHeight s h 0))
  have hw : Measurable w := (Real.continuous_exp.measurable.comp
    (h.continuous.measurable.sub_const _)).ennreal_ofReal
  have he (y : Plane) : ENNReal.ofReal (heatKernel s (0-y)*Real.exp (h y - smoothedHeight s h 0)) =
      ENNReal.ofReal (heatKernel s y)*w y := by
    have hh' : heatKernel s (0-y) = heatKernel s y := by simp only [zero_sub,heatKernel,norm_neg]
    rw [hh',ENNReal.ofReal_mul (heatKernel_pos hs y).le]
  unfold maximiser
  simp_rw [he]
  have hmw : Measurable (fun y => ENNReal.ofReal (heatKernel s y)*w y) :=
    (heatKernel_measurable s).ennreal_ofReal.mul hw
  rw [lintegral_withDensity_eq_lintegral_mul _ hmw hg]
  simp only [Pi.mul_apply,mul_assoc]
  exact heat_lintegral_periodic hl hlt hs (hw.mul hg)
    (fun x β => by dsimp only [w]; rw [hh β β.property x,hp x β])

/-- The factor relating periodic short and long sample integrals is the
exponential of the difference of the smoothing counterterms. -/
public theorem shortInitial_lintegral_change {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Icc 0 1) {h : Height} (hh : IsPeriodic l h)
    {g : Plane → ℝ≥0∞} (hg : Measurable g)
    (hp : ∀ (x : Plane) (β : lattice l), g (x+β) = g x) :
    (∫⁻ y, g y ∂maximiser 1 h 0) =
      ENNReal.ofReal (Real.exp (smoothedHeight (1+T) h 0 - smoothedHeight 1 h 0)) *
        ∫⁻ y, ENNReal.ofReal (shortInitialRatio l T y)*g y ∂maximiser (1+T) h 0 := by
  have hL := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  have hs : 0 < 1+T := by linarith only [hT.1]
  obtain ⟨hm,hper,hb⟩ := shortInitialRatio_data hl hlt hT
  rw [maximiser_lintegral_periodic hl hlt one_pos hh hg hp,
    maximiser_lintegral_periodic hl hlt hs hh (g := fun y => ENNReal.ofReal (shortInitialRatio l T y)*g y)
      (hm.ennreal_ofReal.mul hg)
      (fun x β => by simp only [hper β β.property x,hp x β]),
    ← lintegral_const_mul _ (by
      have hh₁ := (measurable_periodized_heat l (1+T)).ennreal_ofReal
      have hh₂ := (Real.continuous_exp.measurable.comp
        (h.continuous.measurable.sub_const (smoothedHeight (1+T) h 0))).ennreal_ofReal
      exact hh₁.mul (hh₂.mul (hm.ennreal_ofReal.mul hg)))]
  apply lintegral_congr
  intro y
  have hheat : periodize l (heatKernel (1+T)) y * shortInitialRatio l T y =
      periodize l (heatKernel 1) y := by
    unfold shortInitialRatio
    exact mul_div_cancel₀ _ (freeHeat_periodized_pos hL hs y).ne'
  have he := congrArg ENNReal.ofReal hheat
  rw [ENNReal.ofReal_mul (freeHeat_periodized_pos hL hs y).le] at he
  have ha :
      ENNReal.ofReal (Real.exp (smoothedHeight (1+T) h 0 - smoothedHeight 1 h 0)) *
        ENNReal.ofReal (Real.exp (h y - smoothedHeight (1+T) h 0)) =
      ENNReal.ofReal (Real.exp (h y - smoothedHeight 1 h 0)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  calc
    _ = (ENNReal.ofReal (periodize l (heatKernel (1+T)) y) *
        ENNReal.ofReal (shortInitialRatio l T y)) *
        ((ENNReal.ofReal (Real.exp (smoothedHeight (1+T) h 0 - smoothedHeight 1 h 0)) *
          ENNReal.ofReal (Real.exp (h y - smoothedHeight (1+T) h 0)))*g y) := by rw [he,ha]
    _ = _ := by ac_rfl

/-- In the short-initial replacement the probability normalization is the
mean of the periodic heat ratio under the long-initial sample law. -/
public theorem shortInitial_normalizer {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Icc 0 1) {h : Height} (hh : IsPeriodic l h)
    [IsProbabilityMeasure (maximiser 1 h 0)] [IsProbabilityMeasure (maximiser (1+T) h 0)] :
    let Z := ∫ y, shortInitialRatio l T y ∂maximiser (1+T) h 0
    0 < Z ∧ Z ≤ 2 ∧ Z * Real.exp (smoothedHeight (1+T) h 0-smoothedHeight 1 h 0) = 1 := by
  intro Z
  obtain ⟨hm,_,hb⟩ := shortInitialRatio_data hl hlt hT
  have hn := shortInitial_lintegral_change hl hlt hT hh (g := fun _ => 1)
    measurable_const (fun _ _ => rfl)
  simp only [lintegral_one,measure_univ,mul_one] at hn
  have he := congrArg ENNReal.toReal hn
  simp only [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at he
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (hb y).1.le)
    hm.aestronglyMeasurable] at he
  change 1 = Real.exp (smoothedHeight (1+T) h 0-smoothedHeight 1 h 0)*Z at he
  have hi : Integrable (shortInitialRatio l T) (maximiser (1+T) h 0) :=
    Integrable.of_bound hm.aestronglyMeasurable 2
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_pos (hb y).1]; exact (hb y).2)
  refine ⟨pos_of_mul_pos_right (he.symm.trans_gt zero_lt_one) (Real.exp_pos _).le,?_,?_⟩
  · have hle := integral_mono hi (integrable_const (2:ℝ)) (fun y => (hb y).2)
    simpa only [integral_const,probReal_univ,one_smul] using hle
  · rw [mul_comm,← he]

end KPZ.Expansion
