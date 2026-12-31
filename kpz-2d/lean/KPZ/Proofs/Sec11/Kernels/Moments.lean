module

public import KPZ.Proofs.Sec11.Kernels.Short
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Moment bounds for finite collections of the weighted gains. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {η : Mollifier} {Cw δ cStar G : ℝ}

@[expose] public noncomputable def gainEnvelope (W : KernelScale Cw) (η : Mollifier) (α β : ℝ)
    (I : Finset (ℝ × ℝ)) (ω : W.Ω) : ℝ≥0∞ :=
  1 + ∑ v ∈ I, ENNReal.ofReal ((v.2 - v.1) ^ (-β)) *
    weightedGain α (fun x y => W.gain η v.1 v.2 x y ω)

public theorem gain_le_envelope (W : KernelScale Cw) (η : Mollifier) {α β : ℝ}
    {I : Finset (ℝ × ℝ)} {v : ℝ × ℝ} (hv : v ∈ I) (ht : v.1 < v.2) (ω : W.Ω) :
    weightedGain α (fun x y => W.gain η v.1 v.2 x y ω) ≤
      ENNReal.ofReal ((v.2 - v.1) ^ β) * gainEnvelope W η α β I ω := by
  let d := v.2 - v.1
  let X := weightedGain α (fun x y => W.gain η v.1 v.2 x y ω)
  have hd : 0 < d := sub_pos.2 ht
  have hp := Real.rpow_pos_of_pos hd β
  have he : ENNReal.ofReal (d ^ β) * ENNReal.ofReal (d ^ (-β)) = 1 := by
    rw [← ENNReal.ofReal_mul hp.le, ← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero,
      ENNReal.ofReal_one]
  calc
    X = ENNReal.ofReal (d ^ β) * (ENNReal.ofReal (d ^ (-β)) * X) := by
      rw [← mul_assoc, he, one_mul]
    _ ≤ _ := by
      apply mul_le_mul_right
      exact (Finset.single_le_sum (f := fun v => ENNReal.ofReal ((v.2 - v.1) ^ (-β)) *
        weightedGain α (fun x y => W.gain η v.1 v.2 x y ω)) (fun _ _ => zero_le) hv).trans
          (le_add_of_nonneg_left zero_le)

public theorem norm_scaled {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ≥0∞} (hY : AEStronglyMeasurable Y P) (r : ℝ≥0∞) (a : ℝ≥0∞) :
    eLpNorm (fun ω => a * Y ω) r P ≤ a * eLpNorm Y r P :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r
    ((aemeasurable_const.mul hY.aemeasurable).aestronglyMeasurable)
    (Eventually.of_forall fun _ => le_rfl)

public theorem eLpNorm_finset_sum {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (I : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    eLpNorm (fun ω => ∑ i ∈ I, f i ω) r P ≤ ∑ i ∈ I, eLpNorm (f i) r P := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi hI =>
    simp only [Finset.sum_insert hi]
    exact (eLpNorm_add_le (f := f i) (g := fun ω => ∑ j ∈ I, f j ω) hr).trans
      (add_le_add le_rfl hI)

public theorem envelope_bound (hbox : PeriodicBoxBounds.Stmt) (hCw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (S : ℕ → KernelScale Cw), IsJointScaling η S →
      ∀ (I : Finset (ℝ × ℝ)), (∀ v ∈ I, 0 < v.2 - v.1 ∧ v.2 - v.1 ≤ 1 / ε) →
      ∀ᶠ n in atTop,
        let V := gainEnvelope (S n) η (δ / (2 + 2 * cStar)) (3 * δ / 4) I
        Measurable V ∧ eLpNorm V (ENNReal.ofReal p) (S n).P ≤ ENNReal.ofReal (1 + I.card * B) := by
  obtain ⟨B, hB, hshort⟩ := short_bound hbox hCw hg hp hε hε1
  refine ⟨B, hB, ?_⟩
  intro S hS I hI
  let α := δ / (2 + 2 * cStar)
  let β := 3 * δ / 4
  let r := ENNReal.ofReal p
  let X (n : ℕ) (v : ℝ × ℝ) (ω : (S n).Ω) :=
    weightedGain α (fun x y => (S n).gain η v.1 v.2 x y ω)
  have hr : 1 ≤ r := by simpa only [r, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hb (v : ℝ × ℝ) (hv : v ∈ I) :
      ∀ᶠ n in atTop, Measurable (X n v) ∧ eLpNorm (X n v) r (S n).P ≤
        ENNReal.ofReal (B * (v.2 - v.1) ^ β) := by
    have hh := hshort S hS v.1 (v.2 - v.1) (hI v hv).1 (hI v hv).2
    have ht : v.1 < v.2 := sub_pos.1 (hI v hv).1
    filter_upwards [hh, (hS.1.atTop_mul_const (sub_pos.2 ht)).eventually_ge_atTop 2] with n hn ht'
    exact ⟨measurable_weightedGain (S n) η α v.1 v.2 (by linarith only [ht']),
      by
        have htime : v.1 + (v.2 - v.1) = v.2 := by ring
        simpa only [htime, X, β, r] using hn.2⟩
  filter_upwards [(Filter.eventually_all_finset I).2 hb] with n hn
  let Y := fun v ω => ENNReal.ofReal ((v.2 - v.1) ^ (-β)) * X n v ω
  let V := gainEnvelope (S n) η α β I
  change Measurable V ∧ _
  have hY (v : ℝ × ℝ) (hv : v ∈ I) : Measurable (Y v) := measurable_const.mul (hn v hv).1
  refine ⟨measurable_const.add (Finset.measurable_sum _ hY), ?_⟩
  have hYb (v : ℝ × ℝ) (hv : v ∈ I) : eLpNorm (Y v) r (S n).P ≤ ENNReal.ofReal B := by
    have hd := (hI v hv).1
    let d := v.2 - v.1
    calc
      _ ≤ ENNReal.ofReal (d ^ (-β)) * eLpNorm (X n v) r (S n).P :=
        norm_scaled (hn v hv).1.aestronglyMeasurable r _
      _ ≤ ENNReal.ofReal (d ^ (-β)) * ENNReal.ofReal (B * d ^ β) :=
        mul_le_mul_right (hn v hv).2 _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
        have he : d ^ (-β) * (B * d ^ β) = B := by
          rw [mul_left_comm, ← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero, mul_one]
        rw [he]
  have hnorm := (eLpNorm_add_le (f := fun _ : (S n).Ω => (1 : ℝ≥0∞))
    (g := fun ω => ∑ v ∈ I, Y v ω) (μ := (S n).P) hr).trans
      (add_le_add le_rfl (eLpNorm_finset_sum (S n).P hr I Y))
  refine hnorm.trans ?_
  rw [eLpNorm_const _ (zero_lt_one.trans_le hr).ne' (NeZero.ne (S n).P),
    measure_univ, ENNReal.one_rpow, mul_one, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  apply add_le_add le_rfl
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum hYb

public theorem ae_finite_enorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞}
    {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ∞) (hX : MemLp X r P) :
    ∀ᵐ ω ∂P, X ω ≠ ∞ := by
  have h := ae_lt_top' (hX.aemeasurable.pow_const r.toReal)
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hr hr' hX).ne
  filter_upwards [h] with ω hw
  intro ht
  exact hw.ne (by rw [ht, ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hr hr')])

public theorem tail_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : Measurable X) {B R : ℝ} (hR : 0 < R)
    (hb : eLpNorm X 1 P ≤ ENNReal.ofReal B) :
    P {ω | ENNReal.ofReal R < X ω} ≤ ENNReal.ofReal B / ENNReal.ofReal R := by
  have hi := meas_ge_le_lintegral_div (μ := P) hX.aemeasurable (ENNReal.ofReal_pos.2 hR).ne' ENNReal.ofReal_ne_top
  change P {ω | ENNReal.ofReal R ≤ X ω} ≤ (∫⁻ ω, ‖X ω‖ₑ ∂P) / ENNReal.ofReal R at hi
  rw [← eLpNorm_one_eq_lintegral_enorm hX.aestronglyMeasurable (μ := P)] at hi
  have hsub : {ω | ENNReal.ofReal R < X ω} ⊆ {ω | ENNReal.ofReal R ≤ X ω} :=
    fun ω h => show ENNReal.ofReal R ≤ X ω from le_of_lt (show ENNReal.ofReal R < X ω from h)
  exact (measure_mono hsub).trans (hi.trans (ENNReal.div_le_div_right hb _))

public theorem norm_square {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : Measurable X) (p : ℝ) :
    eLpNorm (fun ω => X ω ^ 2) (ENNReal.ofReal p) P =
      eLpNorm X (ENNReal.ofReal p * 2) P ^ 2 := by
  have h := eLpNorm_enorm_rpow (μ := P) (p := ENNReal.ofReal p) X hX.aestronglyMeasurable
    (q := ((2 : ℕ) : ℝ)) (by norm_num)
  change eLpNorm (fun ω => X ω ^ ((2 : ℕ) : ℝ)) (ENNReal.ofReal p) P = _ at h
  have h2 : ENNReal.ofReal ((2 : ℕ) : ℝ) = 2 := by norm_num
  simpa only [ENNReal.rpow_natCast, h2] using h

public theorem norm_bad {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {p : ℝ} (hp : 0 < p) (E : Set Ω)
    (hE : MeasurableSet E) :
    eLpNorm (E.indicator X) (ENNReal.ofReal p) P ≤
      eLpNorm X (ENNReal.ofReal (2 * p)) P * P E ^ (1 / p - 1 / (2 * p)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hE]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict E)
    (ENNReal.ofReal_le_ofReal (show p ≤ 2 * p by linarith)) hX.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (show 0 ≤ 2 * p by positivity)] at h
  exact h.trans (mul_le_mul_left (eLpNorm_restrict_le X _ P E) _)

end KPZ.KernelEstimates
