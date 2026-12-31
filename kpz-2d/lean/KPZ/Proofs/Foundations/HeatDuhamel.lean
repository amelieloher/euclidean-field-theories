module

import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
public import KPZ.Statements.Foundations.LinearField
import KPZ.Proofs.Foundations.HeatDuhamel.Source
import KPZ.Proofs.Foundations.HeatDuhamel.Measurable
import KPZ.Proofs.Foundations.HeatDuhamel.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import KPZ.Proofs.Common.Cell

/-! The centred heat gap and the quadratic past convolution of Step 2 of the proof of Lemma 7.1. -/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open HeatDuhamel

private theorem past_section {μ : Measure ℝ} [SFinite μ] {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {j : ℕ} {F : ℝ → Plane → ℝ} {M : ℝ → ℝ}
    (hF : Measurable (Function.uncurry F)) (hM : Integrable M μ)
    (hMm : Measurable M)
    (h : ∀ᵐ s ∂μ, ContDiff ℝ (j : ℕ∞) (F s) ∧ IsPeriodic l (F s) ∧
      cellMean l (F s) = 0 ∧ ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (F s) x‖ ≤ M s) :
    (∀ x, Integrable (fun s => F s x) μ) ∧
      (ContDiff ℝ (j : ℕ∞) (fun x => (1/2 : ℝ) * ∫ s, F s x ∂μ) ∧
        IsPeriodic l (fun x => (1/2 : ℝ) * ∫ s, F s x ∂μ) ∧
        cellMean l (fun x => (1/2 : ℝ) * ∫ s, F s x ∂μ) = 0) ∧
      spatialCnNorm j (fun x => (1/2 : ℝ) * ∫ s, F s x ∂μ) ≤
        ENNReal.ofReal ((1/2 : ℝ) * ∫ s, M s ∂μ) := by
  have hnorm : ∀ᵐ s ∂μ, ∀ x, ‖F s x‖ ≤ M s :=
    h.mono fun s hs x => by
      simpa only [norm_iteratedFDeriv_zero] using hs.2.2.2 0 (Nat.zero_le j) x
  have hI (x : Plane) : Integrable (fun s => F s x) μ :=
    hM.mono' (hF.comp measurable_prodMk_right).aestronglyMeasurable
      (hnorm.mono fun s hs => hs x)
  have hMeas (i : ℕ) (hi : i ≤ j) (x : Plane) :
      AEStronglyMeasurable (fun s => iteratedFDeriv ℝ i (F s) x) μ := by
    obtain ⟨H, hm, he⟩ := measurable_iterated_bundle
      (F := F) (fun y => hF.comp measurable_prodMk_right) i
    let : MeasurableSpace (Plane [×i]→L[ℝ] ℝ) := borel _
    let : BorelSpace (Plane [×i]→L[ℝ] ℝ) := ⟨rfl⟩
    let : MeasurableSpace C(Plane, Plane [×i]→L[ℝ] ℝ) := borel _
    let : BorelSpace C(Plane, Plane [×i]→L[ℝ] ℝ) := ⟨rfl⟩
    let : FiniteDimensional ℝ (Plane [×i]→L[ℝ] ℝ) := finiteDimensional_iterated i
    exact ((ContinuousMap.measurable_eval x).comp hm).aestronglyMeasurable.congr
      (h.mono fun s hs => congrFun (he s (hs.1.of_le (by exact_mod_cast hi))) x)
  obtain ⟨hc, hd⟩ := integral_iteratedFDeriv hM hMeas
    (h.mono fun _ hs => ⟨hs.1, hs.2.2.2⟩)
  have hper : IsPeriodic l (fun x => (1/2 : ℝ) * ∫ s, F s x ∂μ) := by
    intro a ha x
    exact congrArg ((1/2 : ℝ) * ·) (integral_congr_ae (h.mono fun s hs => hs.2.1 a ha x))
  have hmean : cellMean l (fun x => (1/2 : ℝ) * ∫ s, F s x ∂μ) = 0 := by
    let ν := (volume : Measure Plane).restrict (cell l)
    let : IsFiniteMeasure ν := KPZ.isFiniteMeasure_cell hl hlt
    have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
      refine ((hM.mul_prod (integrable_const (μ := ν) (1 : ℝ)))).mono' hF.aestronglyMeasurable ?_
      simp only [mul_one]
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_le hF.norm (hMm.comp measurable_fst))).mpr
      exact hnorm.mono fun s hs => Filter.Eventually.of_forall fun x => hs x
    change (l.toReal ^ 2)⁻¹ * (∫ x, (1/2 : ℝ) * ∫ s, F s x ∂μ ∂ν) = 0
    rw [integral_const_mul, ← integral_integral_swap hi]
    have hz : (∫ s, ∫ x, F s x ∂ν ∂μ) = 0 := by
      rw [← integral_zero (α := ℝ) (μ := μ) (G := ℝ)]
      refine integral_congr_ae (h.mono fun s hs => ?_)
      exact (mul_eq_zero.mp hs.2.2.1).resolve_left
        (inv_ne_zero (pow_ne_zero _ (ENNReal.toReal_pos hl.ne' hlt.ne).ne'))
    rw [hz, mul_zero, mul_zero]
  refine ⟨hI, ⟨contDiff_const.mul hc, hper, hmean⟩, ?_⟩
  unfold spatialCnNorm
  refine iSup_le fun i => iSup_le fun x => ?_
  have hi := Nat.le_of_lt_succ i.isLt
  have hc' := hc.of_le (show ((i : ℕ) : WithTop ℕ∞) ≤ (j : ℕ∞) by exact_mod_cast hi)
  simp only [← smul_eq_mul, iteratedFDeriv_const_smul_apply' hc'.contDiffAt, hd i hi]
  rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le hM (h.mono fun s hs => hs.2.2.2 i hi x)) (by norm_num))

private theorem inputNorm {Ω : Type*} [MeasurableSpace Ω] {j : ℕ}
    {u : ℝ → Ω → Height} (hu : Measurable (Function.uncurry u)) :
    ∃ V : ℝ × Ω → ℝ≥0∞, Measurable V ∧ ∀ s ω,
      ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (u s ω : Plane → ℝ) → V (s,ω) = spatialCnNorm (j+1) (u s ω) := by
  obtain ⟨V, hVm, hV⟩ := measurable_spatialCnNorm_repr
    (F := fun z : ℝ × Ω => (u z.1 z.2 : Plane → ℝ))
    (fun x => (ContinuousMap.measurable_eval x).comp hu) (j+1)
  exact ⟨V, hVm, fun s ω => hV (s,ω)⟩

private theorem product_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p A B : ℝ} (hA : 0 ≤ A) {U V : Ω → ℝ≥0∞}
    (hU : Measurable U) (hV : Measurable V)
    (hu : eLpNorm U (ENNReal.ofReal (2*p)) P ≤ ENNReal.ofReal A)
    (hv : eLpNorm V (ENNReal.ofReal (2*p)) P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => (U ω).toReal * (V ω).toReal) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A*B) := by
  let : ENNReal.HolderTriple (ENNReal.ofReal (2*p)) (ENNReal.ofReal (2*p)) (ENNReal.ofReal p) :=
    ⟨by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← two_mul]
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
      exact ENNReal.mul_inv_cancel_left (a := 2) (by norm_num) (by norm_num)⟩
  have hto (W : Ω → ℝ≥0∞) (hm : Measurable W) :
      eLpNorm (fun ω => (W ω).toReal) (ENNReal.ofReal (2*p)) P ≤ eLpNorm W (ENNReal.ofReal (2*p)) P := by
    refine eLpNorm_mono_enorm hm.ennreal_toReal.aestronglyMeasurable fun ω => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
    exact ENNReal.ofReal_toReal_le
  rw [ENNReal.ofReal_mul hA]
  exact (eLpNorm_smul_le_mul_eLpNorm hU.ennreal_toReal.aestronglyMeasurable
    hV.ennreal_toReal.aestronglyMeasurable).trans
      (mul_le_mul' ((hto U hU).trans hu) ((hto V hV).trans hv))

private theorem conclude_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {j : ℕ} {p L K R : ℝ} {Q : Ω → Plane → ℝ} {G : Ω → ℝ}
    (hQ : Measurable (Function.uncurry Q)) (hL : 0 ≤ L) (hG : ∀ ω, 0 ≤ G ω)
    (hBound : eLpNorm G (ENNReal.ofReal p) P ≤ ENNReal.ofReal K) (hscale : L*K ≤ R)
    (hsec : ∀ᵐ ω ∂P, ContDiff ℝ (j : ℕ∞) (Q ω) ∧
      spatialCnNorm j (Q ω) ≤ ENNReal.ofReal (L * G ω)) :
    AEMeasurable (fun ω => spatialCnNorm j (Q ω)) P ∧
    eLpNorm (fun ω => spatialCnNorm j (Q ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal R := by
  obtain ⟨S, hSm, hS⟩ := measurable_spatialCnNorm_repr
    (F := Q) (fun x => hQ.comp measurable_prodMk_right) j
  have hQn : AEMeasurable (fun ω => spatialCnNorm j (Q ω)) P :=
    hSm.aemeasurable.congr (hsec.mono fun ω hω => hS ω hω.1)
  refine ⟨hQn, ?_⟩
  have hmul : eLpNorm (fun ω => spatialCnNorm j (Q ω)) (ENNReal.ofReal p) P ≤
      eLpNorm (L • G) (ENNReal.ofReal p) P := by
    refine eLpNorm_mono_enorm_ae hQn.aestronglyMeasurable ?_
    filter_upwards [hsec] with ω hω
    simpa only [enorm_eq_self, Pi.smul_apply, smul_eq_mul, ← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg hL (hG ω))] using hω.2
  refine hmul.trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hL]
  refine (mul_le_mul_right hBound _).trans ?_
  rw [← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal hscale

theorem centeredHeatDuhamelMemLp : CenteredHeatDuhamelMemLp.Stmt := by
  intro l hl hlt j p hp
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  obtain ⟨c, D, hc, hD, hgap⟩ := heat_gap hl₀ hlt
  let L : ℝ := D * (2 * 2^j)
  let C := max D (L / c)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hL : 0 < L := by positivity
  refine ⟨c, C, hc, hD₀.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro h hper hm hs s hs₀
    exact (hgap hs hper hm s hs₀).trans (by
      gcongr
      exact le_max_left _ _)
  intro Ω _ P _ a b ha hb hreg A B hA hB hAn hBn t
  let F (z : ℝ × Ω) := source l (t-z.1) (a z.1 z.2) (b z.1 z.2)
  have hF : Measurable (Function.uncurry F) :=
    measurable_source ha hb (measurable_const.sub measurable_fst) l
  let μ := (volume : Measure ℝ).restrict (Iio t)
  let Q (ω : Ω) (x : Plane) := (1/2 : ℝ) * ∫ s, F (s,ω) x ∂μ
  have hQ : Measurable (fun z : Ω × Plane => Q z.1 z.2) := by
    have h' : Measurable (fun z : (Ω × Plane) × ℝ => F (z.2,z.1.1) z.1.2) :=
      hF.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)
    exact (h'.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.const_mul _
  obtain ⟨U, hU, hUa⟩ := inputNorm (j := j) ha
  obtain ⟨V, hV, hVb⟩ := inputNorm (j := j) hb
  let f (z : ℝ × Ω) := (U z).toReal * (V z).toReal
  have hf : Measurable f := hU.ennreal_toReal.mul hV.ennreal_toReal
  have hf₀ (z : ℝ × Ω) : 0 ≤ f z := by positivity
  have hN (s : ℝ) : eLpNorm (fun ω => f (s,ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A*B) :=
    product_moment hA (hU.comp measurable_prodMk_left) (hV.comp measurable_prodMk_left)
      ((eLpNorm_congr_ae ((hreg s).mono fun ω hω => hUa s ω hω.2.2.1)).trans_le (hAn s))
      ((eLpNorm_congr_ae ((hreg s).mono fun ω hω => hVb s ω hω.2.2.2)).trans_le (hBn s))
  obtain ⟨hi, hBound⟩ := weighted_past_moment hf hp hc (mul_nonneg hA hB) hN t
  let Good (z : ℝ × Ω) := IsPeriodic l (a z.1 z.2) ∧ IsPeriodic l (b z.1 z.2) ∧
    ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (a z.1 z.2 : Plane → ℝ) ∧
    ContDiff ℝ ((j+1 : ℕ) : ℕ∞) (b z.1 z.2 : Plane → ℝ)
  have hGm : MeasurableSet {z | Good z} :=
    (ha (Tools.measurableSet_isPeriodic l)).inter
      ((hb (Tools.measurableSet_isPeriodic l)).inter
      ((ha (measurableSet_contDiff_nat (j+1) ℝ)).inter
        (hb (measurableSet_contDiff_nat (j+1) ℝ))))
  have hG : ∀ᵐ ω ∂P, ∀ᵐ s ∂μ, Good (s,ω) :=
    (Measure.ae_ae_comm hGm).mp (Filter.Eventually.of_forall hreg)
  have hsec : ∀ᵐ ω ∂P, (∀ x, Integrable (fun s => F (s,ω) x) μ) ∧
      (ContDiff ℝ (j : ℕ∞) (Q ω) ∧ IsPeriodic l (Q ω) ∧ cellMean l (Q ω) = 0) ∧
      spatialCnNorm j (Q ω) ≤ ENNReal.ofReal
        ((L/2) * ∫ s, Real.exp (-c*(t-s)) * f (s,ω) ∂μ) := by
    filter_upwards [hi, hG] with ω hω hωG
    let M (s : ℝ) := L * (Real.exp (-c*(t-s)) * f (s,ω))
    have hM : Integrable M μ := hω.const_mul L
    have hMm : Measurable M :=
      ((by fun_prop : Measurable (fun s : ℝ => Real.exp (-c*(t-s)))).mul
        (hf.comp measurable_prodMk_right)).const_mul L
    have hUse : ∀ᵐ s ∂μ, ContDiff ℝ (j : ℕ∞) (F (s,ω)) ∧ IsPeriodic l (F (s,ω)) ∧
        cellMean l (F (s,ω)) = 0 ∧ ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (F (s,ω)) x‖ ≤ M s := by
      filter_upwards [hωG, ae_restrict_mem measurableSet_Iio] with s hgs hst
      obtain ⟨hpa, hpb, hsa, hsb⟩ := hgs
      have hh := source_bound hl₀ hlt hD hgap hsa hsb hpa hpb (sub_pos.mpr hst)
      refine ⟨hh.1, hh.2.1, hh.2.2.1, fun i hix x => (hh.2.2.2 i hix x).trans_eq ?_⟩
      simp only [M, f, hUa s ω hsa, hVb s ω hsb, L, mul_assoc]
    have hm : Measurable (Function.uncurry fun s => F (s,ω)) :=
      hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    obtain ⟨h1, h2, h3⟩ := past_section hl₀ hlt hm hM hMm hUse
    refine ⟨h1, h2, h3.trans_eq ?_⟩
    congr 1
    rw [show (∫ s, M s ∂μ) = L * ∫ s, Real.exp (-c*(t-s)) * f (s,ω) ∂μ from
      integral_const_mul _ _]
    ring
  let G (ω : Ω) := ∫ s, Real.exp (-c*(t-s)) * f (s,ω) ∂μ
  have hG₀ (ω : Ω) : 0 ≤ G ω := integral_nonneg (fun s => mul_nonneg (Real.exp_pos _).le (hf₀ _))
  have hscale : L/2 * (A*B/c) ≤ C*A*B := by
    calc
      _ = (L/c/2) * A * B := by ring
      _ ≤ C * A * B := by
        gcongr
        exact (half_le_self (by positivity : 0 ≤ L/c)).trans (le_max_right _ _)
  obtain ⟨hQn, hQb⟩ := conclude_moment (Q := Q) (p := p) (L := L/2)
    (K := A*B/c) (R := C*A*B) hQ (by positivity) hG₀ hBound hscale
    (hsec.mono fun ω hω => ⟨hω.2.1.1, hω.2.2⟩)
  change (∀ x, ∀ᵐ ω ∂P, Integrable (fun s => F (s,ω) x) μ) ∧
    StronglyMeasurable (fun z : Ω × Plane => Q z.1 z.2) ∧
    (∀ᵐ ω ∂P, ContDiff ℝ (j : ℕ∞) (Q ω) ∧ IsPeriodic l (Q ω) ∧ cellMean l (Q ω) = 0) ∧
    AEMeasurable (fun ω => spatialCnNorm j (Q ω)) P ∧
    eLpNorm (fun ω => spatialCnNorm j (Q ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * A * B)
  exact ⟨fun x => hsec.mono fun _ h => h.1 x, hQ.stronglyMeasurable,
    hsec.mono fun _ h => h.2.1, hQn, hQb⟩

end KPZ.Foundations
