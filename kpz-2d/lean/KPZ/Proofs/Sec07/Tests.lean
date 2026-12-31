module

public import KPZ.Statements.Sec07.Linear
import KPZ.Proofs.Sec07.Linear
import KPZ.Proofs.Sec07.Linear.Norms
import KPZ.Proofs.Sec07.Linear.Quadratic
import KPZ.Proofs.Sec07.Tests.Sample
import KPZ.Proofs.Sec07.Tests.Cell
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import KPZ.Proofs.Foundations.LinearField.Measurable
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Common.Cell

/-! Corollary 7.2, the small-strength expansion of the normalised height tests. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

open Foundations NormalizedTest LinearExpansion

private theorem real_spatial_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0∞} {q : ℝ≥0∞} {B : ℝ}
    (hm : AEMeasurable f P) (hb : eLpNorm f q P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => (f ω).toReal) q P ≤ ENNReal.ofReal B :=
  (real_moment_of_enorm hm).trans hb

theorem normalizedHeightTestExpansion : NormalizedHeightTestExpansion.Stmt := by
  intro η d l hd hd₁ hl hlt h hh hper hz p hp
  have hl₀ := zero_lt_one.trans_le hl
  have hla := ENNReal.toReal_pos hl₀.ne' hlt.ne
  let μ := (volume : Measure Plane).restrict (cell l)
  have : IsFiniteMeasure μ := KPZ.isFiniteMeasure_cell hl₀ hlt
  let w := periodize l (heatKernel 1)
  have hw : Continuous w := (freeHeat_periodized_spatial hla.ne' one_pos).1.continuous
  have hw₀ (x : Plane) : 0 < w x := freeHeat_periodized_pos hla.ne' one_pos x
  have hwp : IsPeriodic l w := fun a ha x => WeightAux.periodize_add_lattice l _ x ha
  have hi {f : Plane → ℝ} (hf : Continuous f) : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Plane) l.toReal)).mono_set
      (KPZ.cell_subset_ball hl₀ hlt)
  have hhi := hi hh.continuous
  have hwi := hi hw
  have hmass : (∫ x, w x ∂μ) = 1 := kernel_cell_mass hl₀ hlt
  have hz' : (∫ x, h x ∂μ) = 0 := by
    unfold cellMean at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (pow_ne_zero _ hla.ne'))
  obtain ⟨K₀, hK₀⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl₀ hlt
    (h := ⟨fun x => h x / w x, hh.continuous.div hw (fun x => (hw₀ x).ne')⟩)
    (by intro a ha x; change h (x+a)/w (x+a) = h x/w x; rw [hper a ha, hwp a ha])
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hKw (x : Plane) : |h x| ≤ K*w x := by
    have he := (hK₀ x).trans (le_max_right 1 K₀)
    change |h x / w x| ≤ K at he
    rwa [abs_div, abs_of_pos (hw₀ x), div_le_iff₀ (hw₀ x)] at he
  have hKh : (∫ x, |h x| ∂μ) ≤ K := by
    calc
      _ ≤ ∫ x, K*w x ∂μ := integral_mono hhi.abs (hwi.const_mul _) hKw
      _ = K := by rw [integral_const_mul, hmass, mul_one]
  have hp₃ : 1 ≤ 3*p := by linarith
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hp₃₀ : 0 < 3*p := zero_lt_one.trans_le hp₃
  obtain ⟨B, hB, hfield⟩ := stationaryFieldExpansion η d l hd hd₁ hl hlt 0 (3*p) hp₃
  refine ⟨28*K*(1+B+B+B)^3, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv₁ H hH t L Q lin quad E
  let V := fun ω => center l (H t ω)
  let s := Real.sqrt v
  have hs : 0 < s := Real.sqrt_pos.2 hv
  have hs₁ : s ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv₁
  have hs₂ : s^2 = v := Real.sq_sqrt hv.le
  have hs₃ : s^3 = v^(3/2 : ℝ) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hv.le]
    norm_num
  let err := fun ω x => V ω x - s * L t ω x - v * Q ω x
  obtain ⟨_, _, hreg, hQm, hLm, hQn, hEn, hLQ, hE⟩ :=
    hfield Ω P ξ hξ v hv hv₁ H hH t
  change AEMeasurable (fun ω => spatialCnNorm 0 (err ω)) P at hEn
  change (∀ᵐ ω ∂P, ContDiff ℝ (↑(⊤ : ℕ∞)) (L t ω : Plane → ℝ) ∧
    ContDiff ℝ (↑(⊤ : ℕ∞)) (Q ω) ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) (V ω : Plane → ℝ)) at hreg
  change StronglyMeasurable (fun z : Ω × Plane => Q z.1 z.2) at hQm
  rw [← eLpNorm_spatial_eq hp₃₀ hLm, ← eLpNorm_spatial_eq hp₃₀ hQn] at hLQ
  rw [← eLpNorm_spatial_eq hp₃₀ hEn] at hE
  let rL := fun ω => spatialCnNorm 0 (L t ω)
  let rQ := fun ω => spatialCnNorm 0 (Q ω)
  let rE := fun ω => spatialCnNorm 0 (err ω)
  let a := fun ω => (rL ω).toReal
  let b := fun ω => (rQ ω).toReal
  let c := fun ω => (s^3)⁻¹ * (rE ω).toReal
  let M := fun ω => 1 + a ω + b ω + c ω
  let q := ENNReal.ofReal (3*p)
  have hq : 1 ≤ q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₃
  have ha : eLpNorm rL q P ≤ ENNReal.ofReal B := le_trans le_self_add hLQ
  have hb : eLpNorm rQ q P ≤ ENNReal.ofReal B := le_trans le_add_self hLQ
  have he : eLpNorm rE q P ≤ ENNReal.ofReal (B*s^3) := by rw [hs₃]; exact hE
  have ha' := real_spatial_bound hLm ha
  have hb' := real_spatial_bound hQn hb
  have hc' : eLpNorm c q P ≤ ENNReal.ofReal B := by
    have hpos : 0 ≤ (s^3)⁻¹ := by positivity
    change eLpNorm ((s^3)⁻¹ • (fun ω => (rE ω).toReal)) q P ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hpos]
    refine (mul_le_mul_right (real_spatial_bound hEn he) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hpos]
    congr 1
    field_simp [hs.ne']
  have hM : AEMeasurable M P :=
    ((aemeasurable_const.add hLm.ennreal_toReal).add hQn.ennreal_toReal).add
      (aemeasurable_const.mul hEn.ennreal_toReal)
  have hMn (ω : Ω) : 1 ≤ M ω := by
    have ha₀ : 0 ≤ a ω := ENNReal.toReal_nonneg
    have hb₀ : 0 ≤ b ω := ENNReal.toReal_nonneg
    have hc₀ : 0 ≤ c ω := by dsimp only [c]; positivity
    dsimp only [M]
    linarith only [ha₀,hb₀,hc₀]
  have hMl : eLpNorm M q P ≤ ENNReal.ofReal (1+B+B+B) := by
    change eLpNorm (((fun _ : Ω => (1:ℝ)) + a) + b + c) q P ≤ _
    have addBound {f g : Ω → ℝ} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
        (hf' : eLpNorm f q P ≤ ENNReal.ofReal F)
        (hg' : eLpNorm g q P ≤ ENNReal.ofReal G) :
        eLpNorm (f+g) q P ≤ ENNReal.ofReal (F+G) := by
      rw [ENNReal.ofReal_add hF hG]
      exact (eLpNorm_add_le hq).trans (add_le_add hf' hg')
    have h_one : eLpNorm (fun _ : Ω => (1:ℝ)) q P ≤ ENNReal.ofReal 1 := by
      rw [eLpNorm_const _ (ENNReal.ofReal_ne_zero_iff.mpr hp₃₀) (NeZero.ne P), measure_univ]
      simp
    exact addBound (by positivity) hB.le
      (addBound (by positivity) hB.le (addBound zero_le_one hB.le h_one ha') hb') hc'
  have hRpow : ENNReal.ofReal p * ENNReal.ofReal 3 = q := by
    rw [← ENNReal.ofReal_mul hp₀.le, mul_comm]
  have hm₃ : eLpNorm (fun ω => M ω ^ 3) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((1+B+B+B)^3) := by
    have heq := eLpNorm_norm_rpow (p := ENNReal.ofReal p) M hM.aestronglyMeasurable
      (show (0:ℝ) < 3 by norm_num)
    have hnorm (ω : Ω) : ‖M ω‖ = M ω := Real.norm_of_nonneg (zero_le_one.trans (hMn ω))
    simp only [hnorm, hRpow, Real.rpow_ofNat, ENNReal.rpow_ofNat] at heq
    rw [heq, ENNReal.ofReal_pow (by positivity : 0 ≤ 1+B+B+B)]
    gcongr
  have fin {f : Ω → ℝ≥0∞} (hm : AEMeasurable f P) {D : ℝ}
      (hb : eLpNorm f q P ≤ ENNReal.ofReal D) : ∀ᵐ ω ∂P, f ω < ⊤ := by
    have he := hb.trans_lt ENNReal.ofReal_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp₃₀)
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable] at he
    simp only [enorm_eq_self, ENNReal.toReal_ofReal hp₃₀.le,
      ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / (3*p))] at he
    filter_upwards [ae_lt_top' (hm.pow_const (3*p)) he.ne] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos hp₃₀).mp hω
  have hHp := StationaryProof.flow_periodic_of_center_law hl₀ hlt (hH.law t) (hH.measurable t) rfl
  have eval_meas {F : Ω → Height} (hF : Measurable F) :
      Measurable (fun z : Ω × Plane => F z.1 z.2) :=
    (continuous_eval : Continuous (fun z : Height × Plane => z.1 z.2)).measurable.comp
      ((hF.comp measurable_fst).prodMk measurable_snd)
  have hVm : Measurable (fun z : Ω × Plane => V z.1 z.2) := eval_meas ((StationaryProof.measurable_center hl₀ hlt).comp (hH.measurable t))
  have hLall : Measurable (Function.uncurry L) :=
    LinearField.measurable_stationaryHeatHeight (d := d) (N := 1) hξ.toIsWhiteNoise η hd hd₁ hl hlt one_pos
  have htΩ : Measurable (fun ω : Ω => (t, ω)) := measurable_const.prodMk measurable_id
  have hLt : Measurable (L t) := by
    change Measurable (Function.uncurry L ∘ fun ω : Ω => (t, ω))
    exact hLall.comp htΩ
  have hLj := eval_meas hLt
  have pair_meas {f : Ω × Plane → ℝ} (hf : Measurable f) {g : Plane → ℝ}
      (hg : Measurable g) : Measurable (fun ω => ∫ x, g x * f (ω,x) ∂μ) :=
    ((hg.comp measurable_snd).mul hf).stronglyMeasurable.integral_prod_right'.measurable
  have htestm : AEMeasurable (fun ω => normalizedHeightTest l h (H t ω)) P := by
    refine ((pair_meas hVm.exp hh.continuous.measurable).div
      (pair_meas hVm.exp hw.measurable)).aemeasurable.congr ?_
    filter_upwards [hHp] with ω hω
    exact (test_center_quotient hl₀ hlt hh.continuous hper hω).symm
  have hlin : Measurable lin := pair_meas hLj hh.continuous.measurable
  have hquad : Measurable quad :=
    (((pair_meas hQm.measurable hh.continuous.measurable).add
      ((pair_meas (hLj.pow_const 2) hh.continuous.measurable).const_mul _)).sub
        (hlin.mul (pair_meas hLj hw.measurable)))
  have hEm : AEStronglyMeasurable E P :=
    ((htestm.sub (hlin.aemeasurable.const_mul s)).sub (hquad.aemeasurable.const_mul v)).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂P, |E ω| ≤ (28*K*s^3)*M ω^3 := by
    filter_upwards [hHp, hreg, fin hLm ha, fin hQn hb, fin hEn he] with ω hω hregω hlω hqω heω
    exact sample_error hl₀ hlt hh.continuous hper hω hregω.2.1.continuous
      hs hs₁ hs₂ hv hK.le (KPZ.isFiniteMeasure_cell hl₀ hlt) hhi hwi
      (fun x => (hw₀ x).le) hmass hz' hKh hKw hlω hqω heω
  have heLp : eLpNorm E (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((28*K*(1+B+B+B)^3)*v^(3/2 : ℝ)) := by
    let J := 28*K*s^3
    have hJ : 0 ≤ J := by dsimp only [J]; positivity
    have hmono : eLpNorm E (ENNReal.ofReal p) P ≤
        eLpNorm (fun ω => J * M ω^3) (ENNReal.ofReal p) P :=
      eLpNorm_mono_ae_real hEm hbound
    refine hmono.trans ?_
    change eLpNorm (J • (fun ω => M ω^3)) (ENNReal.ofReal p) P ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hJ]
    refine (mul_le_mul_right hm₃ _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hJ]
    congr 1
    dsimp only [J]
    rw [hs₃]
    ring
  exact ⟨heLp.trans_lt ENNReal.ofReal_lt_top, heLp⟩

end KPZ
