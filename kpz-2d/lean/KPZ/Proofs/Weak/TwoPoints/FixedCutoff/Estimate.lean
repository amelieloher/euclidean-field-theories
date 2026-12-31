module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Observation
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.LinearField
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Moments
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.MomentBound
import KPZ.Proofs.Sec07.Linear
import KPZ.Proofs.Foundations.LinearField.Measurable
import KPZ.Proofs.Closed.FoundationsStationarySolution
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-!
# Paper 1, Remark 6.7, step 1: the expansion of the observation at fixed `v`

For `0 < v ≤ 1`, a stationary law `μ`, the observation `ν` of two positions drawn from `m_1(H_0)`,
and a periodic test `|f| ≤ 1`:
`|∫ f dν - ∫ f dp_1^{⊗2} - v ∫ f a_{d,l} dp_1^{⊗2}| ≤ K v^{3/2}`.
The stationary solution `H` has `center H_0 ~ μ`, Lemma 7.1 writes `center H_0 = √v L + v Q + E`,
the Taylor expansion of the tilt gives the error `E[300 S_V³ + 12 D (S_V + √v ‖L‖)]`, the linear
term has mean zero by translation invariance, and the quadratic term has mean `a_{d,l}`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

theorem rpow_three_halves {v : ℝ} (hv : 0 ≤ v) : v ^ (3 / 2 : ℝ) = Real.sqrt v ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hv]
  norm_num

/-- **The expansion of the observation at fixed `v`.** -/
theorem abs_observation_sub_le (η : Mollifier) {d : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hd1 : d ≤ 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∀ ν : SignedMeasure (Fin 2 → Plane), IsObservation η d v μ P ξ 0 (densityShape 2) ν →
      ∀ f : (Fin 2 → Plane) → ℝ, Measurable f → IsPeriodicTest l f → (∀ X, |f X| ≤ 1) →
      |integrateSigned ν f - (∫ p, f ![p.1, p.2] ∂(cellLaw l).prod (cellLaw l)) -
        v * ∫ p, f ![p.1, p.2] * twoPointsTorusKernel η d l p.1 p.2
          ∂(cellLaw l).prod (cellLaw l)| ≤ K * v ^ (3 / 2 : ℝ) := by
  obtain ⟨C2, hC2, h2⟩ := stationaryFieldExpansion η d l hd hd1 hl hlt 0 2 one_le_two
  obtain ⟨C3, hC3, h3⟩ := stationaryFieldExpansion η d l hd hd1 hl hlt 0 3 (by norm_num)
  have hC : 0 ≤ max C2 C3 := hC2.le.trans (le_max_left _ _)
  refine ⟨8100 * max C2 C3 ^ 3 + 132 * max C2 C3 ^ 2, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ v hv hv1 μ hμ ν hν f hf hfp hf1
  have := isProbabilityMeasure_cellLaw hl hlt
  have hdl : ENNReal.ofReal d ≤ l :=
    (ENNReal.ofReal_le_ofReal hd1).trans (ENNReal.ofReal_one ▸ hl)
  obtain ⟨H, hH⟩ := (Foundations.stationarySolution η d v l hd hv.le hdl hlt Ω P ξ hξ).1
  obtain ⟨hcov, -, -, -, hLm, hQm, hEm, hLQ2, hE2⟩ := h2 Ω P ξ hξ v hv hv1 H hH 0
  obtain ⟨-, -, -, -, -, -, -, hLQ3, hE3⟩ := h3 Ω P ξ hξ v hv hv1 H hH 0
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hs1 : Real.sqrt v ≤ 1 := (Real.sqrt_le_sqrt hv1).trans_eq Real.sqrt_one
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hv32 := rpow_three_halves hv.le
  -- the moments of the three terms of Lemma 7.1
  have hCE : ENNReal.ofReal (C2 * v ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (max C2 C3 * Real.sqrt v ^ 3) := by
    rw [hv32]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hCE' : ENNReal.ofReal (C3 * v ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (max C2 C3 * Real.sqrt v ^ 3) := by
    rw [hv32]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hC2' := ENNReal.ofReal_le_ofReal (le_max_left C2 C3)
  have hC3' := ENNReal.ofReal_le_ofReal (le_max_right C2 C3)
  obtain ⟨fL, mL, iL, iL2, jL2, iL3, jL3⟩ := moments23 hLm hC
    (le_self_add.trans (hLQ2.trans hC2')) (le_self_add.trans (hLQ3.trans hC3'))
  obtain ⟨fQ, mQ, -, iQ2, jQ2, iQ3, jQ3⟩ := moments23 hQm hC
    (le_add_self.trans (hLQ2.trans hC2')) (le_add_self.trans (hLQ3.trans hC3'))
  obtain ⟨fE, mE, -, iE2, jE2, iE3, jE3⟩ := moments23 hEm (by positivity)
    (hE2.trans hCE) (hE3.trans hCE')
  -- the fields
  have hLmeas : Measurable fun ω => stationaryHeatHeight η d 1 ξ 0 ω := by
    change Measurable (Function.uncurry (stationaryHeatHeight η d 1 ξ) ∘ fun ω : Ω => (0, ω))
    exact (Foundations.LinearField.measurable_stationaryHeatHeight hξ.toIsWhiteNoise η hd hd1 hl
      hlt one_pos).comp (measurable_const.prodMk measurable_id)
  have hVmeas : Measurable fun ω => center l (H 0 ω) :=
    (Foundations.StationaryProof.measurable_center (zero_lt_one.trans_le hl) hlt).comp
      (hH.measurable 0)
  have hLf : IsBoundedField P (fun ω => ⇑(stationaryHeatHeight η d 1 ξ 0 ω))
      (fun ω => (spatialCnNorm 0 ⇑(stationaryHeatHeight η d 1 ξ 0 ω)).toReal) :=
    ⟨(continuous_eval : Continuous fun z : Height × Plane => z.1 z.2).measurable.comp
      ((hLmeas.comp measurable_fst).prodMk measurable_snd),
      fL.mono fun ω h x => abs_le_spatialCnNorm h x, iL, iL2⟩
  -- the centred height and its decomposition
  set s := Real.sqrt v with hsdef
  let nL : Ω → ℝ := fun ω => (spatialCnNorm 0 ⇑(stationaryHeatHeight η d 1 ξ 0 ω)).toReal
  let Q : Ω → Plane → ℝ := fun ω => centeredHeatDuhamel l
    (fun r => ⇑(stationaryHeatHeight η d 1 ξ r ω)) (fun r => ⇑(stationaryHeatHeight η d 1 ξ r ω)) 0
  let nQ : Ω → ℝ := fun ω => (spatialCnNorm 0 (Q ω)).toReal
  let E : Ω → Plane → ℝ := fun ω x => center l (H 0 ω) x -
    s * stationaryHeatHeight η d 1 ξ 0 ω x - v * Q ω x
  let nE : Ω → ℝ := fun ω => (spatialCnNorm 0 (E ω)).toReal
  have hdec (ω : Ω) (x : Plane) : center l (H 0 ω) x =
      s * stationaryHeatHeight η d 1 ξ 0 ω x + s ^ 2 * Q ω x + E ω x := by
    rw [hsv]
    ring
  have hVb : ∀ᵐ ω ∂P, ∀ x, |center l (H 0 ω) x| ≤ s * nL ω + s ^ 2 * nQ ω + nE ω := by
    filter_upwards [fL, fQ, fE] with ω h1 h2 h3 x
    rw [hdec]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg (sq_nonneg s)]
    exact add_le_add_three (mul_le_mul_of_nonneg_left (abs_le_spatialCnNorm h1 x) hs.le)
      (mul_le_mul_of_nonneg_left (abs_le_spatialCnNorm (h := Q ω) h2 x) (sq_nonneg s))
      (abs_le_spatialCnNorm (h := E ω) h3 x)
  have hD : ∀ᵐ ω ∂P, ∀ x, |center l (H 0 ω) x - s * stationaryHeatHeight η d 1 ξ 0 ω x| ≤
      s ^ 2 * nQ ω + nE ω := by
    filter_upwards [fQ, fE] with ω h2 h3 x
    have e : s * stationaryHeatHeight η d 1 ξ 0 ω x + s ^ 2 * Q ω x + E ω x -
        s * stationaryHeatHeight η d 1 ξ 0 ω x = s ^ 2 * Q ω x + E ω x := by ring
    rw [hdec, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_le_spatialCnNorm (h := Q ω) h2 x)
      (sq_nonneg s)) (abs_le_spatialCnNorm (h := E ω) h3 x)
  have iQ : Integrable nQ P := integrable_of_sq mQ iQ2
  have iE : Integrable nE P := integrable_of_sq mE iE2
  have mSV : AEStronglyMeasurable (fun ω => s * nL ω + s ^ 2 * nQ ω + nE ω) P :=
    ((mL.const_mul s).add (mQ.const_mul _)).add mE
  have iSV2 : Integrable (fun ω => (s * nL ω + s ^ 2 * nQ ω + nE ω) ^ 2) P := by
    have hG : Integrable (fun ω => 3 * (s ^ 2 * nL ω ^ 2 + s ^ 4 * nQ ω ^ 2 + nE ω ^ 2)) P :=
      (((iL2.const_mul (s ^ 2)).add (iQ2.const_mul (s ^ 4))).add iE2).const_mul 3
    refine hG.mono' (mSV.pow 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := sq_sum_le (s * nL ω) (s ^ 2 * nQ ω) (nE ω)
    have e1 : (s * nL ω) ^ 2 = s ^ 2 * nL ω ^ 2 := by ring
    have e2 : (s ^ 2 * nQ ω) ^ 2 = s ^ 4 * nQ ω ^ 2 := by ring
    linarith
  have hVf : IsBoundedField P (fun ω => ⇑(center l (H 0 ω)))
      (fun ω => s * nL ω + s ^ 2 * nQ ω + nE ω) :=
    ⟨(continuous_eval : Continuous fun z : Height × Plane => z.1 z.2).measurable.comp
      ((hVmeas.comp measurable_fst).prodMk measurable_snd), hVb,
      ((iL.const_mul s).add (iQ.const_mul _)).add iE, iSV2⟩
  obtain ⟨hint, hbound⟩ := integral_error_le (a := nL) (b := nQ) (c := nE)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) mL mQ mE iL2 iL3 iQ2 iQ3 iE2 iE3 hs hs1 hC
    jL2 jL3 jQ2 jQ3 jE2 jE3
  -- the law of the centred height
  have hPV : P.map (fun ω => center l (H 0 ω)) = μ :=
    (Foundations.stationaryLaw η d v l hd hv.le hdl hlt).unique (hH.law 0) hμ
  -- the linear term has mean zero
  have hF : Measurable fun p : Plane × Plane => f ![p.1, p.2] := hf.comp measurable_vec2
  have hF1 (p : Plane × Plane) : |f ![p.1, p.2]| ≤ 1 := hf1 _
  have hlin : ∫ ω, ∫ p, f ![p.1, p.2] * linTerm (cellLaw l) ⇑(center l (H 0 ω)) p
      ∂(cellLaw l).prod (cellLaw l) ∂P = 0 := by
    rw [hVf.integral_test_linTerm hF hF1]
    refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
    obtain ⟨y, z⟩ := p
    have h0 := hVf.integral_linTerm (m := cellLaw l)
      (fun x => integral_eval_eq hd hd1 hv.le hl hlt hμ hVmeas hPV x) y z
    change f ![y, z] * ∫ ω, linTerm (cellLaw l) ⇑(center l (H 0 ω)) (y, z) ∂P = 0
    rw [h0, mul_zero]
  have hexp := abs_expectation_le (m := cellLaw l) hVf hLf hs.le hD hint hF hF1 hlin
  rw [integral_test_quadTerm_eq_kernel hd hd1 hl hlt hξ.toIsWhiteNoise hLf hcov hF hF1] at hexp
  rw [integrateSigned_observation hl hlt hν hVmeas hPV (hμ.2.1.mono fun h hh => hh.1) hf hfp hf1,
    hv32, ← hsv]
  exact hexp.trans hbound

end KPZ.Weak.TwoPoints.FixedCutoff
