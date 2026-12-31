module

import KPZ.Proofs.Foundations.Locality.Series
public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Height
import KPZ.Proofs.Foundations.Flow.Primitive
public import KPZ.Proofs.Foundations.Flow.Weak.ConditionalStep
import KPZ.Proofs.Foundations.LinearField.GramLaw
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Gaussian

/-!
# The normalized noise on a time interval

The increment `W_u - W_s` of the noise in (2.2), as an element of `C(𝕋_l)`, is determined by
countably many evaluations and is measurable for the noise on `[s, u]`. For `s < u`, the
normalized increment `(u - s)^{-1/2}(W_u - W_s)` has the law of `W_1 - W_0`, whose covariance
is `w^l(x - y)`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

/-- The increment `W_u - W_s` as an element of `C(𝕋_l)`, determined by its values at a dense
sequence. Almost surely these values extend to a continuous periodic function. -/
@[expose] public noncomputable def stripNoise (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (hl : 0 < l) (hlt : l < ⊤)
    (s u : ℝ) (ω : Ω) : PeriodicHeight l :=
  (measurableEmbedding_evalHeightSeq hl hlt).invFun
    (fun i => noiseField η d v ξ s u (denseSeq Plane i) ω)

omit [MeasurableSpace Ω] in
/-- The periodic increment is measurable for the noise on `[s, u] × 𝕋_l`. -/
public theorem measurable_stripNoise (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    (s u : ℝ) :
    Measurable[Foundations.flowTimeSigma ξ s u] (stripNoise η d v ξ hl hlt s u) := by
  let : MeasurableSpace Ω := Foundations.flowTimeSigma ξ s u
  exact (measurableEmbedding_evalHeightSeq hl hlt).measurable_invFun.comp
    (Measurable.of_eval fun i : ℕ =>
      Foundations.flowWeak_noiseField_measurable (ξ := ξ) η hd hv hl s u (denseSeq Plane i))

/-- The periodic noise increment is measurable in the ambient probability space. -/
public theorem measurable_stripNoise_ambient (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hlt : l < ⊤) (hξ : IsWhiteNoise l ξ P) (s t : ℝ) :
    Measurable (stripNoise η d v ξ hl hlt s t) :=
  (measurable_stripNoise (η := η) (ξ := ξ) hd hv hl hlt s t).mono
    (Foundations.Regional.noiseSigma_le hξ) le_rfl

/-- The representative agrees with all spatial evaluations of the increment in (2.2). -/
public theorem ae_stripNoise_apply [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s u : ℝ} (hsu : s ≤ u) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∀ᵐ ω ∂P, ∀ x, (stripNoise η d v ξ hl hlt s u ω).1 x = noiseField η d v ξ s u x ω := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨W, _, _, hinc, hreg⟩ := Foundations.noisePrimitive η d v l hd hv hdl hlt Ω P ξ hξ
  filter_upwards [hinc s u hsu, hreg] with ω hi hω
  let g : Height := W u ω - W s ω
  have hg : IsPeriodic l g := fun a ha x => by
    change W u ω (x + a) - W s ω (x + a) = W u ω x - W s ω x
    rw [hω.1 u a ha x, hω.1 s a ha x]
  have he (x : Plane) : (toPeriodic l g).1 x = noiseField η d v ξ s u x ω :=
    (PeriodicHeight.toPeriodic_apply hl hlt g.continuous hg x).trans (hi x)
  have heq : stripNoise η d v ξ hl hlt s u ω = toPeriodic l g := by
    rw [stripNoise, show (fun i => noiseField η d v ξ s u (denseSeq Plane i) ω) =
      evalHeightSeq (toPeriodic l g) from funext (fun i => (he _).symm)]
    exact (measurableEmbedding_evalHeightSeq hl hlt).leftInverse_invFun _
  intro x
  rw [heq, he]

private noncomputable abbrev test (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) (s u : ℝ) (x : Plane) :=
  pathProfile η d v l (Icc s u) (ContinuousMap.const ℝ x)

private theorem testGram (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {s u : ℝ} (hsu : s ≤ u) (x y : Plane) :
    ⟪test η d v l s u x, test η d v l s u y⟫_ℝ =
      (u - s) * torusPotential η d v l (x - y) := by
  rw [Foundations.Profile.inner_profile η hd hv hl measurableSet_Icc
    isCompact_Icc.measure_lt_top measurableSet_Icc isCompact_Icc.measure_lt_top,
    inter_self]
  simp only [ContinuousMap.const_apply, setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hsu), smul_eq_mul, torusPotential]

private theorem ae_eval_scale (hξ : IsWhiteNoise l ξ P) (a : ℝ) (k : NoiseSpace l) :
    ξ (a • k) =ᵐ[P] fun ω => a * ξ k ω := by
  filter_upwards [hξ.ae_eval_smul_add a k 0, hξ.ae_eval_smul_add 1 0 0] with ω h hzero
  simp only [one_smul, add_zero, one_mul] at hzero
  have hz : ξ 0 ω = 0 := by linarith only [hzero]
  simpa only [add_zero, hz] using h

/-- All positive-length increments divided by the square root of their length have
the law of the increment over the unit interval. -/
public theorem normalized_stripNoise_law [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s u : ℝ} (hsu : s < u) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    P.map (fun ω => (Real.sqrt (u - s))⁻¹ • stripNoise η d v ξ hl hlt s u ω) =
      P.map (stripNoise η d v ξ hl hlt 0 1) := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let e := measurableEmbedding_evalHeightSeq hl hlt
  let a := (Real.sqrt (u - s))⁻¹
  let Z (r t : ℝ) := stripNoise η d v ξ hl hlt r t
  have hm (r t : ℝ) : Measurable (Z r t) :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise r t
  have hm' : Measurable (fun ω => a • Z s u ω) := by
    change Measurable (a • Z s u)
    exact (hm s u).const_smul a
  have hGram (x y : Plane) : ⟪a • test η d v l s u x, a • test η d v l s u y⟫_ℝ =
      ⟪test η d v l 0 1 x, test η d v l 0 1 y⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, testGram hd hv hl hsu.le,
      testGram hd hv hl zero_le_one, sub_zero, one_mul]
    rw [← mul_assoc, ← mul_assoc, ← sq]
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt (sub_nonneg.2 hsu.le), inv_mul_cancel₀ (sub_ne_zero.2 hsu.ne'),
      one_mul]
  have heq := Foundations.LinearField.map_tests_eq_of_gram hξ.toIsWhiteNoise
    (fun i : ℕ => a • test η d v l s u (denseSeq Plane i))
    (fun i : ℕ => test η d v l 0 1 (denseSeq Plane i)) (fun i j => hGram _ _)
  have hg₁ : (evalHeightSeq ∘ fun ω => a • Z s u ω) =ᵐ[P]
      fun ω i => ξ (a • test η d v l s u (denseSeq Plane i)) ω := by
    filter_upwards [ae_stripNoise_apply (η := η) hd hv hdl hlt hξ hsu.le,
      ae_all_iff.2 (fun i : ℕ => ae_eval_scale hξ.toIsWhiteNoise a
        (test η d v l s u (denseSeq Plane i)))] with ω hw hs
    funext i
    change a * (Z s u ω).1 (denseSeq Plane i) = _
    rw [hw, hs i, noiseField]
  have hg₂ : (evalHeightSeq ∘ Z 0 1) =ᵐ[P]
      fun ω i => ξ (test η d v l 0 1 (denseSeq Plane i)) ω := by
    filter_upwards [ae_stripNoise_apply (η := η) hd hv hdl hlt hξ zero_le_one] with ω hw
    funext i
    exact hw _
  apply e.map_injective
  rw [Measure.map_map e.measurable hm', Measure.map_map e.measurable (hm 0 1),
    Measure.map_congr hg₁, Measure.map_congr hg₂]
  exact heq

/-- The unit increment `Z = W_1 - W_0` has covariance `E[Z(x) Z(y)] = w^l(x - y)`, as in (2.2). -/
public theorem stripNoise_unit_covariance [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (x y : Plane) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∫ ω, (stripNoise η d v ξ hl hlt 0 1 ω).1 x * (stripNoise η d v ξ hl hlt 0 1 ω).1 y ∂P =
      torusPotential η d v l (x - y) := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  calc
    _ = ∫ ω, noiseField η d v ξ 0 1 x ω * noiseField η d v ξ 0 1 y ω ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_stripNoise_apply hd hv hdl hlt hξ zero_le_one] with ω hw
      rw [hw, hw]
    _ = _ := by
      unfold noiseField
      rw [hξ.integral_mul]
      simpa only [sub_zero, one_mul] using testGram (η := η) hd hv hl zero_le_one x y

end KPZ.HelfferSjostrand.Energy
