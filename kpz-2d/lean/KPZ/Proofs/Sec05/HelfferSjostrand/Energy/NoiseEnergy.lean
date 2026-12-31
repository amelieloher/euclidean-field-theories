module

import KPZ.Proofs.Foundations.Locality.Series
public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Covariance
public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Increment
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Probability.Freezing

/-!
# The energy of the future noise

The noise increment has a fixed law independent of the current height. Applying the derivative
of the semigroup gives a centered variable whose conditional second moment is the energy in (2.5).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Energy

variable {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {η : Mollifier} {d v : ℝ}

/-- The height `H_r` agrees almost surely with a function measurable for the noise on `[0, r]`. -/
public theorem ae_periodicFlow_past
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ X : Ω → PeriodicHeight l, Measurable[Foundations.flowTimeSigma ξ 0 r] X ∧
      periodicFlow η d v ξ r h =ᵐ[P] X := by
  let A := Foundations.flowTimeSigma ξ 0 r
  let : MeasurableSpace Ω := mΩ
  obtain ⟨ψ, hψ, hEq⟩ :=
    (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr).2.1
  let Y (ω : Ω) := ψ ((r, h), ω)
  have hY : Measurable[A] Y := by
    let : MeasurableSpace Ω := A
    exact hψ.comp (measurable_const.prodMk measurable_id)
  exact ⟨fun ω => toPeriodic l (Y ω),
    (Foundations.SemigroupDerivative.measurable_toPeriodic
      ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) hlt).comp hY,
    (hEq r ⟨hr, le_rfl⟩).mono fun ω he => congrArg (fun g : Height => toPeriodic l g) (he h hp)⟩

/-- The joint law of the current height and the normalized future increment factors as
the height law and the unit noise law. -/
public theorem periodicFlow_normalizedNoise_law
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {r u : ℝ} (hr : 0 ≤ r) (hru : r < u) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    P.map (fun ω => (periodicFlow η d v ξ r h ω,
      (Real.sqrt (u - r))⁻¹ • stripNoise η d v ξ hl hlt r u ω)) =
      (P.map (periodicFlow η d v ξ r h)).prod (P.map (stripNoise η d v ξ hl hlt 0 1)) := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let A := Foundations.flowTimeSigma ξ 0 r
  let B := Foundations.flowTimeSigma ξ r u
  let : MeasurableSpace Ω := mΩ
  let Z (ω : Ω) := (Real.sqrt (u - r))⁻¹ • stripNoise η d v ξ hl hlt r u ω
  obtain ⟨X, hX, hEq⟩ := ae_periodicFlow_past (η := η) hd hv hdl hlt hξ hp hr
  have hZ : Measurable[B] Z := by
    let : MeasurableSpace Ω := B
    change Measurable ((Real.sqrt (u - r))⁻¹ • stripNoise η d v ξ hl hlt r u)
    exact (measurable_stripNoise hd hv hl hlt r u).const_smul _
  have hi : IndepFun X Z P :=
    indep_of_indep_of_le (Foundations.flowWeak_adjacent_indep hξ.toIsWhiteNoise 0 r u)
      hX.comap_le hZ.comap_le
  have hmX := hX.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  have hmZ := hZ.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  change P.map (fun ω => (periodicFlow η d v ξ r h ω, Z ω)) =
    (P.map (periodicFlow η d v ξ r h)).prod (P.map (stripNoise η d v ξ hl hlt 0 1))
  have he : (fun ω => (periodicFlow η d v ξ r h ω, Z ω)) =ᵐ[P] fun ω => (X ω, Z ω) :=
    hEq.mono fun ω he => Prod.ext he rfl
  rw [Measure.map_congr he,
    hi.map_prod_eq_prod_map_map hmX.aemeasurable hmZ.aemeasurable,
    ← Measure.map_congr hEq, normalized_stripNoise_law hd hv hdl hlt hξ hru]

/-- At a positive time step, the normalized noise evaluated in a bounded derivative is
conditionally centered and its second moment is the expected dual energy. -/
public theorem normalizedNoise_energy (h1 : Foundations.SmoothStart.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hp : IsPeriodic l h)
    {r u : ℝ} (hr : 0 ≤ r) (hru : r < u)
    (N : PeriodicHeight l → PeriodicHeight l →L[ℝ] ℝ)
    (hNm : Measurable (fun p : PeriodicHeight l × PeriodicHeight l => N p.1 p.2))
    {K : ℝ} (hK : ∀ x, ‖N x‖ ≤ K) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    let G (ω : Ω) := N (periodicFlow η d v ξ r h ω)
      ((Real.sqrt (u - r))⁻¹ • stripNoise η d v ξ hl hlt r u ω)
    MemLp G 2 P ∧
    condExp (Foundations.flowTimeSigma ξ 0 r) P G =ᵐ[P] 0 ∧
    (∫ ω, G ω ^ 2 ∂P) = ∫ ω, dualEnergy η d v l (N (periodicFlow η d v ξ r h ω)) ∂P := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have := secondCountable_height hl hlt
  let A := Foundations.flowTimeSigma ξ 0 r
  let B := Foundations.flowTimeSigma ξ r u
  let : MeasurableSpace Ω := mΩ
  let Z (ω : Ω) := (Real.sqrt (u - r))⁻¹ • stripNoise η d v ξ hl hlt r u ω
  let W := stripNoise η d v ξ hl hlt 0 1
  have hWm (a b : ℝ) : Measurable (stripNoise η d v ξ hl hlt a b) :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise a b
  have hZ : Measurable[B] Z := by
    let : MeasurableSpace Ω := B
    change Measurable ((Real.sqrt (u - r))⁻¹ • stripNoise η d v ξ hl hlt r u)
    exact (measurable_stripNoise hd hv hl hlt r u).const_smul _
  have hmZ : Measurable Z := hZ.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  have hLaw : P.map Z = P.map W := normalized_stripNoise_law hd hv hdl hlt hξ hru
  have hW : MemLp W 2 P := memLp_unit_stripNoise h1 hd hv hdl hlt hξ
  have hZp : MemLp Z 2 P := by
    apply (memLp_map_measure_iff measurable_id.aestronglyMeasurable hmZ.aemeasurable).1
    rw [hLaw]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hWm 0 1).aemeasurable).2 hW
  obtain ⟨X, hX, hEq⟩ := ae_periodicFlow_past (η := η) hd hv hdl hlt hξ hp hr
  have hmX : Measurable X := hX.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  let F (p : Ω × PeriodicHeight l) := N (X p.1) p.2
  have hF : Measurable[A.prod inferInstance] F := by
    let : MeasurableSpace Ω := A
    exact hNm.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  let G' (ω : Ω) := F (ω, Z ω)
  have hg' : MemLp G' 2 P := by
    have hm : Measurable G' := hNm.comp (hmX.prodMk hmZ)
    refine (hZp.norm.const_mul K).of_le hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖N (X ω) (Z ω)‖ ≤ ‖K * ‖Z ω‖‖
    rw [Real.norm_eq_abs (K * ‖Z ω‖), abs_of_nonneg (mul_nonneg ((norm_nonneg _).trans (hK (X ω)))
      (norm_nonneg _))]
    exact ((N (X ω)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
  have hi : Indep A (MeasurableSpace.comap Z inferInstance) P :=
    indep_of_indep_of_le_right (Foundations.flowWeak_adjacent_indep hξ.toIsWhiteNoise 0 r u)
      hZ.comap_le
  have hfreeze := Foundations.freezing Ω (PeriodicHeight l) P Z hmZ _ hLaw A
    (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) hi
  have hmean (x : Plane) : ∫ ω, (W ω).1 x ∂P = 0 := by
    calc
      _ = ∫ ω, noiseField η d v ξ 0 1 x ω ∂P := by
        exact integral_congr_ae ((ae_stripNoise_apply hd hv hdl hlt hξ zero_le_one).mono
          fun ω he => he x)
      _ = _ := hξ.integral_eq_zero _
  have hce := hfreeze.2 F hF (hg'.integrable one_le_two)
  have hce₂ := hfreeze.2 (fun p => F p ^ 2) (hF.pow_const 2) hg'.integrable_sq
  have hg : (fun ω => N (periodicFlow η d v ξ r h ω) (Z ω)) =ᵐ[P] G' :=
    hEq.mono fun ω he => congrArg (fun x => N x (Z ω)) he
  refine ⟨MemLp.ae_eq hg.symm hg', (condExp_congr_ae hg).trans (hce.trans ?_), ?_⟩
  · refine ae_of_all _ fun ω => ?_
    change (∫ z, N (X ω) z ∂(P.map W)) = 0
    rw [integral_map (hWm 0 1).aemeasurable (N (X ω)).continuous.aestronglyMeasurable]
    exact integral_apply_height_eq_zero hW hmean (N (X ω))
  · calc
      _ = ∫ ω, G' ω ^ 2 ∂P :=
        integral_congr_ae (hg.mono fun _ he => congrArg (· ^ (2 : ℕ)) he)
      _ = ∫ ω, ∫ z, F (ω, z) ^ 2 ∂(P.map W) ∂P := by
        rw [← integral_condExp (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)]
        exact integral_congr_ae hce₂
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hEq] with ω he
        change (∫ z, (N (X ω) z) ^ 2 ∂(P.map W)) =
          dualEnergy η d v l (N (periodicFlow η d v ξ r h ω))
        have hm : AEStronglyMeasurable (fun z => (N (X ω) z) ^ 2) (P.map W) :=
          ((N (X ω)).continuous.pow 2).aestronglyMeasurable
        rw [he, integral_map (hWm 0 1).aemeasurable hm]
        exact integral_apply_height_sq hW η d v (stripNoise_unit_covariance hd hv hdl hlt hξ)
          (N (X ω))

end KPZ.HelfferSjostrand.Energy
