module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.CompactPath
public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Readout
public import KPZ.Statements.Foundations.ItoMean
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.NoiseTests
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.ItoTest
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Profile.Gaussian

/-!
# Itô's formula for the finite coordinates in (2.4)

The tested height coordinates and their tangent variations form one vector.
Its increment has a drift in both blocks and an independent noise increment
in the height block.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Equation

open Foundations Energy

variable {l : ℝ≥0∞} {m : ℕ}

private noncomputable def testedState (e : Fin m → Plane → ℝ)
    (he : ∀ i, IntegrableOn (e i) (cell l)) :
    CompactPair l →L[ℝ] (Fin (m + m) → ℝ) :=
  appendCLM ((compactReadout e he).comp (ContinuousLinearMap.fst ℝ _ _))
    ((compactReadout e he).comp (ContinuousLinearMap.snd ℝ _ _))

private noncomputable def testedNoise (hl : 0 < l) (hlt : l < ⊤)
    (e : Fin m → Plane → ℝ) (he : ∀ i, Continuous (e i)) :
    PeriodicHeight l →L[ℝ] (Fin (m + m) → ℝ) :=
  appendCLM (cylinderReadout hl hlt e he) 0

private noncomputable def rawState (C : ℝ) (g g' : Height) : CompactPair l :=
  (g.restrict (Representatives l),
    (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).comp
      ((g' - g).restrict (Representatives l)) - ContinuousMap.const _ C)

private theorem measurable_rawState (C : ℝ) :
    Measurable (fun p : Height × Height => rawState (l := l) C p.1 p.2) := by
  let T (g : Height) := g.restrict (Representatives l)
  have hc : Continuous T :=
    ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩
  have hex : Continuous (fun g : C(Representatives l, ℝ) =>
      (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).comp g) :=
    ContinuousMap.continuous_postcomp _
  exact ((hc.comp continuous_fst).prodMk
    ((hex.comp (hc.comp (continuous_snd.sub continuous_fst))).sub continuous_const)).measurable

namespace TangentPaths

variable {η : Mollifier} {d v : ℝ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {h : Height} {a : PeriodicHeight l}

variable (U : TangentPaths P η d v ξ h a)

private theorem state_ae_raw (hTang : FlowTangent.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (s : ℝ) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂P, U.state (s, ω) = rawState (‖a‖ + 1)
      (flow η d v ξ 0 s h ω) (flow η d v ξ 0 s U.hShift ω) := by
  filter_upwards [U.H_ae s hs, U.HShift_ae s hs, U.ae_ratio_tangent hTang hd hv hdl hlt hξ s hs]
    with ω hH hH' hb
  apply Prod.ext
  · ext x
    exact (jetValue_jetsOn (U.H_smooth _) x).trans (congrArg (fun u : Height => u x) hH)
  · ext x
    have hc := clippedRatio_jetsOn (U.H_smooth (s, ω)) (U.HShift_smooth (s, ω)) x (hb x).2
    change clippedRatio (2 * ‖a‖ + 1) (U.jets (s, ω)) x - (‖a‖ + 1) =
      Real.exp (flow η d v ξ 0 s U.hShift ω x - flow η d v ξ 0 s h ω x) - (‖a‖ + 1)
    rw [jets, hc, hH, hH']

private theorem tested_indep (hTang : FlowTangent.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hs : 0 ≤ s) (J : CompactPair l →L[ℝ] (Fin (m + m) → ℝ))
    (L : PeriodicHeight l →L[ℝ] (Fin (m + m) → ℝ)) :
    let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    IndepFun (fun ω => L (stripNoise η d v ξ hl hlt s t ω))
      (fun ω => J (U.state (s, ω))) P := by
  let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let A := flowTimeSigma ξ 0 s
  let B := flowTimeSigma ξ s t
  let : MeasurableSpace Ω := mΩ
  obtain ⟨Ψ, hΨm, hΨ⟩ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 s hs).2.1
  let h' := U.hShift
  let Y (ω : Ω) := J (rawState (‖a‖ + 1) (Ψ ((s, h), ω)) (Ψ ((s, h'), ω)))
  let Z (ω : Ω) := L (stripNoise η d v ξ hl hlt s t ω)
  have hY : Measurable[A] Y := by
    let : MeasurableSpace Ω := A
    have hm (g : Height) : Measurable (fun ω => Ψ ((s, g), ω)) :=
      hΨm.comp (measurable_const.prodMk measurable_id)
    exact J.continuous.measurable.comp
      ((measurable_rawState _).comp ((hm h).prodMk (hm h')))
  have hZ : Measurable[B] Z := by
    let : MeasurableSpace Ω := B
    exact L.continuous.measurable.comp (measurable_stripNoise hd hv hl hlt s t)
  have hi : IndepFun Z Y P := indep_of_indep_of_le
    (flowWeak_adjacent_indep hξ.toIsWhiteNoise 0 s t).symm hZ.comap_le hY.comap_le
  refine hi.congr (EventuallyEq.rfl) ?_
  filter_upwards [U.state_ae_raw hTang hd hv hdl hlt hξ s hs, hΨ s ⟨hs, le_rfl⟩] with ω hw he
  rw [hw]
  dsimp only [Y]
  rw [← he h U.periodic, ← he h' U.periodicShift]

private theorem tested_increment (hStart : SmoothStart.Stmt) (hTang : FlowTangent.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (e : Fin m → Plane → ℝ) (hc : ∀ i, Continuous (e i))
    (he : ∀ i, IntegrableOn (e i) (cell l)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    let J := testedState e he
    let G (ω : Ω) := testedNoise hl hlt e hc (stripNoise η d v ξ hl hlt s t ω)
    ∀ᵐ ω ∂P, ∀ i, J (U.state (t, ω)) i = J (U.state (s, ω)) i + G ω i +
      ∫ q in s..t, J (U.drift (q, ω)) i := by
  let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  filter_upwards [U.ae_compact_increment hStart hTang hd hv hdl hlt hξ hs hst,
    U.noise_increment s t hst.le, ae_stripNoise_apply (η := η) hd hv hdl hlt hξ hst.le]
    with ω hω hW hZ i
  let J := testedState e he
  let L : CompactPair l →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp J
  let V := (U.noise t ω - U.noise s ω).restrict (Representatives l)
  let Z := stripNoise η d v ξ hl hlt s t ω
  have hV : compactReadout e he V = cylinderReadout hl hlt e hc Z :=
    compactReadout_agree hl hlt e hc he fun x => (hW x).trans (hZ x).symm
  have hJ : J (V, 0) = testedNoise hl hlt e hc Z := by
    rw [show J = testedState e he from rfl, testedState, appendCLM_apply,
      testedNoise, appendCLM_apply]
    change Fin.append (compactReadout e he V) (compactReadout e he 0) =
      Fin.append (cylinderReadout hl hlt e hc Z) 0
    rw [map_zero, hV]
  have h := congrArg L hω.2
  rw [map_sub, map_add, ← L.intervalIntegral_comp_comm hω.1] at h
  change J (U.state (t, ω)) i - J (U.state (s, ω)) i =
    (∫ q in s..t, J (U.drift (q, ω)) i) + J (V, 0) i at h
  rw [hJ] at h
  linarith only [h]

private theorem tested_unit_tests (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (e : Fin m → Plane → ℝ)
    (hc : ∀ i, Continuous (e i)) (hp : ∀ i, IsPeriodic l (e i)) :
    let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∀ i, ∃ k : NoiseSpace l, (fun ω => testedNoise hl hlt e hc
      (stripNoise η d v ξ hl hlt 0 1 ω) i) =ᵐ[P] ξ k := by
  let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  change ∀ i, ∃ k : NoiseSpace l, (fun ω => testedNoise hl hlt e hc
    (stripNoise η d v ξ hl hlt 0 1 ω) i) =ᵐ[P] ξ k
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [testedNoise, appendCLM_apply, Fin.append_left]
      using cylinder_unit_noise_test (η := η) hd hv hdl hlt hξ e hc hp j
  · refine ⟨0, ?_⟩
    filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω hw
    simp only [testedNoise, appendCLM_apply, Fin.append_right, zero_apply,
      Pi.zero_apply, one_smul, add_zero, one_mul] at *
    linarith only [hw]

include U in
/-- Differentiability in time of the tested differentiated semigroup in (2.4). -/
public theorem time_derivative (hStart : SmoothStart.Stmt) (hTang : FlowTangent.Stmt)
    (hSemi : SemigroupDerivative.Stmt) (hIto : ItoMean.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (e : Fin m → Plane → ℝ)
    (hc : ∀ i, Continuous (e i)) (hp : ∀ i, IsPeriodic l (e i))
    (he : ∀ i, IntegrableOn (e i) (cell l))
    (φ : (Fin m → ℝ) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hb : ∀ j : ℕ, ∃ C N : ℝ, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ C * (1 + ‖y‖) ^ N)
    (t : ℝ) (ht : 0 ≤ t) :
    let Φ (g : Height) := φ fun i => ∫ x in cell l, g x * e i x
    ∃ D, HasDerivWithinAt (fun r => fieldDeriv η d v P ξ r Φ h a) D (Ici 0) t := by
  let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let Q := cylinderReadout hl hlt e hc
  let Φ (g : Height) := φ fun i => ∫ x in cell l, g x * e i x
  let ψ (z : Fin (m + m) → ℝ) := fderiv ℝ φ (heightBlock m z) (tangentBlock m z)
  let J := testedState e he
  let L := testedNoise hl hlt e hc
  let X (s : ℝ) (ω : Ω) := J (U.state (s, ω))
  let D (s : ℝ) (ω : Ω) := J (U.drift (s, ω))
  let T := t + 1
  let Z (s r : ℝ) (ω : Ω) := L (stripNoise η d v ξ hl hlt s r ω)
  let S : Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
    fun i j => ∫ ω, Z 0 1 ω i * Z 0 1 ω j ∂P
  have hΦ : onTorus l Φ = φ ∘ Q := by
    funext g
    apply congrArg φ
    funext i
    exact (cylinderReadout_apply hl hlt e hc g i).symm
  have hΦg := cylinder_contDiff_growth Q (hφ.of_le (by simp)) (hb 1)
  have hSemi' := (hSemi η d v l hd hv hdl hlt Ω P ξ hξ Φ
    (hΦ.symm ▸ hΦg.1) (hΦ.symm ▸ hΦg.2)).1
  have hψ := tangent_test (heightBlock m) (tangentBlock m) hφ hb
  have hXm (r : ℝ) : Measurable (X r) := J.continuous.measurable.comp
    (U.state_measurable.comp ((measurable_const (a := r)).prodMk measurable_id))
  have hDm : Measurable (Function.uncurry D) :=
    J.continuous.measurable.comp U.drift_measurable
  let M := 2 * ‖a‖ + 1
  let c := ‖a‖ + 1
  let w := pairPotential η d v 0
  have hM : 0 ≤ M := by positivity
  have hXb (u : PairJets l) : ‖J (stateOn M c u)‖ ≤
      (‖J‖ * (1 + M + ‖c‖)) * (1 + ‖u‖) ^ 1 := by
    rw [pow_one, mul_assoc]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_stateOn_le hM c u)
      (norm_nonneg J))
  have hDb (u : PairJets l) : ‖J (driftOn w M u)‖ ≤
      (‖J‖ * ((1 + M) * (2 + |w|))) * (1 + ‖u‖) ^ 2 := by
    rw [mul_assoc ‖J‖]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_driftOn_le w hM u)
      (norm_nonneg J))
  have hmom (p : ℕ) : ∃ C : ℝ, ∀ r ∈ Icc 0 T,
      (∫⁻ ω, ‖X r ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal C ∧
        (∫⁻ ω, ‖D r ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal C := by
    obtain ⟨A, hA, hAb⟩ := U.observation_moments (G := fun u => J (stateOn M c u))
      hStart hd hv hdl hlt hξ (by positivity) 1 hXb T p
    obtain ⟨B, hB, hBb⟩ := U.observation_moments (G := fun u => J (driftOn w M u))
      hStart hd hv hdl hlt hξ (by positivity) 2 hDb T p
    refine ⟨(A + B).toReal, fun r hr => ?_⟩
    rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hA, hB⟩)]
    exact ⟨(hAb r hr).trans le_self_add, (hBb r hr).trans le_add_self⟩
  have hDc (r : ℝ) (hr : r ∈ Icc 0 T) :
      Tendsto (fun s => ∫⁻ ω, ‖D s ω - D r ω‖ₑ ^ 2 ∂P) (𝓝[Icc 0 T] r) (𝓝 0) :=
    U.observation_square_continuous (G := fun u => J (driftOn w M u)) hStart hd hv hdl hlt hξ
      (J.continuous.comp (continuous_driftOn w M)) (by positivity) 2 hDb hr
  have hun := tested_unit_tests (η := η) hd hv hdl hlt hξ e hc hp
  have hmean (i : Fin (m + m)) : ∫ ω, Z 0 1 ω i ∂P = 0 := by
    obtain ⟨k, hk⟩ := hun i
    exact (integral_congr_ae hk).trans (hξ.integral_eq_zero k)
  have hnoise (p : ℕ) : ∃ C : ℝ, ∀ s r, 0 ≤ s → s < r → r ≤ T →
      ∃ V : Ω → Fin (m + m) → ℝ, Measurable V ∧ IndepFun V (X s) P ∧
        (∀ i, ∫ ω, V ω i ∂P = 0) ∧ (∀ i j, ∫ ω, V ω i * V ω j ∂P = (r - s) * S i j) ∧
        (∫⁻ ω, ‖V ω‖ₑ ^ (2 * p) ∂P) ≤ ENNReal.ofReal (C * (r - s) ^ p) ∧
        ∀ᵐ ω ∂P, ∀ i, X r ω i = X s ω i + V ω i + ∫ q in s..r, D q ω i := by
    let B := ∫⁻ ω, ‖Z 0 1 ω‖ₑ ^ (2 * p) ∂P
    have hB : B < ⊤ := lintegral_finite_whiteNoise hξ.toIsWhiteNoise (Z 0 1) hun _
    refine ⟨B.toReal, fun s r hs hsr _ => ⟨Z s r, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact L.continuous.measurable.comp
        (measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise s r)
    · exact U.tested_indep hTang hd hv hdl hlt hξ hs J L
    · exact (strip_observation_mean_cov (η := η) hd hv hdl hlt hξ hsr L hmean).1
    · exact (strip_observation_mean_cov (η := η) hd hv hdl hlt hξ hsr L hmean).2
    · rw [show (∫⁻ ω, ‖Z s r ω‖ₑ ^ (2 * p) ∂P) = ENNReal.ofReal ((r - s) ^ p) * B from
          lintegral_strip_observation_pow (η := η) hd hv hdl hlt hξ hsr p L]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB.ne, mul_comm]
    · exact U.tested_increment hStart hTang hd hv hdl hlt hξ e hc he hs hsr
  have hIto' := hIto Ω P (m + m) T X D S (by dsimp only [T]; linarith)
    (fun r _ => hXm r) hDm hmom hDc hnoise ψ hψ.1 hψ.2 t ⟨ht, by dsimp only [T]; linarith⟩
  let b := ∫ ω, (fderiv ℝ ψ (X t ω) (D t ω) + (∑ i, ∑ j,
    S i j * iteratedFDeriv ℝ 2 ψ (X t ω) ![Pi.single i 1, Pi.single j 1]) / 2) ∂P
  have hvalue (r : ℝ) (hr : 0 ≤ r) :
      (∫ ω, ψ (X r ω) ∂P) = fieldDeriv η d v P ξ r Φ h a := by
    rw [(hSemi' r hr).2 h U.periodic |>.2 a |>.2.1]
    have hper := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr).2.2.1
    apply integral_congr_ae
    filter_upwards [U.ae_state_values hTang hd hv hdl hlt hξ r hr, hper] with ω hw hp'
    let u := toPeriodic l (flow η d v ξ 0 r h ω)
    let V := flowTangent η d v ξ 0 r h ω a
    have he₁ : compactReadout e he (U.state (r, ω)).1 = Q u :=
      compactReadout_agree hl hlt e hc he fun x => (hw x).1.trans
        (PeriodicHeight.toPeriodic_apply hl hlt (flow η d v ξ 0 r h ω).continuous
          (hp' h U.periodic).1 x).symm
    have he₂ : compactReadout e he (U.state (r, ω)).2 = Q V :=
      compactReadout_agree hl hlt e hc he fun x => (hw x).2
    have heX : X r ω = Fin.append (Q u) (Q V) := by
      change testedState e he _ = _
      rw [testedState, appendCLM_apply]
      change Fin.append (compactReadout e he (U.state (r, ω)).1)
        (compactReadout e he (U.state (r, ω)).2) = _
      rw [he₁, he₂]
    have hdφ := ((hφ.differentiable (by simp) (Q u)).hasFDerivAt.comp u Q.hasFDerivAt)
    change ψ (X r ω) = fderiv ℝ (onTorus l Φ) u V
    rw [hΦ, hdφ.fderiv, heX]
    simp only [ψ, heightBlock_append, tangentBlock_append, ContinuousLinearMap.comp_apply]
  have hwithin : 𝓝[Ici (0 : ℝ)] t = 𝓝[Icc 0 T] t := by
    rw [← Ici_inter_Iic, inter_comm]
    exact (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds
      (Iic_mem_nhds (show t < T by dsimp only [T]; linarith)))).symm
  refine ⟨b, ?_⟩
  have hh : HasDerivWithinAt (fun r => ∫ ω, ψ (X r ω) ∂P) b (Ici 0) t := by
    show HasFDerivWithinAt _ _ _ _
    rw [HasFDerivWithinAt, hwithin]
    exact hIto'
  exact hh.congr (fun r hr => (hvalue r hr).symm) (hvalue t ht).symm

end TangentPaths

end KPZ.HelfferSjostrand.Equation
