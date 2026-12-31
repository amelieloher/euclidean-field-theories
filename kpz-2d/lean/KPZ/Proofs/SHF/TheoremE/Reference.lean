module

public import KPZ.Statements.SHF.Polymer
import KPZ.Proofs.SHF.TheoremE.Portmanteau
import KPZ.Proofs.SHF.TheoremE.Prelimit
import KPZ.Proofs.SHF.TheoremE.Mean
import KPZ.Proofs.SHF.Exit
import KPZ.Proofs.SHF.Transfer.Unconditional
import KPZ.Proofs.Closed.SampledPathTails

/-!
# Theorem E(b), (c) of the SHF paper for a reference limit point, from Theorem E(a)

Source: `paper-shf/sections/07-polymer.tex:67-72` (proof of (b)) and `07:124` (proof of (c)).

For a reference limit point `Z₀` (`θ = θ_*`, `R_* = 1`) and a polymer `Pol` of `Z₀` at `b = 1`,
`T > 2`, with `𝔯_* = flowRadius P Z₀ 1 T`:
* (b) `𝐏̄_T[sup |X| > z 𝔯_*] ≤ C e^{-cz²}`: the set is open, its complement closed; the means of the
  polymers of the mollified equation along the sequence `v_k` of `Z₀` converge (Theorem E(a),
  `limsup_lintegral_closed_le`), the tail bound is `SampledPathTails` (`mean_strictExit_le`), and
  `𝔯_{v_k}(T) → 𝔯_*(T)` (Proposition 2.4(i), `transfer_partSequence`);
* (c) for `T ≥ T₀`: `𝐏̄_T[sup |X| ≥ c 𝔯_*] ≥ c` and `P[𝐏_T(sup |X| ≥ c 𝔯_*) ≥ c/2] ≥ c/2`, from
  Proposition 7.2 (`exit`, `mean_exit_ge`) with `c = c_e/2` (or smaller), as printed.
The constants `C = C_tails`, `c = min(c_tails, c_e/2)`, `T₀ = max(T_e, 2)` depend only on `η`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremEProof

/-- The mean polymer of an event and of its complement add up to one. -/
theorem lintegral_polymer_add_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a c : ℝ} {Pol : Ω → ProbabilityMeasure (PathOn a c)}
    (hPol : Measurable Pol) {E : Set (PathOn a c)} (hE : MeasurableSet E) :
    ∫⁻ ω, (Pol ω : Measure (PathOn a c)) E ∂P + ∫⁻ ω, (Pol ω : Measure (PathOn a c)) Eᶜ ∂P = 1 := by
  have hm : Measurable fun ω => (Pol ω : Measure (PathOn a c)) E :=
    (Measure.measurable_coe hE).comp (measurable_subtype_coe.comp hPol)
  rw [← lintegral_add_left hm]
  simp [prob_add_prob_compl hE]

/-- `𝔯 > 0`. -/
public theorem flowRadius_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Flow Ω)
    (b : ℝ) {T : ℝ} (hT : 0 < T) : 0 < flowRadius P Z b T := by
  unfold flowRadius
  refine Real.sqrt_pos.2 (mul_pos hT ?_)
  unfold flowSize
  split_ifs <;> positivity

/-- From `x + y = 1` and `1 - a ≤ y`: `x ≤ a`. -/
theorem le_of_add_eq_one {x y a : ℝ≥0∞} (hxy : x + y = 1) (hy : 1 - a ≤ y) : x ≤ a := by
  have h1 : x + (1 - a) ≤ 1 := by
    calc x + (1 - a) ≤ x + y := by gcongr
      _ = 1 := hxy
  have h2 : x ≤ 1 - (1 - a) :=
    ENNReal.le_sub_of_add_le_right (tsub_le_self.trans_lt ENNReal.one_lt_top).ne h1
  exact h2.trans tsub_tsub_le

/-- **Theorem E(b), (c) for reference limit points, from Theorem E(a).** -/
public theorem reference_bounds (hA : TheoremE.partLimit.Stmt) (η : Mollifier) :
    ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
      IsRefLimitPoint η P Z₀ →
    ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1), 2 < T →
    ∀ Pol : Ω → ProbabilityMeasure (PathOn 1 (T - 1)), IsPolymerOf P Z₀ 1 T h Pol →
      (∀ z : ℝ, 0 ≤ z →
        ∫⁻ ω, (Pol ω : Measure (PathOn 1 (T - 1)))
            (strictExitEvent (z * flowRadius P Z₀ 1 T)) ∂P ≤
          ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) ∧
      (T₀ ≤ T →
        ENNReal.ofReal c ≤ ∫⁻ ω, (Pol ω : Measure (PathOn 1 (T - 1)))
            (exitEvent (c * flowRadius P Z₀ 1 T)) ∂P ∧
        ENNReal.ofReal (c / 2) ≤
          P {ω | ENNReal.ofReal (c / 2) ≤
            (Pol ω : Measure (PathOn 1 (T - 1))) (exitEvent (c * flowRadius P Z₀ 1 T))}) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H⟩ := KPZ.sampledPathTails
  obtain ⟨cₑ, Tₑ, hcₑ, hexit⟩ := exit η
  have hc : 0 < min c₁ (cₑ / 2) := lt_min hc₁ (by positivity)
  refine ⟨C₁, min c₁ (cₑ / 2), max Tₑ 2, hC₁, hc, ?_⟩
  intro Ω _ P _ Z₀ hZ T h hT Pol hPol
  obtain ⟨hflow, v, hv, hv0, N, hconv⟩ := hZ
  let mE : MeasurableSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := borel _
  have : BorelSpace (ProbabilityMeasure (PathOn 1 (T - 1)) × ℝ) := ⟨rfl⟩
  have hlaw : TendstoInDistribution (fun k ω => (mollifiedPolymer η (v k) (N.ξ k) T ω,
        heatKernel T 0 * (twoEndedMass η (refCutoff (v k)) (v k) (N.ξ k) 0 T 0 0 ω).toReal))
      atTop (fun ω => (Pol ω, (flowKernel Z₀ 1 0 T 0 0 ω).toReal)) N.P P :=
    hA η v hv hv0 N Ω P Z₀ ⟨hflow, v, hv, hv0, N, hconv⟩ hconv T h hT Pol hPol
  have hport : ∀ F : Set (PathOn 1 (T - 1)), IsClosed F →
      limsup (fun k => ∫⁻ ω, (mollifiedPolymer η (v k) (N.ξ k) T ω :
          Measure (PathOn 1 (T - 1))) F ∂N.P k) atTop ≤
        ∫⁻ ω, (Pol ω : Measure (PathOn 1 (T - 1))) F ∂P := fun F hF =>
    limsup_lintegral_closed_le hlaw Prod.fst continuous_fst hF
  have hT2 : (2 : ℝ) ≤ T := hT.le
  have hrs : 0 < flowRadius P Z₀ 1 T := flowRadius_pos P Z₀ 1 (by linarith)
  have hrk : Tendsto (fun k => Real.sqrt
      (T * twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T)) atTop
      (𝓝 (flowRadius P Z₀ 1 T)) :=
    ((transfer_partSequence η v hv hv0 N Ω P Z₀ hflow hconv).1 T hT2).2.2
  refine ⟨fun z hz => ?_, fun hT₀ => ?_⟩
  · -- (b)
    set G : Set (PathOn 1 (T - 1)) := strictExitEvent (z * flowRadius P Z₀ 1 T) with hGdef
    have hG : IsOpen G := isOpen_strictExitEvent _
    have hzr : 0 ≤ z * flowRadius P Z₀ 1 T := mul_nonneg hz hrs.le
    have ha : Tendsto (fun k => ENNReal.ofReal (C₁ * Real.exp (-c₁ * (z * flowRadius P Z₀ 1 T /
        Real.sqrt (T * twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T)) ^ 2)))
        atTop (𝓝 (ENNReal.ofReal (C₁ * Real.exp (-c₁ * z ^ 2)))) := by
      have hq := (tendsto_const_nhds (x := z * flowRadius P Z₀ 1 T)).div hrk hrs.ne'
      rw [mul_div_cancel_right₀ _ hrs.ne'] at hq
      have hcont : Continuous fun x : ℝ => ENNReal.ofReal (C₁ * Real.exp (-c₁ * x ^ 2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (hcont.tendsto z).comp hq
    have hlow : ∀ᶠ k in atTop,
        1 - ENNReal.ofReal (C₁ * Real.exp (-c₁ * (z * flowRadius P Z₀ 1 T /
          Real.sqrt (T * twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T)) ^ 2)) ≤
        ∫⁻ ω, (mollifiedPolymer η (v k) (N.ξ k) T ω : Measure (PathOn 1 (T - 1))) Gᶜ ∂N.P k := by
      filter_upwards [hrk.eventually (eventually_gt_nhds hrs)] with k hk
      have hle := mean_strictExit_le (η := η) (C₁ := C₁) (c₁ := c₁)
        (fun η d v l hd hv hdl Ω _ P _ ξ hξ s t hst x y =>
          (H η d v l hd hv hdl Ω P ξ hξ s t hst x y).2) (hv k) (N.white k) hT2 hzr hk
      have hsum := lintegral_mollifiedPolymer_add_compl (η := η) (hv k) (N.white k).toIsWhiteNoise
        hT2 hG.measurableSet
      refine (tsub_le_tsub_left hle 1).trans ?_
      rw [tsub_le_iff_right, add_comm, hsum]
    have hlim := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto _).comp ha
    have hPolG : 1 - ENNReal.ofReal (C₁ * Real.exp (-c₁ * z ^ 2)) ≤
        ∫⁻ ω, (Pol ω : Measure (PathOn 1 (T - 1))) Gᶜ ∂P := by
      rw [← hlim.limsup_eq]
      exact (limsup_le_limsup hlow).trans (hport _ hG.isClosed_compl)
    have hx := le_of_add_eq_one (lintegral_polymer_add_compl hPol.1 hG.measurableSet) hPolG
    refine hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) hC₁.le))
    have := min_le_left c₁ (cₑ / 2)
    nlinarith [sq_nonneg z]
  · -- (c)
    have hTₑ : Tₑ ≤ T := (le_max_left _ _).trans hT₀
    set c := min c₁ (cₑ / 2) with hcdef
    set E : Set (PathOn 1 (T - 1)) := exitEvent (cₑ / 2 * flowRadius P Z₀ 1 T) with hEdef
    have hE : IsClosed E := isClosed_exitEvent h _
    have hev : ∀ᶠ k in atTop, ENNReal.ofReal cₑ ≤
        ∫⁻ ω, (mollifiedPolymer η (v k) (N.ξ k) T ω : Measure (PathOn 1 (T - 1))) E ∂N.P k := by
      filter_upwards [hrk.eventually (lt_mem_nhds (half_lt_self hrs)),
        hv0.eventually (Iic_mem_nhds one_pos)] with k hk hk1
      refine mean_exit_ge (hexit (v k) (hv k) hk1 (N.Ω k) (N.P k) (N.ξ k) (N.white k) T hTₑ)
        (hv k) (N.white k) hT2 ?_
      rw [mul_comm (cₑ / 2), mul_div_assoc']
      rw [div_le_iff₀ two_pos]
      nlinarith
    have hmean : ENNReal.ofReal cₑ ≤ ∫⁻ ω, (Pol ω : Measure (PathOn 1 (T - 1))) E ∂P :=
      (le_limsup_of_frequently_le hev.frequently).trans (hport E hE)
    have hsub : E ⊆ exitEvent (c * flowRadius P Z₀ 1 T) := by
      rintro X ⟨s, hs⟩
      refine ⟨s, le_trans ?_ hs⟩
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hrs.le
    have hmean' : ENNReal.ofReal cₑ ≤
        ∫⁻ ω, (Pol ω : Measure (PathOn 1 (T - 1))) (exitEvent (c * flowRadius P Z₀ 1 T)) ∂P :=
      hmean.trans (lintegral_mono fun ω => measure_mono hsub)
    have hccₑ : c ≤ cₑ := (min_le_right _ _).trans (by linarith)
    refine ⟨(ENNReal.ofReal_le_ofReal hccₑ).trans hmean', ?_⟩
    -- the second claim
    set f : Ω → ℝ≥0∞ := fun ω =>
      (Pol ω : Measure (PathOn 1 (T - 1))) (exitEvent (c * flowRadius P Z₀ 1 T)) with hfdef
    have hf : Measurable f :=
      (Measure.measurable_coe (isClosed_exitEvent h _).measurableSet).comp
        (measurable_subtype_coe.comp hPol.1)
    have hS : MeasurableSet {ω | ENNReal.ofReal (c / 2) ≤ f ω} :=
      measurableSet_le measurable_const hf
    have hbound : ∫⁻ ω, f ω ∂P ≤ ENNReal.ofReal (c / 2) + P {ω | ENNReal.ofReal (c / 2) ≤ f ω} := by
      calc ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, (ENNReal.ofReal (c / 2) +
            {ω | ENNReal.ofReal (c / 2) ≤ f ω}.indicator 1 ω) ∂P := by
            refine lintegral_mono fun ω => ?_
            by_cases hω : ENNReal.ofReal (c / 2) ≤ f ω
            · rw [indicator_of_mem (show ω ∈ {ω | ENNReal.ofReal (c / 2) ≤ f ω} from hω),
                Pi.one_apply]
              exact (prob_le_one).trans le_add_self
            · rw [indicator_of_notMem (show ω ∉ {ω | ENNReal.ofReal (c / 2) ≤ f ω} from hω),
                add_zero]
              exact (not_le.1 hω).le
        _ = ENNReal.ofReal (c / 2) + P {ω | ENNReal.ofReal (c / 2) ≤ f ω} := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator_one hS]
    have h1 : ENNReal.ofReal c ≤ ENNReal.ofReal (c / 2) + P {ω | ENNReal.ofReal (c / 2) ≤ f ω} :=
      ((ENNReal.ofReal_le_ofReal hccₑ).trans hmean').trans hbound
    have h2 : ENNReal.ofReal c - ENNReal.ofReal (c / 2) = ENNReal.ofReal (c / 2) := by
      rw [← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      ring
    calc ENNReal.ofReal (c / 2) = ENNReal.ofReal c - ENNReal.ofReal (c / 2) := h2.symm
      _ ≤ P {ω | ENNReal.ofReal (c / 2) ≤ f ω} := tsub_le_iff_left.2 h1

end KPZ.SHF.TheoremEProof
