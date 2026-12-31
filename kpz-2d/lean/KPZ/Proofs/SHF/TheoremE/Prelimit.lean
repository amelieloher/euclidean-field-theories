module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Statements.Sec08.Tails
public import KPZ.Proofs.SHF.TheoremE.Mean

/-!
# Theorem E of the SHF paper: the bounds on the polymer of the mollified equation

Source: `paper-shf/sections/07-polymer.tex:68-70` (the second bound of `[ALstrong, Lemma 4.2]`,
`SampledPathTails`, for the path `Y` of `K^1_{0,T}(0,0)`) and `07:124` (Proposition 7.2,
`Exit.Stmt`), read on the mean `𝐏̄^v_T` of the polymer of the mollified equation
(`lintegral_mollifiedPolymer`).

* `mean_strictExit_le`: for `r = (T A_v(T))^{1/2} > 0`, `ρ ≥ 0`:
  `𝐏̄^v_T[sup |X| > ρ] ≤ C e^{-c (ρ/r)²}` with the constants of `SampledPathTails`;
* `mean_exit_ge`: if `ρ ≤ c_e r`: `𝐏̄^v_T[sup |X| ≥ ρ] ≥ c_e` with the constants of `Exit`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.TheoremEProof

variable {η : Mollifier} {v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The restricted path exits strictly iff the path does during `[1, T-1]`. -/
theorem restrictPath_mem_strictExitEvent {T ρ : ℝ} {X : Path} :
    restrictPath T X ∈ strictExitEvent ρ ↔ ∃ s ∈ Icc 1 (T - 1), ρ < ‖X s‖ := by
  simp only [strictExitEvent, mem_ofPred_eq, restrictPath_apply]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, s.2, hs⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs⟩, h⟩

/-- The restricted path exits iff the path does during `[1, T-1]`. -/
theorem restrictPath_mem_exitEvent {T ρ : ℝ} {X : Path} :
    restrictPath T X ∈ exitEvent ρ ↔ ∃ s ∈ Icc 1 (T - 1), ρ ≤ ‖X s‖ := by
  simp only [exitEvent, mem_ofPred_eq, restrictPath_apply]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, s.2, hs⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs⟩, h⟩

/-- The exit events are measurable (they are open, resp. closed, for `a ≤ c`). -/
public theorem isOpen_strictExitEvent {a c : ℝ} (ρ : ℝ) :
    IsOpen (strictExitEvent ρ : Set (PathOn a c)) := by
  have : (strictExitEvent ρ : Set (PathOn a c)) = ⋃ s, {X | ρ < ‖X s‖} := by
    ext X
    simp [strictExitEvent]
  rw [this]
  exact isOpen_iUnion fun s => isOpen_lt continuous_const (continuous_eval_const s).norm

public theorem isClosed_exitEvent {a c : ℝ} (h : a ≤ c) (ρ : ℝ) :
    IsClosed (exitEvent ρ : Set (PathOn a c)) := by
  have : Nonempty (Icc a c) := ⟨⟨a, left_mem_Icc.2 h⟩⟩
  have : (exitEvent ρ : Set (PathOn a c)) = {X | ρ ≤ ‖X‖} := by
    ext X
    simp only [exitEvent, mem_ofPred_eq]
    rw [← not_iff_not, not_exists, not_le]
    simp only [not_le]
    exact (ContinuousMap.norm_lt_iff_of_nonempty X).symm
  rw [this]
  exact isClosed_le continuous_const continuous_norm

/-- **The tail bound for the polymer of the mollified equation** (`07:68-70`). -/
public theorem mean_strictExit_le {C₁ c₁ : ℝ}
    (htails : ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v → ENNReal.ofReal d ≤ l →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ s t : ℝ, s + 2 ≤ t → ∀ x y : Plane,
        ∀ z : ℝ, 0 ≤ z →
          sampledLaw η d v P ξ (Set.Icc (s + 1) (t - 1)) s t
            (Kernel.const Ω (Measure.dirac (x, y)))
            {p | ∃ r ∈ Set.Icc s t, z * Real.sqrt ((t - s) * twoEndedGrowthSize η d v P ξ (t - s)) <
              ‖p.2 r - x - ((r - s) / (t - s)) • (y - x)‖} ≤
            ENNReal.ofReal (C₁ * Real.exp (-c₁ * z ^ 2)))
    (hv : 0 < v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : 0 < Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T)) :
    ∫⁻ ω, (mollifiedPolymer η v ξ T ω : Measure (PathOn 1 (T - 1))) (strictExitEvent ρ) ∂P ≤
      ENNReal.ofReal (C₁ * Real.exp
        (-c₁ * (ρ / Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T)) ^ 2)) := by
  set r := Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T) with hrdef
  have hd : 0 < refCutoff v := Real.exp_pos _
  rw [lintegral_mollifiedPolymer hv hξ.toIsWhiteNoise hT (isOpen_strictExitEvent ρ).measurableSet]
  have h := htails η (refCutoff v) v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith) 0 0 (ρ / r)
    (div_nonneg hρ hr.le)
  simp only [zero_add, sub_zero, smul_zero] at h
  refine le_trans (measure_mono ?_) h
  intro p hp
  simp only [mem_preimage] at hp
  obtain ⟨s, hs, hlt⟩ := restrictPath_mem_strictExitEvent.1 hp
  refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  rw [← hrdef, div_mul_cancel₀ _ hr.ne']
  exact hlt

/-- **The exit bound for the polymer of the mollified equation** (`07:124`, Proposition 7.2). -/
public theorem mean_exit_ge {cₑ T : ℝ}
    (hexit : ENNReal.ofReal cₑ ≤
      sampledLaw η (refCutoff v) v P ξ (Set.Icc 1 (T - 1)) 0 T
        (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane))))
        {p | ∃ s ∈ Set.Icc 1 (T - 1),
          cₑ * Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T) ≤ ‖p.2 s‖})
    (hv : 0 < v) (hξ : IsRegularWhiteNoise ⊤ ξ P) (hT : 2 ≤ T) {ρ : ℝ}
    (hρ : ρ ≤ cₑ * Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T)) :
    ENNReal.ofReal cₑ ≤ ∫⁻ ω, (mollifiedPolymer η v ξ T ω : Measure (PathOn 1 (T - 1))) (exitEvent ρ) ∂P := by
  rw [lintegral_mollifiedPolymer hv hξ.toIsWhiteNoise hT
    (isClosed_exitEvent (by linarith) ρ).measurableSet]
  refine hexit.trans (measure_mono ?_)
  rintro p ⟨s, hs, hle⟩
  simp only [mem_preimage]
  exact restrictPath_mem_exitEvent.2 ⟨s, hs, hρ.trans hle⟩

end KPZ.SHF.TheoremEProof
