module

public import KPZ.Defs.SHF.Flows
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# Approximation of integrable tests by compactly supported ones (SHF paper, Lemma 2.3(b))

Source: the proof of Lemma 2.3(b), `paper-shf/sections/02-setting.tex:162`: "In general we choose
continuous `f^n_j ≥ 0` of compact support with `∬ |f_j - f^n_j| p_{t_j-s_j}(y-x) dx dy ≤ 1/n`.
The kernel and the measure have the mean `p_{t_j-s_j}(y-x)` ... So replacing `f_j` by `f^n_j`
changes each integral by at most `1/n` in `L¹`, for every `v` and in the limit, and the claim
follows from [Billingsley, Theorem 3.2]."

* `abs_toReal_lintegral_sub_integral_le`: at a fixed measure `m`, the difference of
  `(∫ f dm).toReal` and `∫ g dm` is at most `∫ |f - g| dm` (with `f = ⊤` charged as `⊤`).
* `measure_le_of_mean`: for a random measure with mean measure `ν`, the probability that the two
  integrals are `δ`-apart is at most `∫ |f - g| dν / δ` (Markov).
* `exists_compactSupport_approx`: a `ν`-integrable `f ≥ 0`, `ν` locally finite, is approximated in
  `L¹(ν)` by a compactly supported continuous function.
* `fddTendsto_of_forall_measure_le`: convergence in probability, coordinatewise, gives convergence
  in finite-dimensional law (on one probability space).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF

/-- The defect `|f - g|`, charged as `⊤` where `f = ⊤`. -/
@[expose] public noncomputable def approxDefect (f : Plane × Plane → ℝ≥0∞)
    (g : Plane × Plane → ℝ) (z : Plane × Plane) : ℝ≥0∞ :=
  ‖(f z).toReal - g z‖ₑ + {z | f z = ⊤}.indicator (fun _ => ⊤) z

public theorem measurable_approxDefect {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f)
    {g : Plane × Plane → ℝ} (hg : Measurable g) : Measurable (approxDefect f g) :=
  (hf.ennreal_toReal.sub hg).enorm.add
    (measurable_const.indicator (hf (measurableSet_singleton ⊤)))

/-- If the defect has a finite integral, the set where `f = ⊤` is null. -/
private theorem measure_eq_top_null (m : Measure (Plane × Plane)) {f : Plane × Plane → ℝ≥0∞}
    (hf : Measurable f) {g : Plane × Plane → ℝ} (hD : ∫⁻ z, approxDefect f g z ∂m < ⊤) :
    m {z | f z = ⊤} = 0 := by
  have hS : MeasurableSet {z | f z = ⊤} := hf (measurableSet_singleton ⊤)
  have hle : ∫⁻ z, {z | f z = ⊤}.indicator (fun _ => (⊤ : ℝ≥0∞)) z ∂m ≤
      ∫⁻ z, approxDefect f g z ∂m :=
    lintegral_mono fun z => le_add_self
  rw [lintegral_indicator_const hS] at hle
  by_contra h
  rw [ENNReal.top_mul h] at hle
  exact (lt_of_le_of_lt hle hD).ne rfl

/-- At a fixed measure: `|(∫ f dm).toReal - ∫ g dm| ≤ (∫ |f - g| dm).toReal`. -/
public theorem abs_toReal_lintegral_sub_integral_le (m : Measure (Plane × Plane))
    {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) {g : Plane × Plane → ℝ} (hg : Measurable g)
    (hD : ∫⁻ z, approxDefect f g z ∂m < ⊤) (hG : ∫⁻ z, ‖g z‖ₑ ∂m < ⊤) :
    |(∫⁻ z, f z ∂m).toReal - ∫ z, g z ∂m| ≤ (∫⁻ z, approxDefect f g z ∂m).toReal := by
  set F : Plane × Plane → ℝ := fun z => (f z).toReal with hFdef
  have hFm : Measurable F := hf.ennreal_toReal
  have hnull := measure_eq_top_null m hf hD
  have hae : (fun z => f z) =ᵐ[m] fun z => ENNReal.ofReal (F z) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun z hz => ?_) hnull
    simp only [Set.mem_ofPred_eq] at hz ⊢
    by_contra h
    exact hz (ENNReal.ofReal_toReal h).symm
  have hdiff : ∫⁻ z, ‖F z - g z‖ₑ ∂m < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun z => le_self_add) hD
  have hFint : Integrable F m := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_)
      (lt_of_le_of_lt (lintegral_add_left' (hFm.sub hg).enorm.aemeasurable _).le
        (ENNReal.add_lt_top.2 ⟨hdiff, hG⟩))
    calc ‖F z‖ₑ = ‖(F z - g z) + g z‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖F z - g z‖ₑ + ‖g z‖ₑ := enorm_add_le _ _
  have hgint : Integrable g m := ⟨hg.aestronglyMeasurable, hG⟩
  have hFeq : (∫⁻ z, f z ∂m).toReal = ∫ z, F z ∂m := by
    rw [lintegral_congr_ae hae, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => ENNReal.toReal_nonneg) hFm.aestronglyMeasurable]
  rw [hFeq, ← integral_sub hFint hgint]
  calc |∫ z, (F z - g z) ∂m| = ‖∫ z, (F z - g z) ∂m‖ := (Real.norm_eq_abs _).symm
    _ ≤ (∫⁻ z, ENNReal.ofReal ‖F z - g z‖ ∂m).toReal :=
        norm_integral_le_lintegral_norm _
    _ ≤ (∫⁻ z, approxDefect f g z ∂m).toReal := by
        refine ENNReal.toReal_mono hD.ne (lintegral_mono fun z => ?_)
        rw [ofReal_norm]
        exact le_self_add

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Ω → Measure (Plane × Plane)} {ν : Measure (Plane × Plane)}

/-- **The `L¹` approximation in probability.** For a random measure `μ` with mean measure `ν`,
`P[δ ≤ |(∫ f dμ).toReal - ∫ g dμ|] ≤ ∫ |f - g| dν / δ`. -/
public theorem measure_le_of_mean
    (hmeas : ∀ h : Plane × Plane → ℝ≥0∞, Measurable h → Measurable fun ω => ∫⁻ z, h z ∂μ ω)
    (hmean : ∀ h : Plane × Plane → ℝ≥0∞, Measurable h →
      ∫⁻ ω, ∫⁻ z, h z ∂μ ω ∂P = ∫⁻ z, h z ∂ν)
    {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) (hfν : ∫⁻ z, f z ∂ν < ⊤)
    {g : Plane × Plane → ℝ} (hg : Measurable g) (hgν : ∫⁻ z, ‖g z‖ₑ ∂ν < ⊤) {δ : ℝ}
    (hδ : 0 < δ) :
    P {ω | δ ≤ |(∫⁻ z, f z ∂μ ω).toReal - ∫ z, g z ∂μ ω|} ≤
      (∫⁻ z, ‖(f z).toReal - g z‖ₑ ∂ν) / ENNReal.ofReal δ := by
  have hD := measurable_approxDefect hf hg
  have hgm : Measurable fun z => ‖g z‖ₑ := hg.enorm
  set S₁ := {ω | ENNReal.ofReal δ ≤ ∫⁻ z, approxDefect f g z ∂μ ω}
  set S₂ := {ω | ∫⁻ z, ‖g z‖ₑ ∂μ ω = ⊤}
  have hsub : {ω | δ ≤ |(∫⁻ z, f z ∂μ ω).toReal - ∫ z, g z ∂μ ω|} ⊆ S₁ ∪ S₂ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases h₂ : ∫⁻ z, ‖g z‖ₑ ∂μ ω = ⊤
    · exact Or.inr h₂
    by_cases h₁ : ∫⁻ z, approxDefect f g z ∂μ ω = ⊤
    · exact Or.inl (by simp only [S₁, Set.mem_ofPred_eq, h₁, le_top])
    left
    have hle := abs_toReal_lintegral_sub_integral_le (μ ω) hf hg (lt_top_iff_ne_top.2 h₁)
      (lt_top_iff_ne_top.2 h₂)
    simp only [S₁, Set.mem_ofPred_eq]
    rw [← ENNReal.ofReal_toReal h₁]
    exact ENNReal.ofReal_le_ofReal (hω.trans hle)
  have hS₂ : P S₂ = 0 := by
    have h := ae_lt_top (hmeas _ hgm) (by rw [hmean _ hgm]; exact hgν.ne)
    rw [ae_iff] at h
    refine measure_mono_null (fun ω hω => ?_) h
    simp only [S₂, Set.mem_ofPred_eq] at hω
    simp [hω]
  have hnull : ν {z | f z = ⊤} = 0 := by
    have h := ae_lt_top hf hfν.ne
    rw [ae_iff] at h
    refine measure_mono_null (fun z hz => ?_) h
    simp only [Set.mem_ofPred_eq] at hz ⊢
    simp [hz]
  have hDν : ∫⁻ z, approxDefect f g z ∂ν = ∫⁻ z, ‖(f z).toReal - g z‖ₑ ∂ν := by
    have hm1 : Measurable fun z => ‖(f z).toReal - g z‖ₑ := (hf.ennreal_toReal.sub hg).enorm
    have hS : MeasurableSet {z | f z = ⊤} := hf (measurableSet_singleton ⊤)
    unfold approxDefect
    rw [lintegral_add_left hm1, lintegral_indicator_const hS, hnull, mul_zero, add_zero]
  have hS₁ : P S₁ ≤ (∫⁻ z, ‖(f z).toReal - g z‖ₑ ∂ν) / ENNReal.ofReal δ := by
    refine (meas_ge_le_lintegral_div (hmeas _ hD).aemeasurable
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top).trans ?_
    rw [hmean _ hD, hDν]
  calc P {ω | δ ≤ |(∫⁻ z, f z ∂μ ω).toReal - ∫ z, g z ∂μ ω|} ≤ P (S₁ ∪ S₂) :=
        measure_mono hsub
    _ ≤ P S₁ + P S₂ := measure_union_le _ _
    _ ≤ _ := by rw [hS₂, add_zero]; exact hS₁

end Random

/-- **Compactly supported approximation.** For a locally finite `ν` and measurable `f ≥ 0` with
`∫ f dν < ∞`, there is `g ∈ C_c` with `∫ |f - g| dν ≤ ε` (and `∫ |g| dν < ∞`). -/
public theorem exists_compactSupport_approx (ν : Measure (Plane × Plane))
    [IsLocallyFiniteMeasure ν] {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f)
    (hfν : ∫⁻ z, f z ∂ν < ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : C_c(Plane × Plane, ℝ), ∫⁻ z, ‖(f z).toReal - g z‖ₑ ∂ν ≤ ε ∧
      ∫⁻ z, ‖g z‖ₑ ∂ν < ⊤ := by
  have := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hint : Integrable (fun z => (f z).toReal) ν := by
    refine ⟨hf.ennreal_toReal.aestronglyMeasurable, lt_of_le_of_lt
      (lintegral_mono fun z => ?_) hfν⟩
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  obtain ⟨g, hgc, hle, hgcont, hgint⟩ := hint.exists_hasCompactSupport_lintegral_sub_le hε
  exact ⟨⟨⟨g, hgcont⟩, hgc⟩, hle, hgint.2⟩

section Fdd

variable {J : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A constant family converges in finite-dimensional law to itself. -/
public theorem fddTendsto_const (Y : J → Ω → ℝ) (hY : ∀ j, AEMeasurable (Y j) P) :
    FddTendsto (fun _ : ℕ => P) (fun _ => Y) P Y := by
  intro n j
  have hm : AEMeasurable (fun ω (i : Fin n) => Y (j i) ω) P :=
    AEMeasurable.of_eval fun i => hY (j i)
  exact ⟨fun _ => hm, hm, tendsto_const_nhds⟩

/-- Coordinatewise convergence in probability on one space gives convergence in
finite-dimensional law. -/
public theorem fddTendsto_of_forall_measure_le (X : ℕ → J → Ω → ℝ) (Y : J → Ω → ℝ)
    (hX : ∀ k j, AEMeasurable (X k j) P) (hY : ∀ j, AEMeasurable (Y j) P)
    (h : ∀ j : J, ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      P {ω | δ ≤ |X k j ω - Y j ω|} ≤ ENNReal.ofReal ε) :
    FddTendsto (fun _ : ℕ => P) X P Y := by
  refine fddTendsto_of_approx (fun _ _ => Y) (fun _ => Y) X Y
    (fun _ => fddTendsto_const Y hY) (fddTendsto_const Y hY) ?_ hX
  intro j δ hδ ε hε
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [h j δ hδ ε hε] with k hk
  simpa only [abs_sub_comm] using hk

end Fdd

end KPZ.SHF
