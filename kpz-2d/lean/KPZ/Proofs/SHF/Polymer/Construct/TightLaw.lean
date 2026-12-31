module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Tightness in law of random probability measures from tightness of their means

Source: `paper-shf/sections/07-polymer.tex:58` (Step 3 of the proof of Theorem E(a)): "Let
`λ > 0`. By Step 2 there are compact sets `E_j ⊂ 𝒞` with `sup_v 𝐏̄^v_T[E_j^c] ≤ λ 4^{-j}`. The set
of the measures `μ` with `μ(E_j^c) ≤ 2^{-j}` for all `j` is closed and tight, hence compact by
Prokhorov's theorem [Kallenberg, Theorem 16.3], and by Markov's inequality `𝐏^v_T` lies outside it
with probability at most `λ`."

`tight_law_of_tight_mean`: if the mean measures `E[Q_k]` of random probability measures `Q_k` on a
metric space `E` are tight, then the laws of the `Q_k` on `𝒫(E)` are tight: for every `ε > 0`
there is a compact `𝒦 ⊆ 𝒫(E)` with `P_k(Q_k ∉ 𝒦) ≤ ε` for all `k`. This is the tightness
hypothesis of `exists_measurable_integrals_eq` (`Construct/Ident.lean`). The weights are those of
`ENNReal.exists_pos_sum_of_countable` instead of print's `λ 4^{-j}`, `2^{-j}`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KPZ.SHF.PolymerConstruct

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The probability measures that give at most `u j` to the complement of `C j`, for every `j`. -/
def boundedOutside (C : ℕ → Set E) (u : ℕ → ℝ≥0∞) : Set (ProbabilityMeasure E) :=
  {μ | ∀ j, (μ : Measure E) (C j)ᶜ ≤ u j}

/-- The measure of an open set is lower semicontinuous on the probability measures. -/
theorem lowerSemicontinuous_measure_open {U : Set E} (hU : IsOpen U) :
    LowerSemicontinuous fun μ : ProbabilityMeasure E => (μ : Measure E) U := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro μ
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hU

theorem isClosed_boundedOutside {C : ℕ → Set E} (hC : ∀ j, IsClosed (C j)) (u : ℕ → ℝ≥0∞) :
    IsClosed (boundedOutside C u) := by
  have : boundedOutside C u =
      ⋂ j, (fun μ : ProbabilityMeasure E => (μ : Measure E) (C j)ᶜ) ⁻¹' Iic (u j) := by
    ext μ
    simp [boundedOutside]
  rw [this]
  exact isClosed_iInter fun j =>
    (lowerSemicontinuous_measure_open (hC j).isOpen_compl).isClosed_preimage (u j)

theorem isCompact_boundedOutside {C : ℕ → Set E} (hC : ∀ j, IsCompact (C j)) {u : ℕ → ℝ≥0∞}
    (hu : ∀ δ : ℝ≥0∞, 0 < δ → ∃ j, u j ≤ δ) : IsCompact (boundedOutside C u) := by
  have hcl := isClosed_boundedOutside (fun j => (hC j).isClosed) u
  rw [← hcl.closure_eq]
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  obtain ⟨j, hj⟩ := hu δ hδ
  refine ⟨C j, hC j, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hμ j).trans hj

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}

/-- **Tightness in law from tightness of the means** (Step 3 of the proof of Theorem E(a)). -/
theorem tight_law_of_tight_mean (Q : ∀ k, Ωk k → ProbabilityMeasure E)
    (hQ : ∀ k, Measurable (Q k))
    (hmean : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set E, IsCompact C ∧
      ∀ k, ∫⁻ ω, (Q k ω : Measure E) Cᶜ ∂Pk k ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (ProbabilityMeasure E), IsCompact K ∧
      ∀ k, Pk k {ω | Q k ω ∉ K} ≤ ε := by
  intro ε hε
  obtain ⟨w, hw0, hwsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  set u : ℕ → ℝ≥0∞ := fun j => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ with hu_def
  have hu0 : ∀ j, u j ≠ 0 := fun j => by simp [hu_def]
  have hutop : ∀ j, u j ≠ ⊤ := fun j => by simp [hu_def]
  have hmpos : ∀ j, 0 < (w j : ℝ≥0∞) * u j := fun j =>
    ENNReal.mul_pos (by exact_mod_cast (hw0 j).ne') (hu0 j)
  choose C hC hCmean using fun j => hmean _ (hmpos j)
  refine ⟨boundedOutside C u, isCompact_boundedOutside hC fun δ hδ => ?_, fun k => ?_⟩
  · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
    refine ⟨n, le_trans ?_ hn.le⟩
    simp only [hu_def]
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ n)
  · have hsub : {ω | Q k ω ∉ boundedOutside C u} ⊆
        ⋃ j, {ω | u j ≤ (Q k ω : Measure E) (C j)ᶜ} := by
      intro ω hω
      simp only [boundedOutside, mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨j, hj⟩ := hω
      exact mem_iUnion.2 ⟨j, hj.le⟩
    have hmeas : ∀ j, Measurable fun ω => (Q k ω : Measure E) (C j)ᶜ := fun j =>
      (Measure.measurable_coe (hC j).isClosed.isOpen_compl.measurableSet).comp
        (measurable_subtype_coe.comp (hQ k))
    calc Pk k {ω | Q k ω ∉ boundedOutside C u}
        ≤ Pk k (⋃ j, {ω | u j ≤ (Q k ω : Measure E) (C j)ᶜ}) := measure_mono hsub
      _ ≤ ∑' j, Pk k {ω | u j ≤ (Q k ω : Measure E) (C j)ᶜ} := measure_iUnion_le _
      _ ≤ ∑' j, (w j : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        refine (meas_ge_le_lintegral_div (hmeas j).aemeasurable (hu0 j) (hutop j)).trans ?_
        calc (∫⁻ ω, (Q k ω : Measure E) (C j)ᶜ ∂Pk k) / u j ≤ (w j : ℝ≥0∞) * u j / u j :=
              ENNReal.div_le_div_right (hCmean j k) _
          _ = w j := ENNReal.mul_div_cancel_right (hu0 j) (hutop j)
      _ ≤ ε := hwsum.le

end KPZ.SHF.PolymerConstruct
