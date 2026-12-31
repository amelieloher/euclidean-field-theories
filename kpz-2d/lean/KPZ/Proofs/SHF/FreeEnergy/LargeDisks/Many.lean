module

public import KPZ.Statements.SHF.FreeEnergy
public import KPZ.Proofs.SHF.FreeEnergy.LargeDisks.Grid
import KPZ.Proofs.SHF.FreeEnergy.LargeDisks.Count
import KPZ.Proofs.SHF.FreeEnergy.LargeDisks.Disk

/-!
# Corollary 1.2 of the SHF paper: many disks (Step 1, (e.largedisks)), given Theorem C

Source: `paper-shf/sections/06-fluctuations.tex:202-204` (Step 1 of the proof of Corollary 1.2,
(e.largedisks)).

For a reference limit point `Z₀`, `T ≥ T₁`, `0 < ε` with `γ_* + ε < 0`, and the grid of
`(2m + 1)²` disjoint disks `B̄(3√T j, √T)` inside `B̄(0, (6m + 1)√T)`: with probability at least
`1 - 2K T^a/(εT)`, at least half of the disks have mass `≥ T e^{(γ_* - ε)T}`, so

  `Z₀_{0,T}(B̄(0, (6m+1)√T) × ℝ²) ≥ ½ (2m+1)² T e^{(γ_* - ε)T}`.

The bound for one disk is `disk_bound` (Theorem C(e)); the count is Markov's inequality
(`prob_many_bad_le`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.LargeDisksProof

open Classical in
/-- **Step 1 of the proof of Corollary 1.2** (with disks of radius `√T`). -/
theorem many_disks (hC : TheoremC.Stmt) (η : Mollifier) :
    ∃ T₁ K a : ℝ, 1 ≤ T₁ ∧ 0 ≤ K ∧ 0 ≤ a ∧ a ≤ 1 / 2 ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
      IsRefLimitPoint η P Z₀ → ∀ (ε T : ℝ) (m : ℕ), 0 < ε →
      flowFreeEnergy P Z₀ 1 + ε < 0 → T₁ ≤ T →
      P {ω | ¬ ENNReal.ofReal (((2 * m + 1) ^ 2 : ℝ) / 2 *
          (T * Real.exp ((flowFreeEnergy P Z₀ 1 - ε) * T))) ≤
        Z₀ 0 T ω (Metric.closedBall (0 : Plane) ((6 * m + 1) * Real.sqrt T) ×ˢ Set.univ)} ≤
      ENNReal.ofReal (2 * (K * T ^ a / (ε * T))) := by
  obtain ⟨T₁, K, a, hT₁, hK, ha0, ha1, hdisk⟩ := disk_bound hC η
  refine ⟨T₁, K, a, hT₁, hK, ha0, ha1, fun Ω _ P _ Z₀ hZ₀ ε T m hε hneg hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hεT : 0 < ε * T := mul_pos hε hT0
  have hr : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  set γ := flowFreeEnergy P Z₀ 1 with hγ
  set S := gridIdx m with hS
  set f : ℤ × ℤ → Ω → ℝ := fun j ω => Real.log (ENNReal.ofReal T⁻¹ *
      Z₀ 0 T ω (Metric.closedBall (center (Real.sqrt T) j) (Real.sqrt T) ×ˢ Set.univ)).toReal -
      γ * T with hf
  set B : ℤ × ℤ → Set Ω := fun j => {ω | ENNReal.ofReal (ε * T) ≤ ‖f j ω‖ₑ} with hB
  have hfm (j : ℤ × ℤ) : Measurable (f j) :=
    ((((Measure.measurable_coe (measurableSet_closedBall.prod MeasurableSet.univ)).comp
      (hZ₀.1.measurable 0 T)).const_mul _).ennreal_toReal.log).sub_const _
  have hBm (j : ℤ × ℤ) : MeasurableSet (B j) :=
    measurableSet_le measurable_const (hfm j).enorm
  have hBp : ∀ j ∈ S, P (B j) ≤ ENNReal.ofReal (K * T ^ a / (ε * T)) :=
    fun j _ => markov_one hεT (hdisk Ω P Z₀ hZ₀ _ T hT)
  have hSne : S.Nonempty := gridIdx_nonempty m
  refine (measure_mono ?_).trans (prob_many_bad_le S hSne B hBm hBp)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  apply hω
  set G := S.filter fun j => ω ∉ B j with hG
  have hcard : (S.filter fun j => ω ∈ B j).card + G.card = S.card := by
    rw [hG]
    convert Finset.card_filter_add_card_filter_not (s := S) (fun j => ω ∈ B j) using 3
  have hlt' : 2 * (S.filter fun j => ω ∈ B j).card < S.card := by convert hlt using 4
  have hG2 : (S.card : ℝ) / 2 ≤ G.card := by
    have : S.card < 2 * G.card := by omega
    have : (S.card : ℝ) < 2 * G.card := by exact_mod_cast this
    linarith
  have hgood : ∀ j ∈ G, ENNReal.ofReal (T * Real.exp ((γ - ε) * T)) ≤
      Z₀ 0 T ω (Metric.closedBall (center (Real.sqrt T) j) (Real.sqrt T) ×ˢ Set.univ) := by
    intro j hj
    have hj' : ω ∉ B j := (Finset.mem_filter.1 hj).2
    simp only [hB, Set.mem_ofPred_eq, not_le] at hj'
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hεT] at hj'
    exact le_mass_of_abs_lt hT0 hneg hj'
  have hsum := sum_measure_le (Z₀ 0 T ω) hr (m := m) (G := G) (Finset.filter_subset _ S)
  calc ENNReal.ofReal (((2 * m + 1) ^ 2 : ℝ) / 2 * (T * Real.exp ((γ - ε) * T)))
      ≤ ENNReal.ofReal (G.card * (T * Real.exp ((γ - ε) * T))) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [hS, card_gridIdx] at hG2
        exact_mod_cast hG2
    _ = ∑ _j ∈ G, ENNReal.ofReal (T * Real.exp ((γ - ε) * T)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ∑ j ∈ G, Z₀ 0 T ω (Metric.closedBall (center (Real.sqrt T) j) (Real.sqrt T) ×ˢ
          Set.univ) := Finset.sum_le_sum hgood
    _ ≤ _ := hsum

end KPZ.SHF.LargeDisksProof
