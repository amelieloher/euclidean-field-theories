module

public import KPZ.Proofs.Sec06.Expansion.FiniteTails
public import KPZ.Proofs.Sec06.Expansion.PlaneLimit
import KPZ.Proofs.Sec06.Expansion.GaussianMoment
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec05.ContactSquare.Separation
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Measure.Continuity

/-! Gaussian tails and moments after passage to the plane (Step 5 of the proof of Theorem 6.4). -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Expansion

open Foundations

private theorem torusNorm_top_eq (x : Plane) : torusNorm ⊤ x = ‖x‖ := by
  rw [torusNorm,lattice_top,Metric.infDist_singleton,dist_zero_right]

private theorem diagonalPeriod_real_eventually_ge (c : ℝ) :
    ∀ᶠ N in atTop, c ≤ (diagonalPeriod N).toReal := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop c)
  exact eventually_atTop.2 ⟨M,fun N hN => by
    rw [diagonalPeriod,ENNReal.toReal_ofReal (by positivity)]
    exact hM (N+3) (by omega)⟩

/-- A fixed Gaussian tail bound survives simultaneous variation convergence
and removal of the period. -/
public theorem planeExit_of_diagonal {n : ℕ} (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
    (hP : Tendsto (fun N => weightedVariation 1 (P N-B)) atTop (𝓝 0)) {R : ℝ} {M : ℝ≥0∞}
    (hM : ∀ N, (P N).totalVariation (torusExit (diagonalPeriod N) n R) ≤ M) :
    B.totalVariation (torusExit ⊤ n R) ≤ M := by
  let S (j : ℕ) := torusExit ⊤ n R ∩ {X : Fin n → Plane | ∀ i, ‖X i‖ ≤ (j:ℝ)}
  have hS : Monotone S := fun j k hjk X hX =>
    ⟨hX.1,fun i => (hX.2 i).trans (Nat.cast_le.mpr hjk)⟩
  have he : (⋃ j, S j) = torusExit ⊤ n R := by
    ext X
    constructor
    · exact fun h => (mem_iUnion.mp h).choose_spec.1
    · intro h
      let j : ℕ := ∑ i : Fin n, ⌈‖X i‖⌉₊
      exact mem_iUnion.mpr ⟨j,h,fun i => (Nat.le_ceil _).trans (Nat.cast_le.mpr
        (Finset.single_le_sum (f := fun i : Fin n => ⌈‖X i‖⌉₊) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)))⟩
  rw [← he,hS.directed_le.measure_iUnion]
  refine iSup_le fun j => ?_
  have hsub : ∀ᶠ N in atTop, S j ⊆ torusExit (diagonalPeriod N) n R := by
    filter_upwards [diagonalPeriod_real_eventually_ge (2*j)] with N hN X hX
    obtain ⟨i,hi⟩ := mem_iUnion.mp hX.1
    refine mem_iUnion.mpr ⟨i,?_⟩
    change R < torusNorm (diagonalPeriod N) (X i)
    rw [ContactSquare.torusNorm_eq_norm_of_short
      ((mul_le_mul_of_nonneg_left (hX.2 i) (by norm_num)).trans hN)]
    simpa only [mem_ofPred_eq,torusNorm_top_eq] using hi
  have hle : ∀ᶠ N in atTop, B.totalVariation (S j) ≤ M + weightedVariation 1 (P N-B) := by
    filter_upwards [hsub] with N hN
    have hh : B = P N + (B-P N) := by abel
    calc
      B.totalVariation (S j) ≤ (P N).totalVariation (S j)+(B-P N).totalVariation (S j) := by
        conv_lhs => rw [hh]
        rw [SignedMeasure.totalVariation_eq_variation,SignedMeasure.totalVariation_eq_variation,
          SignedMeasure.totalVariation_eq_variation,← Measure.add_apply]
        exact VectorMeasure.variation_add_le _
      _ ≤ _ := by
        apply add_le_add ((measure_mono hN).trans (hM N))
        refine (measure_mono (subset_univ (S j))).trans_eq ?_
        rw [← neg_sub,← neg_one_smul ℝ (P N-B),← ordinaryVariation_mass,weightedVariation_smul,
          abs_neg,abs_one,ENNReal.ofReal_one,one_mul]
  have hl := ge_of_tendsto (tendsto_const_nhds.add hP) hle
  rwa [add_zero] at hl

private theorem torusRadius_measurable (l : ℝ≥0∞) (n : ℕ) :
    Measurable (fun X : Fin n → Plane => ⨆ i, torusNorm l (X i)) :=
  Measurable.iSup fun i => (Metric.continuous_infDist_pt (lattice l)).measurable.comp
    (measurable_pi_apply i)

private theorem torusRadius_nonneg (l : ℝ≥0∞) {n : ℕ} (X : Fin n → Plane) :
    0 ≤ ⨆ i, torusNorm l (X i) := by
  exact Real.iSup_nonneg fun _ => Metric.infDist_nonneg

private theorem torusRadius_tail (l : ℝ≥0∞) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    {X : Fin n → Plane | R < ⨆ i, torusNorm l (X i)} = torusExit l n R := by
  ext X
  by_cases hn : n = 0
  · subst n
    simp [torusExit,not_lt.mpr hR]
  · have : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
    simpa only [torusExit,mem_iUnion,mem_ofPred_eq] using
      (lt_ciSup_iff (finite_range (fun i => torusNorm l (X i))).bddAbove :
        R < (⨆ i, torusNorm l (X i)) ↔ ∃ i, R < torusNorm l (X i))

/-- Uniform variation and Gaussian tail bounds give the required observation moment. -/
public theorem observationMoment_of_exit {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℝ≥0∞) (n : ℕ) (A : PositionMeasures n),
      weightedVariation 1 A ≤ ENNReal.ofReal M →
      (∀ R : ℝ, 0 ≤ R → A.totalVariation (torusExit l n R) ≤
        ENNReal.ofReal (M * Real.exp (-γ*R^2))) →
      ∫⁻ X, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm l (X i))^2/C)) ∂A.totalVariation ≤
        ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := gaussianMoment_of_tail hM hγ
  refine ⟨C,hC,fun l n A hmass htail => ?_⟩
  exact h A.totalVariation _ (torusRadius_measurable l n) (torusRadius_nonneg l)
    (ordinaryVariation_mass A ▸ hmass) (fun R hR => torusRadius_tail l n hR ▸ htail R hR)

end KPZ.Expansion
