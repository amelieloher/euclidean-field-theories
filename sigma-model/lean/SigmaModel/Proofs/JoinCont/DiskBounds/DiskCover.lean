module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! # Finite disk covers for the energy estimates in C1–C2, P2:L4158–4219. -/

public section

open MeasureTheory Metric Set
open scoped NNReal ENNReal

namespace SigmaModel.JoinContDiskBound

private theorem card_le_of_separated_in_disk {T : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {b : ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hT : (↑T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall x b)
    (hsep : IsSeparated r (↑T : Set (EuclideanSpace ℝ (Fin 2)))) :
    (T.card : ℝ) * ((r : ℝ) / 2) ^ 2 ≤ (b + (r : ℝ) / 2) ^ 2 := by
  let ρ : ℝ := (r : ℝ) / 2
  have hρ : 0 < ρ := half_pos (by exact_mod_cast hr)
  have hdisjoint : (↑T : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun z => ball z ρ) := by
    intro y hy z hz hyz
    have hdist : (r : ℝ) < dist y z := by
      have h := hsep hy hz hyz
      change (r : ℝ≥0∞) < edist y z at h
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
      exact lt_of_not_ge (fun hle => h.not_ge (ENNReal.ofReal_le_ofReal hle))
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    have h₁ := mem_ball.mp hw₁
    have h₂ := mem_ball.mp hw₂
    have htriangle := dist_triangle_left y z w
    dsimp [ρ] at h₁ h₂
    linarith
  have hsub : (⋃ z ∈ T, ball z ρ) ⊆ ball x (b + ρ) := by
    refine iUnion₂_subset fun z hz => ball_subset_ball' ?_
    have hz' := mem_closedBall.mp (hT hz)
    linarith
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisjoint (fun _ _ => measurableSet_ball)] at hvol
  have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hvol
  rw [ENNReal.toReal_sum (fun _ _ => measure_ball_lt_top.ne)] at hreal
  simp only [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (le_of_lt hρ), ENNReal.toReal_ofReal Real.pi_pos.le,
    Finset.sum_const, nsmul_eq_mul] at hreal
  have hle : (T.card : ℝ) * ρ ^ 2 ≤ (max (b + ρ) 0) ^ 2 := by
    apply le_of_mul_le_mul_right _ Real.pi_pos
    simpa [ENNReal.toReal_ofReal', mul_assoc] using hreal
  change (T.card : ℝ) * ρ ^ 2 ≤ (b + ρ) ^ 2
  refine hle.trans ?_
  by_cases hb : 0 ≤ b + ρ
  · rw [max_eq_left hb]
  · rw [max_eq_right (le_of_not_ge hb), zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

private theorem packingNumber_ne_top_of_subset_disk {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {b : ℝ} {r : ℝ≥0} (hr : 0 < r) (hS : S ⊆ closedBall x b) :
    packingNumber r S ≠ ⊤ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((b + (r : ℝ) / 2) / ((r : ℝ) / 2)) ^ 2)
  refine ne_top_of_le_ne_top (ENat.natCast_lt_top N).ne ?_
  simp only [packingNumber, iSup_le_iff]
  intro C hCS hC
  refine (lt_of_not_ge fun hlarge => ?_).le
  obtain ⟨U, hUC, hUcard⟩ := exists_subset_encard_eq hlarge
  have hU : U.Finite := finite_of_encard_eq_coe hUcard
  have hcard := card_le_of_separated_in_disk (T := hU.toFinset) hr
    (by simpa only [hU.coe_toFinset] using (hUC.trans (hCS.trans hS)))
    (by
      rw [hU.coe_toFinset]
      exact hC.mono hUC)
  have hsize : hU.toFinset.card = N := by
    exact_mod_cast hU.encard_eq_coe_toFinset_card.symm.trans hUcard
  rw [hsize, ← le_div_iff₀ (by positivity), ← div_pow] at hcard
  exact hN.not_ge hcard

/-- Any subset of a planar disk has an internal finite cover with a quadratic size bound. -/
theorem exists_disk_cover {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {b : ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hS : S ⊆ closedBall x b) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      (↑T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∧
      (S ⊆ ⋃ z ∈ T, closedBall z r) ∧
      (T.card : ℝ) ≤ ((b + (r : ℝ) / 2) / ((r : ℝ) / 2)) ^ 2 := by
  have hp := packingNumber_ne_top_of_subset_disk hr hS
  let C := maximalSeparatedSet r S
  have hC : C.Finite := encard_ne_top_iff.mp (by
    rw [show C = maximalSeparatedSet r S from rfl, encard_maximalSeparatedSet hp]
    exact hp)
  refine ⟨hC.toFinset, ?_, ?_, ?_⟩
  · simpa only [hC.coe_toFinset] using (maximalSeparatedSet_subset : C ⊆ S)
  · simpa only [← Finset.mem_coe, hC.coe_toFinset] using
      (isCover_maximalSeparatedSet hp).subset_iUnion_closedBall
  · rw [div_pow, le_div_iff₀ (by positivity)]
    apply card_le_of_separated_in_disk hr
    · simpa only [hC.coe_toFinset] using (maximalSeparatedSet_subset : C ⊆ S).trans hS
    · simpa only [hC.coe_toFinset] using (isSeparated_maximalSeparatedSet : IsSeparated r C)

end SigmaModel.JoinContDiskBound
