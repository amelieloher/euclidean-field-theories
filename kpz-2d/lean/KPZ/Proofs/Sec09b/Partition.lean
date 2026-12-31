module

public import KPZ.Statements.Sec09b.Partition
public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Sec09b.Partition.EndpointBounds
import KPZ.Proofs.Sec09b.Partition.ShortScale
import KPZ.Proofs.Sec09b.Partition.Refinement
import KPZ.Proofs.Sec09b.Partition.Dyadic
import KPZ.Proofs.Closed.SampledPathTails

/-!
# Lemma 9.19, displacement on a partition

The endpoint energy and height tails
follow from the weighted count. Dyadic refinement and the free-path moment
bound the maximum displacement on each segment.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Partition

/-- Lemma 9.19, using Proposition 9.17 and Corollary 9.18. -/
public theorem partitionDisplacement_of (h1 : SizeGrows.Stmt) (h2 : MeanAndHighValues.Stmt) :
    PartitionDisplacement.Stmt := by
  intro η Cw hCw
  obtain ⟨Ce, c, hCe, hc, hends⟩ := endpoint_bounds h1 h2 η hCw
  obtain ⟨B, hB, hshort⟩ := sampled_short_partition η hCw
  obtain ⟨δ, _, G, hδ, _, _, hG, hg⟩ := h1 η Cw hCw
  let p := δ / 2
  let ρ := (1 / 2 : ℝ) ^ p
  let D := 1 - ρ
  have hp : 0 < p := by dsimp [p]; positivity
  have hD : 0 < D := sub_pos.2 (Real.rpow_lt_one (by norm_num) (by norm_num) hp)
  let Cmax := 2 * (B + Ce * G / D ^ 2)
  let C := max Ce Cmax
  refine ⟨C, c, hc, ?_⟩
  intro Ω _ P _ ξ hξ d v hw S hS n hn
  let T : ℝ := n * S
  let μ := heightSampledLaw η d v P ξ T
  let A (s : ℝ) := twoEndedGrowthSize η d v P ξ s
  have hA (s : ℝ) : 1 ≤ A s := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hT : 0 < T := by
    have H : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [T]
    exact mul_pos H (by linarith)
  have hmajor (s : ℝ) (hs : 4 ≤ s) (hsS : s ≤ S) : A s ≤ G * A S * (s / S) ^ δ := by
    exact (le_max_left _ _).trans (hg Ω P ξ hξ d v hw s S (by linarith) hsS).2
  let U (s : ℝ) (m : ℕ) (q : Ω × Path) := partitionMaxima s m q.2
  let good (s : ℝ) (m : ℕ) := Integrable (U s m) μ
  let u (s : ℝ) (m : ℕ) := Real.sqrt (∫ q, U s m q ∂μ)
  let J := Real.sqrt (Ce * G * T * A S)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hbase (s : ℝ) (m : ℕ) (hs : 4 ≤ s) (hs₈ : s < 8) (hm : 1 ≤ m)
      (hmT : (m : ℝ) * s = T) : good s m ∧ u s m ≤ Real.sqrt (B * T) := by
    obtain ⟨hi, h⟩ := hshort hξ hw hs hs₈.le hm
    simp only [hmT] at hi h
    refine ⟨hi, Real.sqrt_le_sqrt ?_⟩
    convert h using 1
    rw [← hmT]
    ring
  have hstep (s : ℝ) (m : ℕ) (hs : 8 ≤ s) (hsS : s ≤ S) (hm : 1 ≤ m)
      (hmT : (m : ℝ) * s = T) (hi : good (s / 2) (2 * m)) :
      good s m ∧ u s m ≤ u (s / 2) (2 * m) + J * (s / 2 / S) ^ p := by
    let h := s / 2
    have hh : 4 ≤ h := by dsimp [h]; linarith
    have hhS : h ≤ S := by dsimp [h]; linarith
    have hh₀ : 0 ≤ h := by linarith
    have hm' : 1 ≤ 2 * m := by omega
    have ht' : (↑(2 * m) : ℝ) * h = T := by dsimp [h]; push_cast; linarith only [hmT]
    have hinc (j : Fin (2 * m)) : Integrable (fun q => segmentIncr h j.val q ^ 2) μ := by
      have hh' : 2 ≤ h := by linarith
      have H := (segmentIncr_memLp (η := η) sampledPathTails hw.d_pos hw.v_pos hξ hh' hm' j).integrable_sq
      simpa only [ht'] using H
    obtain ⟨hf, hu⟩ := partitionMaxima_refinement μ hh₀ m hi hinc
    have he : 2 * h = s := by dsimp [h]; ring
    rw [he] at hf hu
    refine ⟨hf, hu.trans (add_le_add_right ?_ _)⟩
    have hE := (hends hξ hw hh hm').1
    simp only [ht'] at hE
    have he' : Ce * (↑(2 * m) : ℝ) * h = Ce * T :=
      (mul_assoc _ _ _).trans (congrArg (fun x : ℝ => Ce * x) ht')
    rw [he'] at hE
    change Real.sqrt (∑ j : Fin (2 * m), ∫ q, segmentIncr h j.val q ^ 2 ∂μ) ≤ J * (h / S) ^ p
    have hTA : 0 ≤ Ce * T := by positivity
    refine Real.sqrt_le_sqrt (hE.trans (mul_le_mul_of_nonneg_left (hmajor h hh hhS) hTA)) |>.trans_eq ?_
    rw [show Ce * T * (G * A S * (h / S) ^ δ) = Ce * G * T * A S * (h / S) ^ δ by ring]
    have hp' : Real.sqrt ((h / S) ^ δ) = (h / S) ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      dsimp [p]
      ring
    rw [Real.sqrt_mul (by have := hA S; positivity), hp']
  obtain ⟨hi, hu⟩ := dyadic_partition_bound hS hp hJ u good hbase hstep S n hS le_rfl hn rfl
  have hS₀ : 0 < S := by linarith
  simp only [div_self hS₀.ne', Real.one_rpow, mul_one] at hu
  have hU : 0 ≤ ∫ q, U S n q ∂μ := integral_nonneg fun _ => partitionMaxima_nonneg _ _ _
  have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  change u S n ^ 2 ≤ (Real.sqrt (B * T) + J / D) ^ 2 at hSq
  have hBsq := Real.sq_sqrt (mul_nonneg hB.le hT.le)
  have hJsq : J ^ 2 = Ce * G * T * A S := by dsimp [J]; exact Real.sq_sqrt (by have := hA S; positivity)
  have hmax : (∫ q, U S n q ∂μ) ≤ Cmax * T * A S := by
    have hYoung : (Real.sqrt (B * T) + J / D) ^ 2 ≤
        2 * (Real.sqrt (B * T) ^ 2 + (J / D) ^ 2) := by
      nlinarith only [sq_nonneg (Real.sqrt (B * T) - J / D)]
    dsimp only [u] at hSq
    rw [Real.sq_sqrt hU] at hSq
    refine hSq.trans (hYoung.trans ?_)
    rw [hBsq, div_pow, hJsq]
    have hbt : B * T ≤ B * T * A S := le_mul_of_one_le_right (by positivity) (hA S)
    dsimp only [Cmax]
    rw [show 2 * (B + Ce * G / D ^ 2) * T * A S =
        2 * (B * T * A S + Ce * G * T * A S / D ^ 2) by ring]
    linarith only [hbt]
  constructor
  · have hm (j : ℕ) : Measurable (fun q : Ω × Path => ENNReal.ofReal
        (maxDisplacement (j * S) ((j + 1) * S) q.2 ^ 2)) :=
      (((continuous_maxDisplacement _ _).measurable.comp measurable_snd).pow_const 2).ennreal_ofReal
    simp_rw [← ofReal_maxDisplacement_sq]
    change (∑ j ∈ Finset.range n, ∫⁻ q, ENNReal.ofReal
      (maxDisplacement (j * S) ((j + 1) * S) q.2 ^ 2) ∂μ) ≤ _
    rw [← lintegral_finsetSum _ (fun j _ => hm j)]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    change (∫⁻ q, ENNReal.ofReal (U S n q) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ =>
      partitionMaxima_nonneg _ _ _)]
    apply ENNReal.ofReal_le_ofReal (hmax.trans ?_)
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right Ce Cmax)
      hT.le) (zero_le_one.trans (hA S))
    convert H using 1
    dsimp [T, A]
    ring
  · intro z hz
    rw [← Fin.sum_univ_eq_sum_range]
    refine ((hends hξ hw hS hn).2 z hz).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left Ce Cmax)
      (Real.exp_pos _).le) (Nat.cast_nonneg n)

end KPZ
