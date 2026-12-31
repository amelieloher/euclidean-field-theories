module

public import Phi44.Proofs.Foundations.GPPS.Support.TotalMultiplicity
import Phi44.Proofs.Foundations.GPPS.Support.NeighborMoments
import Phi44.Proofs.Foundations.GPPS.Support.Moments
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Phi44.Proofs.Foundations.GPPS.Support.Scale
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The complete-block bound on expected total multiplicity -/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem toReal_marks_pos (hMom : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {k : ℕ} (hk : Even k) :
    ∀ᶠ N in atTop, 0 < (blockMass g lam N (blockMarks N 0 k)).toReal := by
  obtain ⟨a, _, ha, _, hh⟩ := scaledMass_bounds (lam := lam) hMom hg hk
  filter_upwards [hh] with N hN
  by_contra hp
  have he : (blockMass g lam N (blockMarks N 0 k)).toReal = 0 :=
    le_antisymm (le_of_not_gt hp) ENNReal.toReal_nonneg
  have h := hN.1
  simp only [ENNReal.toReal_div, he, zero_div, mul_zero] at h
  exact ha.not_ge h

private theorem fewerMarks_bounded (hMom : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {k : ℕ} (hk : Even k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      (blockMass g lam N (blockMarks N 0 (k - 2)) /
        blockMass g lam N (blockMarks N 0 k)).toReal ≤ B * Real.sqrt N := by
  obtain ⟨j, hj⟩ := hk
  by_cases hj0 : j = 0
  · have hk0 : k = 0 := by omega
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [toReal_marks_pos (lam := lam) hMom hg (k := 0) ⟨0, rfl⟩,
      eventually_ge_atTop 1] with N hN h1
    have hz := ne_of_gt hN
    rw [hk0, Nat.zero_sub, ENNReal.toReal_div, div_self hz, one_mul]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast h1)
  have he : k - 2 + 2 = k := by omega
  have hk' : Even (k - 2) := ⟨j - 1, by omega⟩
  let L := singleMoment g lam k / (((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2 *
    singleMoment g lam (k - 2))
  have hL : 0 < L := div_pos (evenMoment_pos hMom hg ⟨j, hj⟩)
    (mul_pos (pow_pos (Real.rpow_pos_of_pos (by positivity) _) _) (evenMoment_pos hMom hg hk'))
  have hlim := twoMoreMarksRatio (lam := lam) hMom hg hk'
  rw [he] at hlim
  refine ⟨(L / 2)⁻¹, inv_pos.mpr (by positivity), ?_⟩
  filter_upwards [hlim.eventually (Ioi_mem_nhds (half_lt_self hL)),
    toReal_marks_pos (lam := lam) hMom hg hk', toReal_marks_pos (lam := lam) hMom hg ⟨j, hj⟩]
    with N hbound hsmall hbig
  rw [ENNReal.toReal_div] at hbound ⊢
  apply (div_le_iff₀ hbig).mpr
  rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < L / 2)]
  have hh := (lt_div_iff₀ hsmall).mp (show L / 2 < (Real.sqrt N *
      (blockMass g lam N (blockMarks N 0 k)).toReal) /
      (blockMass g lam N (blockMarks N 0 (k - 2))).toReal by
    rwa [mul_div_assoc])
  simpa only [mul_comm] using hh.le

/-- At fixed mass and fixed even source multiplicity the mean number
of traversals is of order at most the square root of the block size. -/
public theorem multiplicityMass_sqrt_le (hMom : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {k : ℕ} (hk : Even k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset (Fin N), S.card = k →
      multiplicityMass g lam N S ≤ ENNReal.ofReal (C * Real.sqrt N) * blockMass g lam N S := by
  let L := singleMoment g lam (k + 2) / (((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2 *
    singleMoment g lam k)
  let A := max L 0 + 1
  have hA : 0 < A := by dsimp [A]; linarith [le_max_right L 0]
  have hLA : L < A := by dsimp [A]; linarith [le_max_left L 0]
  obtain ⟨B, hB, hBnd⟩ := fewerMarks_bounded (lam := lam) hMom hg hk
  let C := 2 * (A + 2 * (k : ℝ) + (k : ℝ) ^ 2 * B)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBnd, (twoMoreMarksRatio (lam := lam) hMom hg hk).eventually
      (Iio_mem_nhds hLA), (exchange_scale g lam).eventually (Iio_mem_nhds one_lt_two),
      (hMom g hg lam k).2.2.1, (hMom g hg lam (k + 2)).2.2.1,
      (hMom g hg lam (k - 2)).2.2.1, toReal_marks_pos (lam := lam) hMom hg hk,
      eventually_ge_atTop 1] with N hminus hplus hd hNk hNplus hNminus hpos hN S hS
  have hW : blockMass g lam N S = blockMass g lam N (blockMarks N 0 k) := by
    rw [blockMass_eq_marks_card, hS]
  let W := blockMass g lam N (blockMarks N 0 k)
  let Wp := blockMass g lam N (blockMarks N 0 (k + 2))
  let Wm := blockMass g lam N (blockMarks N 0 (k - 2))
  let d := (Real.toNNReal (blockExchange g lam N) : ℝ≥0∞)
  let rhs := d * ((N : ℝ≥0∞) * N * Wp + ((k : ℝ≥0∞) * N + (N : ℝ≥0∞) * k) * W +
    (k : ℝ≥0∞) * k * Wm)
  have hp0 : (N : ℝ≥0∞) * N * Wp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hNplus.2.2.2.2.ne
  have hk0 : (k : ℝ≥0∞) * N + (N : ℝ≥0∞) * k ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (by simp), ENNReal.mul_ne_top (by simp) (by simp)⟩
  have hw0 : ((k : ℝ≥0∞) * N + (N : ℝ≥0∞) * k) * W ≠ ⊤ :=
    ENNReal.mul_ne_top hk0 hNk.2.2.2.2.ne
  have hm0 : (k : ℝ≥0∞) * k * Wm ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hNminus.2.2.2.2.ne
  have hsum0 := ENNReal.add_ne_top.mpr ⟨hp0, hw0⟩
  have hrhs : rhs ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hsum0, hm0⟩)
  have hdreal : d.toReal = blockExchange g lam N := by
    simp [d, Real.coe_toNNReal _ hNk.2.1.le]
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  have hs1 : 1 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by exact_mod_cast hN)
  have htermP : Real.sqrt N * Wp.toReal ≤ A * W.toReal := by
    apply (div_le_iff₀ hpos).mp
    rw [mul_div_assoc]
    simpa only [ENNReal.toReal_div] using (show Real.sqrt N * (Wp / W).toReal < A from hplus).le
  have htermM : Wm.toReal ≤ B * Real.sqrt N * W.toReal := by
    apply (div_le_iff₀ hpos).mp
    simpa only [ENNReal.toReal_div] using hminus
  have hwrhs : rhs ≤ ENNReal.ofReal (C * Real.sqrt N) * W := by
    apply (ENNReal.toReal_le_toReal hrhs
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNk.2.2.2.2.ne)).mp
    have hinner : ((N : ℝ≥0∞) * N * Wp + ((k : ℝ≥0∞) * N + (N : ℝ≥0∞) * k) * W +
        (k : ℝ≥0∞) * k * Wm).toReal =
        (N : ℝ) * N * Wp.toReal + ((k : ℝ) * N + (N : ℝ) * k) * W.toReal +
        (k : ℝ) * k * Wm.toReal := by
      rw [ENNReal.toReal_add hsum0 hm0, ENNReal.toReal_add hp0 hw0]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp))
        (ENNReal.mul_ne_top (by simp) (by simp))]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    change (d * _).toReal ≤ _
    rw [ENNReal.toReal_mul, hinner]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hdreal]
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsum : (N : ℝ) * N * Wp.toReal + ((k : ℝ) * N + (N : ℝ) * k) * W.toReal +
        (k : ℝ) * k * Wm.toReal ≤
        (N : ℝ) * (Real.sqrt N * (A + 2 * (k : ℝ) + (k : ℝ) ^ 2 * B) * W.toReal) := by
      calc
        _ = (N : ℝ) * Real.sqrt N * (Real.sqrt N * Wp.toReal) +
            (N : ℝ) * (2 * (k : ℝ)) * W.toReal + (k : ℝ) ^ 2 * Wm.toReal := by
          have ht : (N : ℝ) * Real.sqrt N * (Real.sqrt N * Wp.toReal) =
              (N : ℝ) * N * Wp.toReal := by
            rw [show (N : ℝ) * Real.sqrt N * (Real.sqrt N * Wp.toReal) =
              (N : ℝ) * ((Real.sqrt N) ^ 2) * Wp.toReal by ring, Real.sq_sqrt hNr.le]
          rw [ht]
          ring
        _ ≤ (N : ℝ) * Real.sqrt N * (A * W.toReal) +
            (N : ℝ) * (2 * (k : ℝ) * Real.sqrt N) * W.toReal +
            (N : ℝ) * ((k : ℝ) ^ 2 * (B * Real.sqrt N * W.toReal)) := by
          apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left htermP (by positivity)) _) _
          · apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
            apply mul_le_mul_of_nonneg_left _ hNr.le
            exact le_mul_of_one_le_right (by positivity) hs1
          · exact (mul_le_mul_of_nonneg_left htermM (by positivity)).trans
              (le_mul_of_one_le_left (by positivity) hn1)
        _ = _ := by ring
    calc
      _ ≤ blockExchange g lam N * (N : ℝ) *
          (Real.sqrt N * (A + 2 * (k : ℝ) + (k : ℝ) ^ 2 * B) * W.toReal) := by
        rw [mul_assoc (blockExchange g lam N)]
        exact mul_le_mul_of_nonneg_left hsum hNk.2.1.le
      _ ≤ 2 * (Real.sqrt N * (A + 2 * (k : ℝ) + (k : ℝ) ^ 2 * B) * W.toReal) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_comm]
        exact (show (N : ℝ) * blockExchange g lam N < 2 from hd).le
      _ = _ := by dsimp [C]; ring
  rw [hW]
  exact (by simpa only [hS, hW] using multiplicityMass_le g lam N S :
    multiplicityMass g lam N S ≤ rhs).trans hwrhs

end Phi44.Proofs.GPPSSupport
