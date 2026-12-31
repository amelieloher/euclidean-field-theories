module

public import Phi44.Proofs.Foundations.GPPS.Support.ComplementLaw
import Phi44.Proofs.Foundations.GPPS.Support.ScaledPartitionMass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The complement size, effective mass and normalization

Removing a component of size at most `C √N` leaves a block whose size
tends uniformly to infinity. Its effective mass is in a compact interval,
and the scaled moment bounds give a positive lower bound for the ratio
`Q_{S,N}` of GPPS equation (4.1).
-/

open Filter
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem complement_size_eventually (C : ℝ) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin N), (A.card : ℝ) ≤ C * Real.sqrt N →
      M ≤ Fintype.card (Fin N) - A.card := by
  have hs : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop (2 * C), eventually_ge_atTop (2 * M)]
    with N hN hM A hA
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 : (2 : ℝ) * (A.card : ℝ) ≤ N := by
    calc
      _ ≤ (2 * C) * Real.sqrt N := by linarith only [hA]
      _ ≤ (Real.sqrt N) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _)
      _ = _ := by rw [← pow_two, Real.sq_sqrt hn]
  have hcard : 2 * A.card ≤ N := by exact_mod_cast h2
  rw [Fintype.card_fin]
  omega

public theorem complementMass_mem_Icc {g lam C : ℝ} (hg : 0 < g) {N : ℕ}
    (hN : 0 < N) (A : Finset (Fin N)) (hA : (A.card : ℝ) ≤ C * Real.sqrt N) :
    let B := (3 * g) ^ (1 / 2 : ℝ) * C + |8 + lam|
    restrictedMass g lam N (Fintype.card (Fin N) - A.card) ∈ Set.Icc (-8 - B) (-8 + B) := by
  dsimp only
  rw [Fintype.card_fin]
  have hc : A.card ≤ N := by simpa only [Fintype.card_fin] using A.card_le_univ
  have hdel : (N : ℝ) - ((N - A.card : ℕ) : ℝ) ≤ C * Real.sqrt N := by
    rw [Nat.cast_sub hc, sub_sub_cancel]
    exact hA
  have habs := abs_le.mp (abs_restrictedMass_add_eight_le hg lam C
    (Nat.sub_le N A.card) hN hdel)
  exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩

private theorem scale_ratio_algebra {z z' p r w d : ℝ≥0∞}
    (hd0 : d ≠ 0) (hdT : d ≠ ⊤)
    {a b c : ℝ≥0} (hc : 0 < c) (k : ℕ)
    (hp : (a : ℝ≥0∞) * z ≤ d ^ 2 * p)
    (hr : (b : ℝ≥0∞) * z' ≤ d ^ k * r)
    (hw : d ^ (k + 2) * w ≤ (c : ℝ≥0∞) * z) :
    ((a * b / c : ℝ≥0) : ℝ≥0∞) * (w * z') ≤ p * r := by
  have hpow0 : d ^ (k + 2) ≠ 0 := pow_ne_zero _ hd0
  have hpowT : d ^ (k + 2) ≠ ⊤ := ENNReal.pow_ne_top hdT
  have hcoef : ((a * b / c : ℝ≥0) : ℝ≥0∞) * ((c : ℝ≥0∞) * z) =
      (a : ℝ≥0∞) * ((b : ℝ≥0∞) * z) := by
    rw [← mul_assoc, ← ENNReal.coe_mul, div_mul_cancel₀ _ hc.ne', ENNReal.coe_mul, mul_assoc]
  apply (ENNReal.mul_le_mul_iff_right hpow0 hpowT).mp
  calc
    d ^ (k + 2) * ((↑(a * b / c) : ℝ≥0∞) * (w * z')) =
        (↑(a * b / c) : ℝ≥0∞) * ((d ^ (k + 2) * w) * z') := by ac_rfl
    _ ≤ (↑(a * b / c) : ℝ≥0∞) * (((c : ℝ≥0∞) * z) * z') :=
      mul_le_mul_right (mul_le_mul_left hw _) _
    _ = ((a : ℝ≥0∞) * z) * ((b : ℝ≥0∞) * z') := by rw [← mul_assoc, hcoef]; ac_rfl
    _ ≤ (d ^ 2 * p) * (d ^ k * r) := mul_le_mul' hp hr
    _ = d ^ (k + 2) * (p * r) := by rw [pow_add]; ac_rfl

/-- Cross-multiplied uniform lower bound for the ratio of the two-source
moment and the remaining-source moment to the full-source moment. -/
public theorem complement_ratio_lower (hMom : GPPSBlockMoments.Stmt)
    {g lam C : ℝ} (hg : 0 < g) (hC : 0 < C) {k : ℕ} (hk : Even k) :
    ∃ b : ℝ≥0, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (A S P : Finset (Fin N)), (A.card : ℝ) ≤ C * Real.sqrt N →
        S.card = k + 2 → P.card = 2 → (S \ A).card = k →
        let m := Fintype.card (Fin N) - A.card
        let l := restrictedMass g lam N m
        (b : ℝ≥0∞) * (blockMass g lam N S * blockMass g l m ∅) ≤
          blockMass g lam N P * blockMass g l m (complementMarkSet A S) := by
  let B := (3 * g) ^ (1 / 2 : ℝ) * C + |8 + lam|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨a, _, ha, _, hP⟩ := scaled_partition_bounds (lam := lam) hMom hg (k := 2) ⟨1, rfl⟩
  obtain ⟨_, c, _, hc, hS⟩ := scaled_partition_bounds (lam := lam) hMom hg
    (k := k + 2) (hk.add ⟨1, rfl⟩)
  obtain ⟨b, hb, hR⟩ := scaled_partition_lower_compact hMom hg
    (show -8 - B ≤ -8 + B by linarith) hk
  obtain ⟨M, hM⟩ := eventually_atTop.mp hR
  refine ⟨a * b / c, by positivity, ?_⟩
  filter_upwards [hP, hS, complement_size_eventually C (max M 1),
    eventually_gt_atTop 0] with N hP hS hSize hN A S P hA hSc hPc hRc
  let m := Fintype.card (Fin N) - A.card
  let l := restrictedMass g lam N m
  have hm : max M 1 ≤ m := hSize A hA
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hm)
  have hcard : (complementMarkSet A S).card = k := (complementMarkSet_card A S).trans hRc
  have hL : l ∈ Set.Icc (-8 - B) (-8 + B) := complementMass_mem_Icc hg hN A hA
  have hmN : m ≤ N := by dsimp [m]; rw [Fintype.card_fin]; exact Nat.sub_le _ _
  have hlow := hM m ((le_max_left M 1).trans hm) (complementMarkSet A S) hcard l hL
  exact scale_ratio_algebra (markScale_pos hg hN).ne' (markScale_ne_top g N)
    hc k (hP P hPc).1
    (hlow.trans (mul_le_mul_left (pow_le_pow_left' (markScale_mono hg hm0 hmN) k) _)) (hS S hSc).2

end Phi44.Proofs.GPPSSupport
