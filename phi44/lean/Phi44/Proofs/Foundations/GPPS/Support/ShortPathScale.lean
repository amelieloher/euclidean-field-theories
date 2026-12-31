module

public import Phi44.Proofs.Foundations.GPPS.Support.PathCounting
import Phi44.Proofs.Foundations.GPPS.Support.Scale
import Phi44.Proofs.Foundations.GPPS.Support.Moments
import Phi44.Proofs.Foundations.GPPS.Support.ScaledPartitionMass
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The short-path bound in GPPS Lemma 4.7

On lengths at most the square root of the block size, the factors
`(N d_N)^m` are uniformly bounded. This includes negative quadratic
coefficients, for which the factors can exceed one.
-/

open Filter
open scoped ENNReal NNReal Topology symmDiff

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem scale_sq {g : ℝ} (hg : 0 < g) {N : ℕ} (hN : 0 < N) :
    markScale g N ^ 2 = ENNReal.ofReal
      (((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2 * Real.sqrt N) := by
  have hp : (spinScale g N * (N : ℝ)) ^ 2 =
      ((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2 * Real.sqrt N := by
    rw [spinScale_mul_eq N hN, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N),
      Real.sqrt_eq_rpow]
    norm_num
  have hn : 0 ≤ spinScale g N * (N : ℝ) := by
    exact (ENNReal.ofReal_pos.mp (markScale_pos hg hN)).le
  rw [markScale, ← ENNReal.ofReal_pow hn, hp]

private theorem exchange_pow_le {g lam : ℝ} (hg : 0 < g) {N : ℕ} (hN : 0 < N)
    (hd : 0 < blockExchange g lam N) {m : ℕ} (hm : (m : ℝ) ≤ Real.sqrt N) :
    ((N : ℝ≥0∞) * (Real.toNNReal (blockExchange g lam N) : ℝ≥0∞)) ^ m ≤
      ENNReal.ofReal (Real.exp (|8 + lam| / (3 * g) ^ (1 / 2 : ℝ))) := by
  let c := (3 * g) ^ (1 / 2 : ℝ)
  let A := |8 + lam| / c
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have hA : 0 ≤ A := div_nonneg (abs_nonneg _) hc.le
  have he : (N : ℝ) * blockExchange g lam N ≤ Real.exp (A / Real.sqrt N) := by
    unfold blockExchange
    rw [mul_div_cancel₀ _ hn.ne']
    calc
      _ ≤ 1 + A / Real.sqrt N := by
        dsimp only [A]
        rw [div_div, sub_eq_add_neg, ← neg_div]
        apply add_le_add_right
        exact div_le_div_of_nonneg_right (neg_le_abs _) (mul_pos hc hs).le
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (A / Real.sqrt N)
  have he' : ((N : ℝ) * blockExchange g lam N) ^ m ≤ Real.exp A := by
    calc
      _ ≤ Real.exp (A / Real.sqrt N) ^ m :=
        pow_le_pow_left₀ (mul_nonneg hn.le hd.le) he m
      _ = Real.exp ((m : ℝ) * (A / Real.sqrt N)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ Real.sqrt N * (A / Real.sqrt N) :=
            mul_le_mul_of_nonneg_right hm (div_nonneg hA hs.le)
          _ = A := by field_simp
  have hz : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
  rw [hz, ← show ENNReal.ofReal (blockExchange g lam N) =
    (↑(Real.toNNReal (blockExchange g lam N)) : ℝ≥0∞) from rfl,
    ← ENNReal.ofReal_mul hn.le, ← ENNReal.ofReal_pow (mul_nonneg hn.le hd.le)]
  exact ENNReal.ofReal_le_ofReal he'

public theorem short_path_scaled (hMom : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (S : Finset (Fin N)), S.card = 2 * k + 2 →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ L : ℕ, (L : ℝ) ≤ Real.sqrt N →
        (by classical exact (∑' n : Current (Fin N), if hasShortPath n x y L then
          isingWeight Finset.univ S (blockCoupling g lam N) n else 0) ≤
          ENNReal.ofReal (B * L / Real.sqrt N) * blockMass g lam N S) := by
  classical
  have hk : Even (2 * k) := ⟨k, by omega⟩
  obtain ⟨a, _, ha, _, hA⟩ := scaled_partition_bounds (lam := lam) hMom hg (hk.add ⟨1, rfl⟩)
  obtain ⟨_, b, _, hb, hB⟩ := scaled_partition_bounds (lam := lam) hMom hg hk
  let A := |8 + lam| / (3 * g) ^ (1 / 2 : ℝ)
  let c := ((3 * g) ^ (-(1 / 4) : ℝ)) ^ 2
  let B := 2 * Real.exp A * c * b / a
  have hc : 0 < c := by dsimp [c]; positivity
  have hBpos : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hBpos, ?_⟩
  filter_upwards [hA, hB, (hMom g hg lam 0).2.2.1, eventually_gt_atTop 0,
    (exchange_scale g lam).eventually (Iio_mem_nhds one_lt_two)] with
    N hA hB hMomN hN hdN S hS x hx y hy hxy L hL
  let : DecidableEq (Fin N) := Classical.decEq _
  let R := S ∆ ({x, y} : Finset (Fin N))
  let D := markScale g N
  let W := blockMass g lam N S
  let U := blockMass g lam N R
  let d := (Real.toNNReal (blockExchange g lam N) : ℝ≥0∞)
  have hR : R.card = 2 * k := by
    have hsub : ({x, y} : Finset (Fin N)) ⊆ S := by
      intro z hz
      rcases (Finset.mem_insert.mp hz) with rfl | hz
      · exact hx
      · obtain rfl := Finset.mem_singleton.mp hz
        exact hy
    have he : R = S \ {x, y} := by
      ext z
      simp only [R, Finset.mem_symmDiff, Finset.mem_sdiff]
      exact ⟨fun h => h.elim id fun hz => (hz.2 (hsub hz.1)).elim, Or.inl⟩
    rw [he, Finset.card_sdiff_of_subset hsub, Finset.card_pair hxy, hS]
    omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn
  have hpart : U ≤ ENNReal.ofReal (c * (b : ℝ) / a * Real.sqrt N) * W := by
    have hUpper := (hB R hR).2
    have hLower := (hA S hS).1
    have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha.ne'
    have hD0 := (markScale_pos hg hN).ne'
    have hDT := markScale_ne_top g N
    apply (ENNReal.mul_le_mul_iff_right (mul_ne_zero ha0 (pow_ne_zero _ hD0))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top hDT))).mp
    change ((a : ℝ≥0∞) * D ^ (2 * k)) * U ≤ _
    have hh := (mul_le_mul_right hUpper (a : ℝ≥0∞)).trans
      ((le_of_eq (mul_left_comm _ _ _)).trans (mul_le_mul_right hLower (b : ℝ≥0∞)))
    change (↑a : ℝ≥0∞) * (D ^ (2 * k) * U) ≤ (b : ℝ≥0∞) * (D ^ (2 * k + 2) * W) at hh
    rw [pow_add] at hh
    refine (le_of_eq (mul_assoc _ _ _)).trans (hh.trans_eq ?_)
    have hcoef : ENNReal.ofReal (c * (b : ℝ) / a * Real.sqrt N) * (a : ℝ≥0∞) =
        (b : ℝ≥0∞) * D ^ 2 := by
      rw [← (ENNReal.ofReal_coe_nnreal (p := a)), ← ENNReal.ofReal_mul (by positivity), scale_sq hg hN,
        ← (ENNReal.ofReal_coe_nnreal (p := b)), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [c]
      field_simp
    calc
      _ = (ENNReal.ofReal (c * (b : ℝ) / a * Real.sqrt N) * (a : ℝ≥0∞)) *
          (D ^ (2 * k) * W) := by rw [hcoef]; ac_rfl
      _ = _ := by ac_rfl
  have hscale : (∑ m ∈ Finset.range L, (N : ℝ≥0∞) ^ m * d ^ (m + 1)) ≤
      ENNReal.ofReal (2 * Real.exp A * L / N) := by
    have hdc : d ≤ ENNReal.ofReal (2 / N) := by
      apply ENNReal.ofReal_le_ofReal
      exact (le_div_iff₀ hn).mpr (by rw [mul_comm]; exact (show (N : ℝ) * _ < 2 from hdN).le)
    calc
      _ ≤ ∑ _m ∈ Finset.range L, ENNReal.ofReal (Real.exp A) * ENNReal.ofReal (2 / N) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        exact mul_le_mul' (exchange_pow_le hg hN hMomN.2.1
          ((Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hm)) : (m : ℝ) ≤ L).trans hL)) hdc
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        rw [← show ENNReal.ofReal (L : ℝ) = (L : ℝ≥0∞) by simp,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  refine (shortPath_mass_le S hxy L).trans ((mul_le_mul' hscale hpart).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have he : (N : ℝ) = (Real.sqrt N) ^ 2 := (Real.sq_sqrt hn.le).symm
  nth_rw 1 [he]
  dsimp only [B]
  field_simp

end Phi44.Proofs.GPPSSupport
