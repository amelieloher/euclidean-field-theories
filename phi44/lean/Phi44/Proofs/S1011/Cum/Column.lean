module

public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S1011.Cum.Tensor
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave

/-!
# Single-block covariance decay

The block sum used at paper lines 3594–3597 to bound the column of
the covariance between level zero and a coarser level.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

theorem block_covariance_column
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (A : Matrix (TorusSite (s * N)) (TorusSite (s * N)) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ x z, |A x z| ≤ K / (1 + torusDist x z) ^ 2)
    (x : TorusSite (s * N)) (y : TorusSite N) :
    |(A * (blockAvg s N)ᵀ) x y| ≤
      (1254400 * K) / ((s : ℝ) * (1 + torusDist x (scaleSite s y) / s) ^ 2) := by
  classical
  let B := Finset.univ.filter (inBlock s y)
  let d : ℝ := torusDist1 x (scaleSite s y)
  let e := torusDist x (scaleSite s y)
  have he : e ≤ d := torusDist_le_dist1 _ _
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hs0 : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hcard : B.card = s ^ 4 := blockAvg_block_card gaussianReferencePlaneWave s N hs y
  have hrow (z : TorusSite (s * N)) : |A x z| ≤ 4 * K / (1 + (torusDist1 x z : ℝ)) ^ 2 := by
    have hz := torusDist1_le_two_dist x z
    calc
      _ ≤ K / (1 + torusDist x z) ^ 2 := hA x z
      _ = 4 * K / (2 * (1 + torusDist x z)) ^ 2 := by
        have hdist : 0 ≤ torusDist x z := Real.sqrt_nonneg _
        field_simp [show 1 + torusDist x z ≠ 0 by positivity]
        ring
      _ ≤ _ := by gcongr; linarith only [hz]
  have hid : (A * (blockAvg s N)ᵀ) x y = ((s : ℝ) ^ 3)⁻¹ * ∑ z ∈ B, A x z := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, blockAvg, Matrix.of_apply,
      mul_ite, mul_zero, ← Finset.sum_filter, Finset.mul_sum, B]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [hid, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  by_cases hn : d ≤ 4 * s
  · have hsubset : B ⊆ Finset.univ.filter (fun z => torusDist1 x z ≤ 6 * s) := by
      intro z hz
      have hb := inBlock_dist1_lt y z (Finset.mem_filter.mp hz).2
      have ht : (torusDist1 x z : ℝ) ≤ d + torusDist1 (scaleSite s y) z := by
        dsimp only [d]
        exact_mod_cast torusDist1_triangle x (scaleSite s y) z
      rw [torusDist1_symm (scaleSite s y) z] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact_mod_cast (show (torusDist1 x z : ℝ) ≤ 6 * s by
        linarith only [hb, ht, hn])
    have hsum : (∑ z ∈ B, |A x z|) ≤ 4 * K * (256 * ((6 * s : ℝ) + 1) ^ 2) := by
      calc
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z => torusDist1 x z ≤ 6 * s), |A x z| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun z _ _ => abs_nonneg _)
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z => torusDist1 x z ≤ 6 * s),
              4 * K * (1 + (torusDist1 x z : ℝ))⁻¹ ^ 2 :=
          Finset.sum_le_sum fun z _ => by simpa only [inv_pow, ← div_eq_mul_inv] using hrow z
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using torusDist1_ball_inv_sq_sum (6 * s) x
    have hd : (1 + e / s) ^ 2 ≤ 25 := by
      have h := (div_le_iff₀ hs0).mpr (he.trans hn)
      nlinarith only [h, div_nonneg he0 hs0.le, sq_nonneg (e / s - 4),
        mul_nonneg (sub_nonneg.mpr (show e / s ≤ 4 from h)) (show 0 ≤ 4 + e / s by positivity)]
    calc
      _ ≤ ((s : ℝ) ^ 3)⁻¹ * (4 * K * (256 * ((6 * s : ℝ) + 1) ^ 2)) := by gcongr
      _ ≤ ((s : ℝ) ^ 3)⁻¹ * (4 * K * (256 * (7 * s : ℝ) ^ 2)) := by
        gcongr
        linarith only [hs1]
      _ = 50176 * K / s := by field_simp [hs0.ne']; ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hs0 (by positivity)).mpr
        have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 50176 * K * (s : ℝ) by positivity)
        nlinarith only [h, mul_nonneg hK hs0.le]
  · have hfar (z : TorusSite (s * N)) (hz : z ∈ B) :
        (s + e) / 3 ≤ 1 + (torusDist1 x z : ℝ) := by
      have ht : d ≤ (torusDist1 x z : ℝ) + torusDist1 z (scaleSite s y) := by
        dsimp only [d]
        exact_mod_cast torusDist1_triangle x z (scaleSite s y)
      have hb := inBlock_dist1_lt y z (Finset.mem_filter.mp hz).2
      linarith only [ht, hb, he, le_of_not_ge hn]
    have hsum : (∑ z ∈ B, |A x z|) ≤ (s : ℝ) ^ 4 * (4 * K / ((s + e) / 3) ^ 2) := by
      calc
        _ ≤ ∑ _ ∈ B, 4 * K / ((s + e) / 3) ^ 2 :=
          Finset.sum_le_sum fun z hz => (hrow z).trans (by gcongr; exact hfar z hz)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]
    calc
      _ ≤ ((s : ℝ) ^ 3)⁻¹ * ((s : ℝ) ^ 4 * (4 * K / ((s + e) / 3) ^ 2)) := by gcongr
      _ = 36 * K / ((s : ℝ) * (1 + e / s) ^ 2) := by
        field_simp [hs0.ne', show (s : ℝ) + e ≠ 0 by positivity]
        ring
      _ ≤ _ := by gcongr; norm_num

/-- Equation e.column at the mass of the stopping level. -/
theorem reference_column_decay (href : GaussianReference.Stmt) :
    ∃ K > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ (m : ℕ) (ν t : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → t ∈ Set.Ioc (0 : ℝ) 1 →
        1 ≤ t * (N : ℝ) ^ 2 → ∀ (x : TorusSite (b ^ (m - 0) * N)) (y : TorusSite N),
        |(condMean b 0 m N ν t * refCov b m N ν t) x y| ≤
          K / ((b : ℝ) ^ (m - 0) *
            (1 + torusDist x (scaleSite (b ^ (m - 0)) y) / (b : ℝ) ^ (m - 0)) ^ 2) := by
  obtain ⟨_, _, C, hC, h⟩ := href
  refine ⟨1254400 * C, by positivity, ?_⟩
  intro b N _ _ hb hodd hN m ν t hν ht hmass x y
  let s := b ^ (m - 0)
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (pow_pos (NeZero.pos b) _)
  have ht' : t / (s : ℝ) ^ 2 ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos ht.1 (pow_pos hs _), (div_le_iff₀ (pow_pos hs _)).mpr ?_⟩
    have hs₁ : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne b))
    nlinarith only [ht.2, hs₁, sq_nonneg ((s : ℝ) - 1)]
  have hmass' : 1 ≤ t / (s : ℝ) ^ 2 * ((s * N : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_mul]
    convert hmass using 1
    field_simp [hs.ne']
  have hN' : Even (s * N) := hN.mul_left s
  have hfine := (h b hb hodd).1 (s * N) hN' 0 ν hν (t / (s : ℝ) ^ 2) ht'
  have hcoarse := (h b hb hodd).1 N hN m ν hν t ht
  have hinv := (Matrix.isUnit_iff_isUnit_det (refCov b m N ν t)).mp hcoarse.1.isUnit
  rw [condMean_zero_mul_cov b m N ν t hinv]
  have hcol := block_covariance_column (hodd.pow (n := m - 0))
    (refCov b 0 (s * N) ν (t / (s : ℝ) ^ 2)) hC.le (hfine.2.2.2.2.2.2.2.1 hmass') x y
  simpa only [s, Nat.cast_pow] using hcol

end Phi44.Proofs.Cum
