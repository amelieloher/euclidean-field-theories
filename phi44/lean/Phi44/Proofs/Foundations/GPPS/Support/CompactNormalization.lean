module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.MultiplicityScale
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Phi44.Proofs.Foundations.GPPS.Support.TiltScale
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The unnormalized partition sum over a compact mass interval

The multiplicity cutoff retains half of the partition sum at the
reference mass. The retained configurations give a positive fraction
of that reference sum at each mass in the interval.
-/

open Filter
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem compact_mass_lower (hMom : GPPSBlockMoments.Stmt)
    {g lo hi : ℝ} (hg : 0 < g) (hlohi : lo ≤ hi) {k : ℕ} (hk : Even k) :
    ∃ b : ℝ≥0, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset (Fin N), S.card = k →
      ∀ lam ∈ Set.Icc lo hi, (b : ℝ≥0∞) * blockMass g lo N S ≤ blockMass g lam N S := by
  obtain ⟨C, hC, hCN⟩ := multiplicityMass_sqrt_le (lam := lo) hMom hg hk
  obtain ⟨b, hb, htilt⟩ := exchangeRatio_pow_lower hg hlohi (2 * C)
  refine ⟨b / 2, by positivity, ?_⟩
  filter_upwards [hCN, htilt, (hMom g hg lo k).2.2.1, (hMom g hg hi 0).2.2.1,
    eventually_gt_atTop 0] with N hM ht hLo hHi hN S hS lam hlam
  let Z := blockMass g lo N S
  let H := 2 * C * Real.sqrt N
  let w := isingWeight (Finset.univ : Finset (Fin N)) S (blockCoupling g lo N)
  let v := isingWeight (Finset.univ : Finset (Fin N)) S (blockCoupling g lam N)
  let good (n : Current (Fin N)) : ℝ≥0∞ := if (multiplicity n : ℝ) ≤ H then w n else 0
  let bad (n : Current (Fin N)) : ℝ≥0∞ := if (multiplicity n : ℝ) ≤ H then 0 else w n
  let a := (2 : ℝ≥0∞)⁻¹ * Z
  have hZ : Z ≠ ⊤ := by
    unfold Z
    rw [blockMass_eq_marks_card, hS]
    exact hLo.2.2.2.2.ne
  have ha : a ≠ ⊤ := ENNReal.mul_ne_top (by simp) hZ
  have hH : 0 < H := by
    dsimp [H]
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast hN))
  have hs : ENNReal.ofReal H ≠ 0 := (ENNReal.ofReal_pos.mpr hH).ne'
  have hbnd : (∑' n, bad n) ≤ a := by
    apply (ENNReal.mul_le_mul_iff_right hs ENNReal.ofReal_ne_top).mp
    calc
      ENNReal.ofReal H * (∑' n, bad n) ≤ multiplicityMass g lo N S := by
        rw [← ENNReal.tsum_mul_left, multiplicityMass]
        apply ENNReal.tsum_le_tsum
        intro n
        by_cases hn : (multiplicity n : ℝ) ≤ H
        · simp [bad, hn]
        · rw [show bad n = w n by simp [bad, hn]]
          exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal (le_of_not_ge hn)) _
      _ ≤ ENNReal.ofReal (C * Real.sqrt N) * Z := hM S hS
      _ = ENNReal.ofReal H * a := by
        have hH' : H = 2 * (C * Real.sqrt N) := by dsimp [H]; ring
        rw [hH', ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), show ENNReal.ofReal 2 = 2 by simp]
        dsimp only [a]
        calc
          _ = (2 * (2 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal (C * Real.sqrt N) * Z) := by
            rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
          _ = _ := by ac_rfl
  have hhalf : a ≤ ∑' n, good n := by
    have hz : (∑' n, good n) + (∑' n, bad n) = Z := by
      rw [← ENNReal.tsum_add]
      apply tsum_congr
      intro n
      by_cases hn : (multiplicity n : ℝ) ≤ H <;> simp [good, bad, w, hn]
    have htwo : a + a = Z := by
      simpa only [a, div_eq_mul_inv, mul_comm Z] using ENNReal.add_halves Z
    exact ENNReal.le_of_add_le_add_right ha
      (htwo.trans_le (hz.symm.trans_le (add_le_add_right hbnd _)))
  have hLam : 0 < blockExchange g lam N :=
    hHi.2.1.trans_le (blockExchange_antitone hg N hlam.2)
  calc
    (↑(b / 2) : ℝ≥0∞) * Z = (b : ℝ≥0∞) * a := by
      rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, div_eq_mul_inv, mul_assoc]
    _ ≤ (b : ℝ≥0∞) * ∑' n, good n := mul_le_mul_right hhalf _
    _ ≤ blockMass g lam N S := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      by_cases hn : (multiplicity n : ℝ) ≤ H
      · change (b : ℝ≥0∞) * good n ≤ v n
        rw [show good n = w n by simp [good, hn]]
        unfold v
        rw [blockWeight_tilt hLo.2.1 hLam.le]
        exact mul_le_mul_left (ht lam hlam _ hn) _
      · simp [good, hn]

end Phi44.Proofs.GPPSSupport
