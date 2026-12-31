module

public import SigmaModel.Statements.Ends.Power

/-!
# u.cpt.mass-fill, u.cpt.ordinary-replace (P2:L1659–1661, L1673–1684)
The two finite tests imply the weighted endpoint inequalities. Only
the triangle and symmetry inequalities of TorusPaths are used.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

theorem compactReplacementPowerTestsAssembly (hpaths : Bg.TorusPaths.Stmt) :
    CompactReplacementPowerTests.Stmt := by
  intro R inst _ d hd Cw hCw hsum q q' P hfix
  let E := touchingBonds P
  let w (x : Site R R) (e : Bond R) := Real.exp (-d.rate * bondDistance x e)
  have hrate : 0 < d.rate := hd.2.2.2.2.2.2.2.2.1
  have hw (x : Site R R) (e : Bond R) : 0 ≤ w x e := by dsimp [w]; positivity
  have hw1 (x : Site R R) (e : Bond R) : w x e ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (by positivity)
  have hpow (v : Config (Site R R) 3) (e : Bond R) : 0 ≤ chord v e ^ p :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hdiff (x : Site R R) :
      weightedEnergy d.rate q' x - weightedEnergy d.rate q x =
        ∑ e ∈ E, w x e * (chord q' e ^ p - chord q e ^ p) := by
    unfold E touchingBonds weightedEnergy
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.1 ∈ P ∨ e.tip ∈ P
    · simp [he, w, mul_sub]
    · obtain ⟨hbase, htip⟩ := not_or.mp he
      simp [hbase, htip, chord, hfix e.1 hbase, hfix e.tip htip]
  constructor
  · intro a ha htest x
    rw [hdiff]
    rcases htest with hmax | hvar
    · let W := Cw * d.rate⁻¹ ^ 2
      have hW : 0 < W := by dsimp [W]; positivity
      calc
        _ ≤ ∑ e ∈ E, w x e * (a/W) := by
          apply Finset.sum_le_sum
          intro e he
          apply mul_le_mul_of_nonneg_left _ (hw x e)
          have hle : chord q' e ^ p ≤ a/W := (le_div_iff₀ hW).2 (by
            simpa [W, mul_comm] using hmax e he)
          linarith [hpow q e]
        _ = (∑ e ∈ E, w x e) * (a/W) := by rw [Finset.sum_mul]
        _ ≤ W * (a/W) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg ha hW.le)
          calc
            _ ≤ ∑ e : Bond R, w x e :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun e _ _ => hw x e)
            _ ≤ W := hsum x
        _ = a := by field_simp
    · calc
        _ ≤ ∑ e ∈ E, |chord q' e ^ p - chord q e ^ p| := by
          apply Finset.sum_le_sum
          intro e _
          exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hw x e)).trans
            (mul_le_of_le_one_left (abs_nonneg _) (hw1 x e))
        _ = localPowerVariation q q' P := by
          unfold E touchingBonds localPowerVariation
          rw [Finset.sum_filter]
        _ ≤ a := hvar
  · intro y k hk hnear x
    have htriangle := (hpaths R R x y).2.2.2.2.1
    have hsymm := (hpaths R R x y).2.2.2.2.2.2.1
    have hweight (e : Bond R) (he : e ∈ E) :
        Real.exp (-6) ≤ Real.exp (d.rate * siteDist x y) * w x e ∧
          Real.exp (d.rate * siteDist x y) * w x e ≤ Real.exp 6 := by
      have hn := hnear e he
      have h₁ : siteDist x y ≤ bondDistance x e + k := by
        unfold bondDistance
        have hbase := htriangle x e.1 y
        have htip := htriangle x e.tip y
        rw [hsymm e.1 y] at hbase
        rw [hsymm e.tip y] at htip
        omega
      have h₂ : bondDistance x e ≤ siteDist x y + k := by
        exact (min_le_left _ _).trans ((htriangle x y e.1).trans (by omega))
      have h₁' : (siteDist x y : ℝ) ≤ bondDistance x e + k := by exact_mod_cast h₁
      have h₂' : (bondDistance x e : ℝ) ≤ siteDist x y + k := by exact_mod_cast h₂
      have h₃ := mul_le_mul_of_nonneg_left h₁' hrate.le
      have h₄ := mul_le_mul_of_nonneg_left h₂' hrate.le
      dsimp [w]
      rw [← Real.exp_add]
      constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith
    rw [hdiff, Finset.mul_sum]
    unfold replacementBalance replacementPower
    change _ ≤ Real.exp 6 * (∑ e ∈ E, chord q' e ^ p) -
      Real.exp (-6) * (∑ e ∈ E, chord q e ^ p)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨hl, hu⟩ := hweight e he
    have hnew := mul_le_mul_of_nonneg_right hu (hpow q' e)
    have hold := mul_le_mul_of_nonneg_right hl (hpow q e)
    rw [← mul_assoc, mul_sub]
    exact sub_le_sub hnew hold

end SigmaModel
