module

public import Phi44.Proofs.S9.Moment.Compactness
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Temperedness from the exponential bound at paper line 2743. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace Phi44.Proofs.Moment

private theorem card_siteBall_lower (r : ℕ) : r + 1 ≤ (siteBall r).card := by
  let f (n : ℕ) : Site := Pi.single 0 (n : ℤ)
  have hinj : Function.Injective f := by
    intro n m h
    simpa only [f, Pi.single_eq_same, Nat.cast_inj] using congrFun h 0
  have hsub : (Finset.range (r + 1)).image f ⊆ siteBall r := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hnr : n ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hnorm : siteNorm (f n) = n := by
      unfold siteNorm f
      have hh (k : Fin 4) :
          (((Pi.single (0 : Fin 4) (n : ℤ) : Site) k : ℤ) : ℝ) ^ 2 =
            if k = 0 then (n : ℝ) ^ 2 else 0 := by
        by_cases hk : k = 0
        · subst k
          simp
        · simp [hk]
      simp_rw [hh]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Real.sqrt_sq (Nat.cast_nonneg n)
    refine Finset.mem_filter.mpr ⟨?_, hnorm ▸ (by exact_mod_cast hnr)⟩
    unfold box
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
    have hk : (0 : ℤ) ≤ f n k ∧ f n k ≤ (r : ℤ) := by
      by_cases he : k = 0
      · subst k
        exact ⟨Int.natCast_nonneg _, by simpa only [f, Pi.single_eq_same, Nat.cast_le] using hnr⟩
      · simp only [f, Pi.single_eq_of_ne he, le_refl, Int.natCast_nonneg, and_self]
    exact ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans hk.1, hk.2⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at h

theorem tempered_of_exponential (μ : Measure Field) (C : ℝ)
    (hC : ∀ V : Finset Site, ∫⁻ φ, ENNReal.ofReal (squareWeight V φ) ∂μ ≤
      ENNReal.ofReal (Real.exp (C * V.card))) : IsTempered μ := by
  let bad (r : ℕ) (φ : Field) := (C + 1) * (siteBall r).card ≤ ∑ y ∈ siteBall r, φ y ^ 2
  have hb (r : ℕ) : μ {φ | bad r φ} ≤ ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
    have hm : Measurable (fun φ : Field => ∑ y ∈ siteBall r, φ y ^ 2) :=
      Finset.measurable_sum _ fun y _ => (measurable_pi_apply y).pow_const _
    refine (measure_squareTail_le μ hm (hC (siteBall r))).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    have hr : (r : ℝ) ≤ (siteBall r).card := by
      exact_mod_cast (Nat.le_succ r).trans (card_siteBall_lower r)
    linarith only [hr]
  have hs : (∑' r : ℕ, ENNReal.ofReal (Real.exp (-(r : ℝ)))) < ⊤ := by
    have he (r : ℕ) : Real.exp (-(r : ℝ)) = Real.exp (-1) ^ r := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    simp_rw [he, ENNReal.ofReal_pow (Real.exp_pos _).le]
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top, tsub_pos_iff_lt,
      ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs' : (∑' r, μ {φ | bad r φ}) ≠ ⊤ :=
    ((ENNReal.tsum_le_tsum hb).trans_lt hs).ne
  have hae : ∀ᵐ φ ∂μ, ∀ᶠ r in atTop, ¬bad r φ := by
    rw [ae_iff]
    exact measure_setOfPred_frequently_eq_zero hs'
  filter_upwards [hae] with φ hφ
  obtain ⟨n, hn⟩ := eventually_atTop.mp hφ
  let A := ∑ r ∈ Finset.range n, ∑ y ∈ siteBall r, φ y ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let M := max (C + 1) A
  refine ⟨M, fun r => ?_⟩
  by_cases hr : n ≤ r
  · have hh := le_of_lt (lt_of_not_ge (hn r hr))
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · have hh : ∑ y ∈ siteBall r, φ y ^ 2 ≤ A :=
      Finset.single_le_sum (f := fun j => ∑ y ∈ siteBall j, φ y ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hr))
    have hc : (1 : ℝ) ≤ (siteBall r).card := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le r)).trans (card_siteBall_lower r)
    exact (hh.trans (le_max_right _ _)).trans (le_mul_of_one_le_right
      (hA.trans (le_max_right _ _)) hc)

end Phi44.Proofs.Moment
