module

public import Phi44Eps.Proofs.S17.Lower.Regular
import Phi44Eps.Proofs.S17.Sites.Near
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The decomposition of the gradient over the pairs

Paper `paper/phi44eps.tex`, Step 2, lines 6993–7004, and Step 5, lines 7062–7064. Let `𝒫 = q^{4N₃}` with `q ≥ 2` and `Λ_s ≤ q`. If a pair with `2^j ≤ ς_{s,x₀}(h_s) < q` is not regular, then `2^m > q²`. So `𝒬_s²` is at most the sum of
the pieces of the regular pairs, of the part with `ς_{s,x₀}(h_s) ≥ q`, and of the part at the sites with `|x-x₀| > q²R/2` (`gradSq_le_sum`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

variable {M : ObsModel} {R κ s : ℝ} {h b : M.Fld} {x₀ : TorusSite M.N}

private theorem exists_shell {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R) (x x₀ : TorusSite N) : ∃ m : ℕ, x ∈ shell R x₀ m := by
  classical
  have hex : ∃ m : ℕ, torusNorm (x - x₀) ≤ (2 : ℝ) ^ m * R := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (torusNorm (x - x₀) / R) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨m, ((div_lt_iff₀ hR).1 hm).le⟩
  refine ⟨Nat.find hex, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.find_spec hex, fun hm => ?_⟩⟩
  have hn := lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm) one_pos))
  have he : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
  rw [he, mul_assoc]
  linarith only [hn]

open Classical in
/-- The bound at one site. -/
private theorem site_le (hs : 0 < s) (hR : 0 < R) {k : M.Fld} (hk : 0 ≤ visGrad M s R h κ b k) {q L P : ℝ} {N₃ : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hLq : L ≤ q) (hP : P = q ^ (4 * N₃)) (hς : M.size s x₀ k < q)
    {x : TorusSite M.N} (hx : ¬2 * (q ^ 2 / 4) * R < torusNorm (x - x₀)) :
    ENNReal.ofReal ((M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * visGrad M s R h κ b k x ^ 2) ≤
      ∑' p : ℕ × ℕ, if (2 ^ p.2 * 2 ^ p.1 * L) ^ N₃ ≤ P then ENNReal.ofReal (pairFun M s R h κ b x₀ p.1 p.2 k x * visGrad M s R h κ b k x) else 0 := by
  have hς1 : 1 ≤ M.size s x₀ k := one_le_obsSize hs.le _ _
  obtain ⟨m, hm⟩ := exists_shell hR x x₀
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hς1 (one_lt_two : (1 : ℝ) < 2)
  have hreg : ((2 : ℝ) ^ j * 2 ^ m * L) ^ N₃ ≤ P := by
    rw [hP, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : (2 : ℝ) ^ m ≤ q ^ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      have hm0 : m ≠ 0 := by
        rintro rfl
        nlinarith
      have h2 := (Finset.mem_filter.1 hm).2.2 hm0
      exact hx (by nlinarith)
    calc (2 : ℝ) ^ j * 2 ^ m * L ≤ q * q ^ 2 * q := by
          have := hj1.trans hς.le
          gcongr
      _ = q ^ 4 := by ring
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (m, j))
  rw [ite_eq_left hreg, pairFun, ite_eq_left ⟨⟨hj1, by rw [← pow_succ']; exact hj2.le⟩, hm⟩]
  have e : max (visGrad M s R h κ b k x) 0 = visGrad M s R h κ b k x := max_eq_left (hk x)
  rw [e]
  congr 1
  ring

open Classical in
/-- **The decomposition of `𝒬_s²`.** -/
theorem gradSq_le_sum (hM : M.IsAdmissible) (hs : 0 < s) (hR : 0 < R) (hsign : ∀ᵐ k ∂M.obsLaw s (.ofReal R) h, 0 ≤ visGrad M s R h κ b k) {q L P : ℝ} {N₃ : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hLq : L ≤ q)
    (hP : P = q ^ (4 * N₃)) :
    gradSq M R h κ x₀ b s ≤ (∑' p : ℕ × ℕ, if (2 ^ p.2 * 2 ^ p.1 * L) ^ N₃ ≤ P then ∫⁻ k, .ofReal (pairFun M s R h κ b x₀ p.1 p.2 k ⬝ᵥ visGrad M s R h κ b k) ∂M.obsLaw s (.ofReal R) h else 0) +
      ∫⁻ k, .ofReal (if q ≤ M.size s x₀ k then (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * sqNorm (visGrad M s R h κ b k) else 0) ∂M.obsLaw s (.ofReal R) h +
      ∑ x with 2 * (q ^ 2 / 4) * R < torusNorm (x - x₀), ∫⁻ k, .ofReal (visGrad M s R h κ b k x ^ 2) ∂M.obsLaw s (.ofReal R) h := by
  have mG (x : TorusSite M.N) : Measurable fun k => visGrad M s R h κ b k x := (measurable_pi_apply x).comp (measurable_visGrad hM hs)
  have m1 (p : ℕ × ℕ) : Measurable fun k => ENNReal.ofReal (pairFun M s R h κ b x₀ p.1 p.2 k ⬝ᵥ visGrad M s R h κ b k) :=
    (Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp (measurable_pairFun hM hs)).mul (mG x)).ennreal_ofReal
  have m2 (p : ℕ × ℕ) : Measurable fun k => if (2 ^ p.2 * 2 ^ p.1 * L) ^ N₃ ≤ P then ENNReal.ofReal (pairFun M s R h κ b x₀ p.1 p.2 k ⬝ᵥ visGrad M s R h κ b k) else 0 := by
    split_ifs
    · exact m1 p
    · exact measurable_const
  have m3 (x : TorusSite M.N) : Measurable fun k => ENNReal.ofReal (visGrad M s R h κ b k x ^ 2) := ((mG x).pow_const 2).ennreal_ofReal
  have e1 (p : ℕ × ℕ) : (if (2 ^ p.2 * 2 ^ p.1 * L) ^ N₃ ≤ P then ∫⁻ k, .ofReal (pairFun M s R h κ b x₀ p.1 p.2 k ⬝ᵥ visGrad M s R h κ b k) ∂M.obsLaw s (.ofReal R) h else 0) =
      ∫⁻ k, (if (2 ^ p.2 * 2 ^ p.1 * L) ^ N₃ ≤ P then ENNReal.ofReal (pairFun M s R h κ b x₀ p.1 p.2 k ⬝ᵥ visGrad M s R h κ b k) else 0) ∂M.obsLaw s (.ofReal R) h := by
    split_ifs
    · rfl
    · exact lintegral_zero.symm
  simp only [e1]
  rw [← lintegral_tsum fun p => (m2 p).aemeasurable, ← lintegral_finsetSum _ fun x _ => m3 x]
  have m4 : Measurable fun k => ∑' p : ℕ × ℕ, if (2 ^ p.2 * 2 ^ p.1 * L) ^ N₃ ≤ P then ENNReal.ofReal (pairFun M s R h κ b x₀ p.1 p.2 k ⬝ᵥ visGrad M s R h κ b k) else 0 := Measurable.tsum m2
  have m5 : Measurable fun k => ∑ x with 2 * (q ^ 2 / 4) * R < torusNorm (x - x₀), ENNReal.ofReal (visGrad M s R h κ b k x ^ 2) := Finset.measurable_sum _ fun x _ => m3 x
  rw [← lintegral_add_left m4, ← lintegral_add_right _ m5]
  refine lintegral_mono_ae (hsign.mono fun k hk => ?_)
  have hς1 : 1 ≤ M.size s x₀ k := one_le_obsSize hs.le _ _
  have hw0 : 0 < (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ := by positivity
  have hw1 : (M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hς1 (by norm_num))
  change ENNReal.ofReal ((M.size s x₀ k ^ (1 / 2 : ℝ))⁻¹ * sqNorm (visGrad M s R h κ b k)) ≤ _
  by_cases hς : q ≤ M.size s x₀ k
  · rw [ite_eq_left hς]
    exact le_add_right le_add_self
  rw [ite_eq_right hς, ENNReal.ofReal_zero, add_zero, sqNorm, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg hw0.le (sq_nonneg _),
    ← Finset.sum_filter_not_add_sum_filter _ fun x => 2 * (q ^ 2 / 4) * R < torusNorm (x - x₀)]
  refine add_le_add ?_ (Finset.sum_le_sum fun x _ => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) hw1))
  refine (Finset.sum_le_sum fun x hx => site_le hs hR hk hq hL hLq hP (not_le.1 hς) (Finset.mem_filter.1 hx).2).trans ?_
  refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
  rw [← Summable.tsum_finsetSum fun x _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs
  · rw [dotProduct, ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (pairFun_nonneg hs.le k x) (hk x)]
  · simp

end Phi44Eps.Proofs.Lower
