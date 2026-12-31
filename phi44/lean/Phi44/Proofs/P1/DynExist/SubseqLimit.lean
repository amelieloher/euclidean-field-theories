module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# From `L²` Cauchy majorants to almost sure uniform convergence along a subsequence

If the paths of `X M` differ from those of `X M'` by at most `R M M'` on `[0, T]`, and the `R M M'` are `L²`-small, a subsequence
of `X M` converges uniformly on every `[0, T]`, for all sites, almost surely.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Phi44.Proofs.DynExist

/-- Uniform convergence from geometric bounds on consecutive differences. -/
theorem tendstoUniformlyOn_of_geometric {f : ℕ → ℝ → ℝ} {s : Set ℝ}
    (hev : ∀ᶠ j in atTop, ∀ t ∈ s, |f j t - f (j + 1) t| ≤ (1 / 2 : ℝ) ^ j) :
    TendstoUniformlyOn f (fun t => limUnder atTop fun j => f j t) atTop s := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hev
  have hlim : ∀ t ∈ s, ∃ a, Tendsto (fun n => f (n + j₀) t) atTop (𝓝 a) ∧
      ∀ n, |f (n + j₀) t - a| ≤ 2 / 2 ^ n := by
    intro t ht
    have hu : ∀ n, dist (f (n + j₀) t) (f (n + 1 + j₀) t) ≤ 2 / 2 / 2 ^ n := by
      intro n
      rw [Real.dist_eq]
      have := hj₀ (n + j₀) (by omega) t ht
      have h2 : f (n + 1 + j₀) t = f (n + j₀ + 1) t := by rw [add_right_comm]
      rw [h2]
      refine this.trans ?_
      have h3 : (1 / 2 : ℝ) ^ (n + j₀) ≤ (1 / 2) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h4 : (2 : ℝ) / 2 / 2 ^ n = (1 / 2) ^ n := by
        rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_div, one_div_pow]
        simp
      rw [h4]
      exact h3
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (C := 2) hu)
    exact ⟨a, ha, fun n => by
      have := dist_le_of_le_geometric_two_of_tendsto (C := 2) hu ha n
      rwa [Real.dist_eq] at this⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (N + j₀)] with j hj t ht
  obtain ⟨a, ha, hb⟩ := hlim t ht
  have hlim' : limUnder atTop (fun j => f j t) = a := by
    refine Tendsto.limUnder_eq ?_
    exact (tendsto_add_atTop_iff_nat j₀).mp ha
  rw [hlim', dist_comm, Real.dist_eq]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + j₀ := ⟨j - j₀, by omega⟩
  refine (hb n).trans_lt ?_
  have hn : N ≤ n := by omega
  have : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  rw [div_eq_mul_inv, ← one_div, ← one_div_pow]
  nlinarith

/-- **A subsequence converges almost surely, uniformly on compacts.** -/
theorem exists_subseq_uniform {Ω κ : Type*} [MeasurableSpace Ω] [Countable κ] [Nonempty κ] {P : Measure Ω}
    (X : ℕ → ℝ → Ω → κ → ℝ) (R : κ → ℕ → ℕ → ℕ → Ω → ℝ) (N : κ → ℕ)
    (hmeas : ∀ x T M M', AEMeasurable (R x T M M') P)
    (hdom : ∀ x (T M M' : ℕ), N x ≤ M → M ≤ M' →
      ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) T, |X M t ω x - X M' t ω x| ≤ R x T M M' ω)
    (hsmall : ∀ x (T : ℕ), ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop,
      ∫⁻ ω, ENNReal.ofReal (R x T p.1 p.2 ω ^ 2) ∂P ≤ ENNReal.ofReal ε) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ ω ∂P, ∀ x (T : ℕ),
      TendstoUniformlyOn (fun j t => X (m j) t ω x) (fun t => limUnder atTop fun j => X (m j) t ω x) atTop
        (Set.Icc (0 : ℝ) T) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (κ × ℕ)
  have h0 : ∀ k j : ℕ, ∃ M0 : ℕ, ∀ M M', M0 ≤ M → M0 ≤ M' →
      ∫⁻ ω, ENNReal.ofReal (R (e k).1 (e k).2 M M' ω ^ 2) ∂P ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ j) := by
    intro k j
    obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.mp (hsmall (e k).1 (e k).2 ((1 / 8 : ℝ) ^ j) (by positivity))
    exact ⟨max a b, fun M M' hM hM' => hab (M, M') ⟨le_trans (le_max_left _ _) hM, le_trans (le_max_right _ _) hM'⟩⟩
  choose M0 hM0 using h0
  set a : ℕ → ℕ := fun j => ∑ k ∈ Finset.range (j + 1), ((N (e k).1) + M0 k j) with ha
  set m : ℕ → ℕ := fun j => j + ∑ j' ∈ Finset.range (j + 1), a j' with hm
  have hmono : StrictMono m := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    simp only [hm]
    rw [Finset.sum_range_succ _ (j + 1)]
    omega
  have hma : ∀ j, a j ≤ m j := fun j => by
    simp only [hm]
    have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (by simp : j ∈ Finset.range (j + 1))
    omega
  have hak : ∀ k j, k ≤ j → N (e k).1 + M0 k j ≤ a j := fun k j hk => by
    simp only [ha]
    exact Finset.single_le_sum (f := fun k => N (e k).1 + M0 k j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  -- the good events
  have hgood : ∀ k, ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∉ (if k ≤ j then
      {ω | ENNReal.ofReal ((1 / 4 : ℝ) ^ j) ≤ ENNReal.ofReal (R (e k).1 (e k).2 (m j) (m (j + 1)) ω ^ 2)}
      else (∅ : Set Ω)) := by
    intro k
    refine ae_eventually_notMem (μ := P) ?_
    have hb : ∀ j, P (if k ≤ j then
        {ω | ENNReal.ofReal ((1 / 4 : ℝ) ^ j) ≤ ENNReal.ofReal (R (e k).1 (e k).2 (m j) (m (j + 1)) ω ^ 2)}
        else (∅ : Set Ω)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      intro j
      by_cases hk : k ≤ j
      · simp only [hk, ite_true]
        have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity
        refine (meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable
          ((hmeas _ _ _ _).pow_const 2)) (by simp) ENNReal.ofReal_ne_top).trans ?_
        have hle := hM0 k j (m j) (m (j + 1))
          (le_trans (by have := hak k j hk; omega) (hma j))
          (le_trans (by have := hak k j hk; omega) ((hma j).trans (hmono.monotone (Nat.le_succ j))))
        calc (∫⁻ ω, ENNReal.ofReal (R (e k).1 (e k).2 (m j) (m (j + 1)) ω ^ 2) ∂P) / ENNReal.ofReal ((1 / 4 : ℝ) ^ j)
            ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ j) / ENNReal.ofReal ((1 / 4 : ℝ) ^ j) :=
              ENNReal.div_le_div_right hle _
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
              rw [← ENNReal.ofReal_div_of_pos hpos]
              congr 1
              rw [← div_pow]; congr 1; norm_num
      · simp [hk]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hall : ∀ᵐ ω ∂P, ∀ x (T M M' : ℕ), N x ≤ M → M ≤ M' →
      ∀ t ∈ Set.Icc (0 : ℝ) T, |X M t ω x - X M' t ω x| ≤ R x T M M' ω := by
    rw [ae_all_iff]; intro x
    rw [ae_all_iff]; intro T
    rw [ae_all_iff]; intro M
    rw [ae_all_iff]; intro M'
    by_cases h1 : N x ≤ M
    · by_cases h2 : M ≤ M'
      · filter_upwards [hdom x T M M' h1 h2] with ω hω _ _ using hω
      · exact Filter.Eventually.of_forall fun ω h1' h2' => absurd h2' h2
    · exact Filter.Eventually.of_forall fun ω h1' => absurd h1' h1
  refine ⟨m, hmono, ?_⟩
  filter_upwards [hall, ae_all_iff.mpr hgood] with ω hω hg x T
  obtain ⟨k, hk⟩ := he (x, T)
  apply tendstoUniformlyOn_of_geometric
  filter_upwards [hg k, eventually_ge_atTop k] with j hj hkj t ht
  have hj' : ω ∉ {ω | ENNReal.ofReal ((1 / 4 : ℝ) ^ j) ≤
      ENNReal.ofReal (R (e k).1 (e k).2 (m j) (m (j + 1)) ω ^ 2)} := by simpa [hkj] using hj
  have hlt : R (e k).1 (e k).2 (m j) (m (j + 1)) ω ^ 2 < (1 / 4 : ℝ) ^ j := by
    have h3 : ¬ ENNReal.ofReal ((1 / 4 : ℝ) ^ j) ≤
        ENNReal.ofReal (R (e k).1 (e k).2 (m j) (m (j + 1)) ω ^ 2) := hj'
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (not_le.mp h3)
  have hxN : N x ≤ m j := by
    have := hak k j hkj
    rw [hk] at this
    exact le_trans (by simp only at this; omega) (hma j)
  have hd := hω x T (m j) (m (j + 1)) hxN (hmono.monotone (Nat.le_succ j)) t ht
  rw [hk] at hlt
  have hR : |R x T (m j) (m (j + 1)) ω| < (1 / 2 : ℝ) ^ j := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    have e : ((1 / 2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]; exact hlt
  exact hd.trans ((le_abs_self _).trans hR.le)

end Phi44.Proofs.DynExist
