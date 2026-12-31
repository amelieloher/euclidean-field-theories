module

public import Phi44.Proofs.S1314.TorusExist.Tail
public import Phi44.Proofs.S1314.TorusExist.Dyadic
public import Mathlib.Probability.HasLaw

/-!
# Continuous versions of processes with Gaussian increments (background for `torusLangevinExists`)

Kolmogorov–Chentsov for Gaussian increments, in the form needed: if `X t - X s` has law `N(0, t - s)` for `0 ≤ s ≤ t`, then
there is a process `B`, continuous for **every** `ω`, with `B t = X t` almost surely for every `t ≥ 0`.
The paths are the limits of the step approximations `X(⌊2ⁿt⌋/2ⁿ)`; Borel–Cantelli with the fourth-moment bound
(`gaussian_tail`) gives the dyadic bounds `|X((k+1)/2ⁿ) - X(k/2ⁿ)| ≤ (9/10)ⁿ`.
-/

@[expose] public section

namespace Phi44.Proofs.TorusExist

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-- A process with Gaussian increments has a continuous version. -/
theorem exists_continuous_version {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ)
    (hX : ∀ s t : ℝ, 0 ≤ s → s ≤ t → HasLaw (fun ω => X t ω - X s ω) (gaussianReal 0 (t - s).toNNReal) P) :
    ∃ B : ℝ → Ω → ℝ, (∀ ω, Continuous fun t => B t ω) ∧ ∀ t, 0 ≤ t → B t =ᵐ[P] X t := by
  obtain ⟨c, hc0, hc⟩ := gaussian_tail
  set ρ : ℝ := 9 / 10 with hρ
  have hρ0 : 0 < ρ := by norm_num [hρ]
  have hρ1 : ρ < 1 := by norm_num [hρ]
  set r : ℝ := 1 / (2 * ρ ^ 4) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, hρ]; norm_num
  -- the events
  let E1 : ℕ → ℕ → Set Ω := fun T n =>
    ⋃ k ∈ Finset.range (T * 2 ^ n), {ω | ρ ^ n < |X (((k : ℝ) + 1) / 2 ^ n) ω - X ((k : ℝ) / 2 ^ n) ω|}
  let E2 : ℝ → ℕ → Set Ω := fun t n => {ω | ρ ^ n < |X t ω - X ((⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / 2 ^ n) ω|}
  have hE1 : ∀ T : ℕ, ∀ n, P (E1 T n) ≤ ENNReal.ofReal ((T * c) * r ^ n) := by
    intro T n
    have hterm : ∀ k : ℕ, P {ω | ρ ^ n < |X (((k : ℝ) + 1) / 2 ^ n) ω - X ((k : ℝ) / 2 ^ n) ω|} ≤
        ENNReal.ofReal (c * (1 / 2 ^ n) ^ 2 / (ρ ^ n) ^ 4) := by
      intro k
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hs : (0 : ℝ) ≤ (k : ℝ) / 2 ^ n := by positivity
      have hst : (k : ℝ) / 2 ^ n ≤ ((k : ℝ) + 1) / 2 ^ n := by gcongr; linarith
      have hlaw := hX _ _ hs hst
      have hdiff : (((k : ℝ) + 1) / 2 ^ n - (k : ℝ) / 2 ^ n) = 1 / 2 ^ n := by field_simp; ring
      have := tail_of_hasLaw c hc hlaw (a := ρ ^ n) (by positivity)
      rwa [Real.coe_toNNReal _ (sub_nonneg.2 hst), hdiff] at this
    calc P (E1 T n) ≤ ∑ k ∈ Finset.range (T * 2 ^ n), P {ω | ρ ^ n < |X (((k : ℝ) + 1) / 2 ^ n) ω - X ((k : ℝ) / 2 ^ n) ω|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range (T * 2 ^ n), ENNReal.ofReal (c * (1 / 2 ^ n) ^ 2 / (ρ ^ n) ^ 4) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = ENNReal.ofReal ((T * c) * r ^ n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have h2 : (0 : ℝ) < 2 ^ n := by positivity
          have h3 : (0 : ℝ) < ρ ^ n := by positivity
          have hrn : r ^ n = 1 / (2 ^ n * (ρ ^ n) ^ 4) := by
            rw [hr, div_pow, one_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 n]
          rw [hrn]
          push_cast
          field_simp
  have hE2 : ∀ t : ℝ, 0 ≤ t → ∀ n, P (E2 t n) ≤ ENNReal.ofReal (c * r ^ n) := by
    intro t ht n
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have h2' : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    set s : ℝ := (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / 2 ^ n with hsdef
    have hs0 : 0 ≤ s := by positivity
    have hfl : (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) ≤ 2 ^ n * t := Nat.floor_le (by positivity)
    have hfl' : (2 : ℝ) ^ n * t < ⌊(2 : ℝ) ^ n * t⌋₊ + 1 := Nat.lt_floor_add_one _
    have hst : s ≤ t := by
      rw [hsdef, div_le_iff₀ h2]; linarith
    have hts : t - s ≤ 1 / 2 ^ n := by
      have : t - s = ((2 : ℝ) ^ n * t - ⌊(2 : ℝ) ^ n * t⌋₊) / 2 ^ n := by rw [hsdef]; field_simp
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) h2.le
    have hlaw := hX s t hs0 hst
    have h3 : (0 : ℝ) < ρ ^ n := by positivity
    have := tail_of_hasLaw c hc hlaw (a := ρ ^ n) h3
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)] at this
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    have hrn : r ^ n = 1 / (2 ^ n * (ρ ^ n) ^ 4) := by
      rw [hr, div_pow, one_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 n]
    rw [hrn]
    have hsq : (t - s) ^ 2 ≤ 1 / 2 ^ n := by
      have h0 : 0 ≤ t - s := sub_nonneg.2 hst
      calc (t - s) ^ 2 ≤ (1 / 2 ^ n) ^ 2 := by gcongr
        _ ≤ 1 / 2 ^ n := by
          rw [sq]; apply mul_le_of_le_one_left (by positivity)
          rw [div_le_one h2]; exact h2'
    calc c * (t - s) ^ 2 / (ρ ^ n) ^ 4 ≤ c * (1 / 2 ^ n) / (ρ ^ n) ^ 4 := by gcongr
      _ = c * (1 / (2 ^ n * (ρ ^ n) ^ 4)) := by field_simp
  have hae1 : ∀ T : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E1 T n := fun T =>
    ae_eventually_notMem_of_geometric P (E1 T) (by positivity) hr0 hr1 (hE1 T)
  have hgood : ∀ᵐ ω ∂P, ∀ T : ℕ, ∃ J, DyadicBound (fun s => X s ω) ρ T J := by
    rw [ae_all_iff]
    intro T
    filter_upwards [hae1 T] with ω hω
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
    refine ⟨J, fun n hn k hk => ?_⟩
    have h1 := hJ n hn
    simp only [E1, Set.mem_iUnion, Finset.mem_range, not_exists] at h1
    exact not_lt.1 (h1 k hk)
  classical
  refine ⟨fun t ω => if (∀ T : ℕ, ∃ J, DyadicBound (fun s => X s ω) ρ T J) then
    dyadicLim (fun s => X s ω) t else 0, fun ω => ?_, fun t ht => ?_⟩
  · by_cases hg : ∀ T : ℕ, ∃ J, DyadicBound (fun s => X s ω) ρ T J
    · exact (dyadicLim_continuous hρ0 hρ1 hg).congr fun t => by simp [hg]
    · exact (continuous_const (y := (0 : ℝ))).congr fun t => by simp [hg]
  · have hae2 : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E2 t n :=
      ae_eventually_notMem_of_geometric P (E2 t) hc0 hr0 hr1 (hE2 t ht)
    filter_upwards [hgood, hae2] with ω hg hω
    have hif : (if (∀ T : ℕ, ∃ J, DyadicBound (fun s => X s ω) ρ T J) then
        dyadicLim (fun s => X s ω) t else 0) = dyadicLim (fun s => X s ω) t := by simp [hg]
    show (if _ then _ else _) = _
    rw [hif]
    have hT : Tendsto (fun n => dstep (fun s => X s ω) n t) atTop (𝓝 (X t ω)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) (hω.mono fun n hn => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
      have hn' : ¬ (ρ ^ n < |X t ω - X ((⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) / 2 ^ n) ω|) := hn
      rw [not_lt] at hn'
      rw [Real.dist_eq, abs_sub_comm]
      exact hn'
    exact tendsto_nhds_unique (dyadicLim_tendsto hρ0 hρ1 hg t) hT

end Phi44.Proofs.TorusExist
