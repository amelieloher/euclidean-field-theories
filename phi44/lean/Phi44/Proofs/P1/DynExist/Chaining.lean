module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Dyadic chaining (deterministic part)

For a continuous path `b` with `b 0 = 0` and the dyadic increments `D_n = max_k |b((k+1)T/2ⁿ) − b(kT/2ⁿ)|`, every value
`|b(kT/2^N)|` is at most `D_0 + ⋯ + D_N`, and so is `|b s|` for `s ∈ [0,T]` in the limit.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace Phi44.Proofs.DynExist

/-- The largest increment of `b` over the intervals of the `n`-th dyadic grid of `[0,T]`. -/
noncomputable def Dn (b : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (2 ^ n)).sup' ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos n)⟩
    fun k : ℕ => |b (((k : ℝ) + 1) * T / 2 ^ n) - b ((k : ℝ) * T / 2 ^ n)|

theorem le_Dn (b : ℝ → ℝ) (T : ℝ) (n k : ℕ) (hk : k < 2 ^ n) :
    |b (((k : ℝ) + 1) * T / 2 ^ n) - b ((k : ℝ) * T / 2 ^ n)| ≤ Dn b T n :=
  Finset.le_sup' (fun k : ℕ => |b (((k : ℝ) + 1) * T / 2 ^ n) - b ((k : ℝ) * T / 2 ^ n)|) (Finset.mem_range.mpr hk)

theorem Dn_nonneg (b : ℝ → ℝ) (T : ℝ) (n : ℕ) : 0 ≤ Dn b T n :=
  (abs_nonneg _).trans (le_Dn b T n 0 (Nat.two_pow_pos n))

/-- `D_n⁴` is bounded by the sum of the fourth powers of the increments. -/
theorem Dn_pow_four_le (b : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    Dn b T n ^ 4 ≤ ∑ k ∈ Finset.range (2 ^ n), (b (((k : ℝ) + 1) * T / 2 ^ n) - b ((k : ℝ) * T / 2 ^ n)) ^ 4 := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' (⟨0, Finset.mem_range.mpr (Nat.two_pow_pos n)⟩ :
    (Finset.range (2 ^ n)).Nonempty)
    (fun k : ℕ => |b (((k : ℝ) + 1) * T / 2 ^ n) - b ((k : ℝ) * T / 2 ^ n)|)
  unfold Dn
  rw [hkeq]
  calc |b (((k : ℝ) + 1) * T / 2 ^ n) - b ((k : ℝ) * T / 2 ^ n)| ^ 4
      = (b (((k : ℝ) + 1) * T / 2 ^ n) - b ((k : ℝ) * T / 2 ^ n)) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ => (b (((k : ℝ) + 1) * T / 2 ^ n) - b ((k : ℝ) * T / 2 ^ n)) ^ 4)
        (fun _ _ => by positivity) hk

/-- The chaining estimate at the dyadic points. -/
theorem abs_grid_le (b : ℝ → ℝ) (hb0 : b 0 = 0) (T : ℝ) :
    ∀ N k : ℕ, k ≤ 2 ^ N → |b ((k : ℝ) * T / 2 ^ N)| ≤ ∑ n ∈ Finset.range (N + 1), Dn b T n := by
  intro N
  induction N with
  | zero =>
    intro k hk
    interval_cases k
    · simpa [hb0] using Dn_nonneg b T 0
    · have := le_Dn b T 0 0 (by norm_num)
      simpa [hb0] using this
  | succ N ih =>
    intro k hk
    have hsum : ∑ n ∈ Finset.range (N + 1), Dn b T n ≤ ∑ n ∈ Finset.range (N + 1 + 1), Dn b T n := by
      rw [Finset.sum_range_succ _ (N + 1)]
      linarith [Dn_nonneg b T (N + 1)]
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
    · -- even
      have hjN : j ≤ 2 ^ N := by rw [pow_succ] at hk; omega
      have : (k : ℝ) * T / 2 ^ (N + 1) = (j : ℝ) * T / 2 ^ N := by
        rw [hj]; push_cast; rw [pow_succ]; field_simp
      rw [this]
      exact (ih j hjN).trans hsum
    · -- odd
      have hjN : j ≤ 2 ^ N := by rw [pow_succ] at hk; omega
      have h1 : (k : ℝ) * T / 2 ^ (N + 1) = ((2 * j : ℕ) + 1 : ℝ) * T / 2 ^ (N + 1) := by
        rw [hj]; push_cast; ring
      have h2 : ((2 * j : ℕ) : ℝ) * T / 2 ^ (N + 1) = (j : ℝ) * T / 2 ^ N := by
        push_cast; rw [pow_succ]; field_simp
      have hinc := le_Dn b T (N + 1) (2 * j) (by rw [pow_succ]; omega)
      rw [h2] at hinc
      have hih := ih j hjN
      have hk' : (k : ℝ) * T / 2 ^ (N + 1) = (((2 * j : ℕ) : ℝ) + 1) * T / 2 ^ (N + 1) := by
        rw [hj]; push_cast; ring
      rw [hk']
      rw [Finset.sum_range_succ _ (N + 1)]
      have := abs_sub_abs_le_abs_sub (b ((((2 * j : ℕ) : ℝ) + 1) * T / 2 ^ (N + 1))) (b ((j : ℝ) * T / 2 ^ N))
      linarith

/-- The chaining majorant `sup_N (D_0 + ⋯ + D_N)`. -/
noncomputable def chainSup (b : ℝ → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), Dn b T n)

theorem abs_le_chainSup {b : ℝ → ℝ} (hb0 : b 0 = 0) {T : ℝ} (hT : 0 < T) (hc : ContinuousOn b (Set.Icc 0 T))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) : ENNReal.ofReal |b s| ≤ chainSup b T := by
  set k : ℕ → ℕ := fun N => ⌊s * 2 ^ N / T⌋₊ with hk
  have hpow : ∀ N : ℕ, (0 : ℝ) < 2 ^ N := fun N => by positivity
  have hkle : ∀ N, (k N : ℝ) * T / 2 ^ N ≤ s := fun N => by
    have h1 : (k N : ℝ) ≤ s * 2 ^ N / T := Nat.floor_le (by have := hs.1; positivity)
    rw [div_le_iff₀ (hpow N)]
    rw [le_div_iff₀ hT] at h1
    linarith
  have hklt : ∀ N, s < (k N : ℝ) * T / 2 ^ N + T / 2 ^ N := fun N => by
    have h1 : s * 2 ^ N / T < (k N : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hT] at h1
    rw [← add_div, lt_div_iff₀ (hpow N)]
    nlinarith
  have hk2 : ∀ N, k N ≤ 2 ^ N := fun N => by
    have h1 : (k N : ℝ) ≤ s * 2 ^ N / T := Nat.floor_le (by have := hs.1; positivity)
    have h2 : s * 2 ^ N / T ≤ 2 ^ N := by
      rw [div_le_iff₀ hT]; nlinarith [hs.2, hpow N]
    exact_mod_cast h1.trans h2
  have hp_mem : ∀ N, (k N : ℝ) * T / 2 ^ N ∈ Set.Icc 0 T := fun N =>
    ⟨by positivity, by
      rw [div_le_iff₀ (hpow N)]
      have : (k N : ℝ) ≤ 2 ^ N := by exact_mod_cast hk2 N
      nlinarith⟩
  have hconv : Tendsto (fun N => (k N : ℝ) * T / 2 ^ N) atTop (𝓝 s) := by
    have h0 : Tendsto (fun N : ℕ => T / 2 ^ N) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul T
      simpa [div_eq_mul_inv, one_div, inv_pow] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N => s - T / 2 ^ N) (h := fun _ => s) ?_
      tendsto_const_nhds (fun N => ?_) hkle
    · simpa using (tendsto_const_nhds (x := s)).sub h0
    · have := hklt N
      linarith
  have hb : Tendsto (fun N => b ((k N : ℝ) * T / 2 ^ N)) atTop (𝓝 (b s)) := by
    have := (hc s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hconv, Filter.Eventually.of_forall hp_mem⟩)
    exact this
  have hl : Tendsto (fun N => ENNReal.ofReal |b ((k N : ℝ) * T / 2 ^ N)|) atTop (𝓝 (ENNReal.ofReal |b s|)) :=
    (ENNReal.tendsto_ofReal hb.abs)
  refine le_of_tendsto' hl fun N => ?_
  refine (ENNReal.ofReal_le_ofReal (abs_grid_le b hb0 T N (k N) (hk2 N))).trans ?_
  exact le_iSup (fun N : ℕ => ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), Dn b T n)) N

end Phi44.Proofs.DynExist
