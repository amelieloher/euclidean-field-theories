module

public import KPZ.Defs.SHF.Polymer
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic chaining for paths on `[a, c]` (for the Kolmogorov–Chentsov tightness criterion)

Deterministic part of the criterion of Kolmogorov and Chentsov used in Step 2 of the proof of
Theorem E(a) (`paper-shf/sections/07-polymer.tex:52-56`, [Kallenberg, Corollary 16.9]).

`dyad a c n j = a + j (c - a)/2ⁿ` are the dyadic times of `[a, c]`, and `dyadIdx a c n t` is the
index of the dyadic time of level `n` at or below `t`. If the increments of a continuous `f` over
the dyadic intervals of every level `n ≥ m` are at most `rⁿ` (`0 ≤ r < 1`), then
`|f(t) - f(s)| ≤ rᵐ + 2 r^{m+1}/(1-r)` whenever `|t - s| ≤ (c - a)/2ᵐ` (`dist_le_of_dyadic`), and
`|f(t) - f(a)| ≤ 2ᵐ rᵐ + r^{m+1}/(1-r)` on `[a, c]` (`dist_start_le_of_dyadic`).
-/

@[expose] public noncomputable section

open Filter Topology Set

namespace KPZ.SHF.PolymerConstruct

variable {a c : ℝ}

/-- The dyadic time `a + j (c - a) / 2ⁿ`. -/
def dyad (a c : ℝ) (n j : ℕ) : ℝ := a + j * (c - a) / 2 ^ n

/-- The index of the dyadic time of level `n` at or below `t`. -/
def dyadIdx (a c : ℝ) (n : ℕ) (t : ℝ) : ℕ := ⌊(t - a) * 2 ^ n / (c - a)⌋₊

theorem dyad_zero (n : ℕ) : dyad a c n 0 = a := by simp [dyad]

theorem dyad_two_mul (n j : ℕ) : dyad a c (n + 1) (2 * j) = dyad a c n j := by
  simp only [dyad, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

theorem dyad_succ_sub (n j : ℕ) : dyad a c n (j + 1) - dyad a c n j = (c - a) / 2 ^ n := by
  simp only [dyad, Nat.cast_add, Nat.cast_one]
  ring

theorem dyad_mem (hac : a < c) {n j : ℕ} (hj : j ≤ 2 ^ n) : dyad a c n j ∈ Icc a c := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hca : 0 < c - a := sub_pos.2 hac
  have hj' : (j : ℝ) ≤ 2 ^ n := by exact_mod_cast hj
  constructor
  · have : 0 ≤ (j : ℝ) * (c - a) / 2 ^ n := by positivity
    simp only [dyad]
    linarith
  · have : (j : ℝ) * (c - a) / 2 ^ n ≤ c - a := by
      rw [div_le_iff₀ hp]
      nlinarith
    simp only [dyad]
    linarith

section idx

variable (hac : a < c) {t : ℝ}
include hac

theorem dyadIdx_nonneg_arg (ht : a ≤ t) (n : ℕ) : 0 ≤ (t - a) * 2 ^ n / (c - a) :=
  div_nonneg (mul_nonneg (by linarith) (by positivity)) (sub_pos.2 hac).le

theorem dyad_dyadIdx_le (ht : a ≤ t) (n : ℕ) : dyad a c n (dyadIdx a c n t) ≤ t := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hca : 0 < c - a := sub_pos.2 hac
  have hfl := Nat.floor_le (dyadIdx_nonneg_arg hac ht n)
  rw [le_div_iff₀ hca] at hfl
  simp only [dyad, dyadIdx]
  have : (⌊(t - a) * 2 ^ n / (c - a)⌋₊ : ℝ) * (c - a) / 2 ^ n ≤ t - a := by
    rw [div_le_iff₀ hp]
    linarith
  linarith

theorem lt_dyad_dyadIdx_add (n : ℕ) :
    t < dyad a c n (dyadIdx a c n t) + (c - a) / 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hca : 0 < c - a := sub_pos.2 hac
  have hfl := Nat.lt_floor_add_one ((t - a) * 2 ^ n / (c - a))
  rw [div_lt_iff₀ hca] at hfl
  simp only [dyad, dyadIdx]
  have : t - a < ((⌊(t - a) * 2 ^ n / (c - a)⌋₊ : ℝ) * (c - a) + (c - a)) / 2 ^ n := by
    rw [lt_div_iff₀ hp]
    linarith
  rw [add_div] at this
  linarith

theorem dyadIdx_le (ht : t ≤ c) (n : ℕ) : dyadIdx a c n t ≤ 2 ^ n := by
  have hca : 0 < c - a := sub_pos.2 hac
  have hle : (t - a) * 2 ^ n / (c - a) ≤ (2 ^ n : ℕ) := by
    rw [div_le_iff₀ hca]
    push_cast
    nlinarith [pow_pos (two_pos (α := ℝ)) n]
  exact (Nat.floor_le_floor hle).trans (Nat.floor_natCast _).le

theorem dyadIdx_succ (ht : a ≤ t) (n : ℕ) :
    dyadIdx a c (n + 1) t = 2 * dyadIdx a c n t ∨
      dyadIdx a c (n + 1) t = 2 * dyadIdx a c n t + 1 := by
  set x := (t - a) * 2 ^ n / (c - a) with hx
  have hx0 : 0 ≤ x := dyadIdx_nonneg_arg hac ht n
  have h2 : (t - a) * 2 ^ (n + 1) / (c - a) = 2 * x := by
    rw [hx, pow_succ]
    ring
  simp only [dyadIdx, h2, ← hx]
  set k := ⌊x⌋₊ with hk
  have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hk2 : x < k + 1 := Nat.lt_floor_add_one x
  by_cases hhalf : x < k + 1 / 2
  · left
    rw [Nat.floor_eq_iff (by linarith)]
    push_cast
    constructor <;> linarith
  · right
    rw [Nat.floor_eq_iff (by linarith)]
    push_cast
    constructor <;> linarith

theorem dyadIdx_le_add_one {s : ℝ} (hs : a ≤ s) {m : ℕ}
    (hδ : t - s ≤ (c - a) / 2 ^ m) : dyadIdx a c m t ≤ dyadIdx a c m s + 1 := by
  have hca : 0 < c - a := sub_pos.2 hac
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hle : (t - a) * 2 ^ m / (c - a) ≤ (s - a) * 2 ^ m / (c - a) + 1 := by
    rw [div_add_one hca.ne', div_le_div_iff_of_pos_right hca]
    rw [le_div_iff₀ hp] at hδ
    nlinarith
  calc dyadIdx a c m t ≤ ⌊(s - a) * 2 ^ m / (c - a) + 1⌋₊ := Nat.floor_le_floor hle
    _ = dyadIdx a c m s + 1 := Nat.floor_add_one (dyadIdx_nonneg_arg hac hs m)

theorem tendsto_dyad_dyadIdx (ht : a ≤ t) :
    Tendsto (fun n => dyad a c n (dyadIdx a c n t)) atTop (𝓝 t) := by
  have hca : 0 < c - a := sub_pos.2 hac
  have hlim : Tendsto (fun n : ℕ => t - (c - a) / 2 ^ n) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ => (c - a) / 2 ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (c - a)
      simpa [div_eq_mul_inv] using this
    simpa using (tendsto_const_nhds (x := t)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun n => ?_)
    (fun n => dyad_dyadIdx_le hac ht n)
  have := lt_dyad_dyadIdx_add (t := t) hac n
  simp only
  linarith

end idx

/-! ### Chaining -/

section chain

variable (hac : a < c) {f : ℝ → Plane} {r : ℝ}
include hac

/-- One step of the chain: the dyadic points below `t` at the levels `n` and `n + 1` are equal
or adjacent at level `n + 1`. -/
theorem dist_dyadIdx_succ_le {t : ℝ} (ht : t ∈ Icc a c) (n : ℕ) {l : ℝ} (hl : 0 ≤ l)
    (hf : ∀ j < 2 ^ (n + 1), dist (f (dyad a c (n + 1) j)) (f (dyad a c (n + 1) (j + 1))) ≤ l) :
    dist (f (dyad a c n (dyadIdx a c n t))) (f (dyad a c (n + 1) (dyadIdx a c (n + 1) t))) ≤
      l := by
  rcases dyadIdx_succ hac ht.1 n with h2 | h2
  · rw [h2, dyad_two_mul, dist_self]
    exact hl
  · have hle := dyadIdx_le hac ht.2 (n + 1)
    rw [h2] at hle ⊢
    rw [← dyad_two_mul (a := a) (c := c) n (dyadIdx a c n t)]
    exact hf _ (by omega)

theorem dist_dyadIdx_le_of_le {t : ℝ} (ht : t ∈ Icc a c) (hr0 : 0 ≤ r) (hr1 : r < 1) {m : ℕ}
    (hf : ∀ n ≥ m, ∀ j < 2 ^ n, dist (f (dyad a c n j)) (f (dyad a c n (j + 1))) ≤ r ^ n)
    (k : ℕ) :
    dist (f (dyad a c m (dyadIdx a c m t))) (f (dyad a c (m + k) (dyadIdx a c (m + k) t))) ≤
      r ^ (m + 1) * (1 - r ^ k) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := dist_dyadIdx_succ_le hac ht (m + k) (pow_nonneg hr0 _)
      (hf (m + k + 1) (by omega))
    calc _ ≤ dist (f (dyad a c m (dyadIdx a c m t)))
          (f (dyad a c (m + k) (dyadIdx a c (m + k) t))) +
          dist (f (dyad a c (m + k) (dyadIdx a c (m + k) t)))
            (f (dyad a c (m + k + 1) (dyadIdx a c (m + k + 1) t))) := dist_triangle _ _ _
      _ ≤ r ^ (m + 1) * (1 - r ^ k) / (1 - r) + r ^ (m + k + 1) := add_le_add ih hstep
      _ = r ^ (m + 1) * (1 - r ^ (k + 1)) / (1 - r) := by
        field_simp
        ring

theorem dist_dyadIdx_le_lim (hfc : Continuous f) {t : ℝ} (ht : t ∈ Icc a c) (hr0 : 0 ≤ r)
    (hr1 : r < 1) {m : ℕ}
    (hf : ∀ n ≥ m, ∀ j < 2 ^ n, dist (f (dyad a c n j)) (f (dyad a c n (j + 1))) ≤ r ^ n) :
    dist (f (dyad a c m (dyadIdx a c m t))) (f t) ≤ r ^ (m + 1) / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hlim : Tendsto (fun k => dist (f (dyad a c m (dyadIdx a c m t)))
      (f (dyad a c (m + k) (dyadIdx a c (m + k) t)))) atTop
      (𝓝 (dist (f (dyad a c m (dyadIdx a c m t))) (f t))) := by
    refine tendsto_const_nhds.dist ((hfc.tendsto t).comp ?_)
    exact (tendsto_dyad_dyadIdx hac ht.1).comp
      (tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => by omega⟩)
  refine le_of_tendsto' hlim fun k => (dist_dyadIdx_le_of_le hac ht hr0 hr1 hf k).trans ?_
  have : 0 ≤ r ^ (m + 1) * r ^ k := by positivity
  rw [div_le_div_iff_of_pos_right h1r]
  nlinarith

/-- **Dyadic chaining.** If the increments of `f` over the dyadic intervals of every level
`n ≥ m` are at most `rⁿ`, then `|f t - f s| ≤ rᵐ + 2 r^{m+1}/(1-r)` for `|t - s| ≤ (c-a)/2ᵐ`. -/
theorem dist_le_of_dyadic (hfc : Continuous f) (hr0 : 0 ≤ r) (hr1 : r < 1) {m : ℕ}
    (hf : ∀ n ≥ m, ∀ j < 2 ^ n, dist (f (dyad a c n j)) (f (dyad a c n (j + 1))) ≤ r ^ n)
    {s t : ℝ} (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) (hst : |t - s| ≤ (c - a) / 2 ^ m) :
    dist (f s) (f t) ≤ r ^ m + 2 * (r ^ (m + 1) / (1 - r)) := by
  -- reduce to `s ≤ t`
  wlog hle : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this ht hs (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have hδ : t - s ≤ (c - a) / 2 ^ m := (le_abs_self _).trans hst
  have hidx := dyadIdx_le_add_one hac hs.1 hδ
  have hmid : dist (f (dyad a c m (dyadIdx a c m s))) (f (dyad a c m (dyadIdx a c m t))) ≤
      r ^ m := by
    have hst' : dyadIdx a c m s ≤ dyadIdx a c m t := by
      unfold dyadIdx
      apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_right _ (sub_pos.2 hac).le
      have : (0 : ℝ) < 2 ^ m := by positivity
      nlinarith
    rcases Nat.eq_or_lt_of_le hst' with heq | hlt
    · rw [heq, dist_self]
      positivity
    · have heq : dyadIdx a c m t = dyadIdx a c m s + 1 := by omega
      rw [heq]
      have hle' := dyadIdx_le hac ht.2 m
      exact hf m le_rfl _ (by omega)
  calc dist (f s) (f t) ≤ dist (f s) (f (dyad a c m (dyadIdx a c m s))) +
        dist (f (dyad a c m (dyadIdx a c m s))) (f (dyad a c m (dyadIdx a c m t))) +
        dist (f (dyad a c m (dyadIdx a c m t))) (f t) := dist_triangle4 _ _ _ _
    _ ≤ r ^ (m + 1) / (1 - r) + r ^ m + r ^ (m + 1) / (1 - r) := by
      gcongr
      · rw [dist_comm]
        exact dist_dyadIdx_le_lim hac hfc hs hr0 hr1 hf
      · exact dist_dyadIdx_le_lim hac hfc ht hr0 hr1 hf
    _ = r ^ m + 2 * (r ^ (m + 1) / (1 - r)) := by ring

/-- The distance from the start: `|f t - f a| ≤ 2ᵐ rᵐ + r^{m+1}/(1-r)` on `[a, c]`. -/
theorem dist_start_le_of_dyadic (hfc : Continuous f) (hr0 : 0 ≤ r) (hr1 : r < 1) {m : ℕ}
    (hf : ∀ n ≥ m, ∀ j < 2 ^ n, dist (f (dyad a c n j)) (f (dyad a c n (j + 1))) ≤ r ^ n)
    {t : ℝ} (ht : t ∈ Icc a c) :
    dist (f a) (f t) ≤ 2 ^ m * r ^ m + r ^ (m + 1) / (1 - r) := by
  have hsteps : ∀ k ≤ 2 ^ m, dist (f a) (f (dyad a c m k)) ≤ k * r ^ m := by
    intro k hk
    induction k with
    | zero => simp [dyad_zero]
    | succ k ih =>
      calc dist (f a) (f (dyad a c m (k + 1))) ≤ dist (f a) (f (dyad a c m k)) +
            dist (f (dyad a c m k)) (f (dyad a c m (k + 1))) := dist_triangle _ _ _
        _ ≤ k * r ^ m + r ^ m := add_le_add (ih (by omega)) (hf m le_rfl k (by omega))
        _ = ((k + 1 : ℕ) : ℝ) * r ^ m := by push_cast; ring
  have hk := dyadIdx_le hac ht.2 m
  calc dist (f a) (f t) ≤ dist (f a) (f (dyad a c m (dyadIdx a c m t))) +
        dist (f (dyad a c m (dyadIdx a c m t))) (f t) := dist_triangle _ _ _
    _ ≤ 2 ^ m * r ^ m + r ^ (m + 1) / (1 - r) := by
      gcongr
      · refine (hsteps _ hk).trans ?_
        gcongr
        exact_mod_cast hk
      · exact dist_dyadIdx_le_lim hac hfc ht hr0 hr1 hf

end chain

end KPZ.SHF.PolymerConstruct
