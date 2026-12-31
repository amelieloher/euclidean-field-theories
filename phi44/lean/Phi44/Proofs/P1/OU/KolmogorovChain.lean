module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic chaining for Kolmogorov's tightness criterion

Deterministic half of the proof of tightness in `C([0,∞), E)` (Theorem D, Step 1, paper line 4945):
if the increments of a continuous path over the dyadic grid of mesh `2⁻ᵐ` in `[0,T]` are at most
`(9/10)ᵐ` for all `m ≥ N`, then its increments over times at distance at most `2⁻ᵐ` are at most
`19 (9/10)ᵐ`, for all `m ≥ N`.
-/

open Filter Topology
open scoped NNReal

namespace Phi44.Proofs

variable {E : Type*} [PseudoMetricSpace E]

/-- The dyadic grid point of level `k` at or below `t`. -/
private noncomputable def dyd (k : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k

private theorem dyd_le (k : ℕ) (t : ℝ≥0) : dyd k t ≤ t := by
  unfold dyd
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private theorem le_dyd_add (k : ℕ) (t : ℝ≥0) : t ≤ dyd k t + (1 / 2) ^ k := by
  unfold dyd
  have h2 : t * 2 ^ k ≤ (⌊t * 2 ^ k⌋₊ : ℝ≥0) + 1 := (Nat.lt_floor_add_one (t * 2 ^ k)).le
  have h3 : (0 : ℝ≥0) < 2 ^ k := by positivity
  calc t = t * 2 ^ k / 2 ^ k := by field_simp
    _ ≤ ((⌊t * 2 ^ k⌋₊ : ℝ≥0) + 1) / 2 ^ k := by gcongr
    _ = _ := by rw [add_div, one_div_pow, one_div]

private theorem dyd_tendsto (t : ℝ≥0) : Tendsto (fun k => dyd k t) atTop (𝓝 t) := by
  have hg : Tendsto (fun k : ℕ => (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hlow : Tendsto (fun k : ℕ => t - (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun k => tsub_le_iff_right.mpr (le_dyd_add k t)) (fun k => dyd_le k t)

/-- floor index at the next level -/
private theorem floor_succ (k : ℕ) (t : ℝ≥0) :
    ⌊t * 2 ^ (k + 1)⌋₊ = 2 * ⌊t * 2 ^ k⌋₊ ∨ ⌊t * 2 ^ (k + 1)⌋₊ = 2 * ⌊t * 2 ^ k⌋₊ + 1 := by
  have h1 : (⌊t * 2 ^ k⌋₊ : ℝ≥0) ≤ t * 2 ^ k := Nat.floor_le (by positivity)
  have h2 : t * 2 ^ k < (⌊t * 2 ^ k⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one _
  have h3 : 2 * ⌊t * 2 ^ k⌋₊ ≤ ⌊t * 2 ^ (k + 1)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc 2 * (⌊t * 2 ^ k⌋₊ : ℝ≥0) ≤ 2 * (t * 2 ^ k) := by gcongr
      _ = t * 2 ^ (k + 1) := by ring
  have h4 : ⌊t * 2 ^ (k + 1)⌋₊ < 2 * ⌊t * 2 ^ k⌋₊ + 2 := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    calc t * 2 ^ (k + 1) = 2 * (t * 2 ^ k) := by ring
      _ < 2 * ((⌊t * 2 ^ k⌋₊ : ℝ≥0) + 1) := by gcongr
      _ = 2 * (⌊t * 2 ^ k⌋₊ : ℝ≥0) + 2 := by ring
  omega

variable {p : ℝ≥0 → E} {T N : ℕ}

/-- hypothesis of the chaining lemma: increments over the grid of every level `m ≥ N` inside `[0,T]`
are at most `(9/10)ᵐ`. -/
private def GridSmall (p : ℝ≥0 → E) (T N : ℕ) : Prop :=
  ∀ m ≥ N, ∀ j : ℕ, j + 1 ≤ T * 2 ^ m →
    dist (p (((j + 1 : ℕ) : ℝ≥0) / 2 ^ m)) (p ((j : ℝ≥0) / 2 ^ m)) ≤ (9 / 10 : ℝ) ^ m

private theorem dyd_step (hg : GridSmall p T N) {k : ℕ} (hk : N ≤ k + 1) {t : ℝ≥0} (ht : t ≤ T) :
    dist (p (dyd (k + 1) t)) (p (dyd k t)) ≤ (9 / 10 : ℝ) ^ (k + 1) := by
  rcases floor_succ k t with h | h
  · have : dyd (k + 1) t = dyd k t := by
      unfold dyd
      rw [h]
      push_cast
      rw [pow_succ]
      field_simp
    rw [this, dist_self]; positivity
  · have h5 : dyd k t = ((2 * ⌊t * 2 ^ k⌋₊ : ℕ) : ℝ≥0) / 2 ^ (k + 1) := by
      unfold dyd
      push_cast
      rw [pow_succ]
      field_simp
    have h6 : dyd (k + 1) t = ((2 * ⌊t * 2 ^ k⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ (k + 1) := by
      unfold dyd
      rw [h]
    rw [h5, h6]
    refine hg (k + 1) hk (2 * ⌊t * 2 ^ k⌋₊) ?_
    rw [← h]
    have : (⌊t * 2 ^ (k + 1)⌋₊ : ℝ≥0) ≤ T * 2 ^ (k + 1) :=
      (Nat.floor_le (by positivity)).trans (by gcongr)
    exact_mod_cast this

private theorem dyd_chain (hg : GridSmall p T N) {n : ℕ} (hn : N ≤ n) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ k : ℕ, dist (p (dyd (n + k) t)) (p (dyd n t)) ≤ 9 * ((9 / 10 : ℝ) ^ n - (9 / 10) ^ (n + k)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := dyd_step hg (k := n + k) (by omega) ht
    calc dist (p (dyd (n + (k + 1)) t)) (p (dyd n t))
        ≤ dist (p (dyd (n + k + 1) t)) (p (dyd (n + k) t)) + dist (p (dyd (n + k) t)) (p (dyd n t)) :=
          dist_triangle _ _ _
      _ ≤ (9 / 10 : ℝ) ^ (n + k + 1) + 9 * ((9 / 10 : ℝ) ^ n - (9 / 10) ^ (n + k)) := add_le_add h1 ih
      _ = 9 * ((9 / 10 : ℝ) ^ n - (9 / 10) ^ (n + (k + 1))) := by
        rw [← add_assoc]; ring

/-- A continuous path is within `9 (9/10)ⁿ` of its dyadic approximation of level `n`. -/
private theorem dist_dyd_le (hc : Continuous p) (hg : GridSmall p T N) {n : ℕ}
    (hn : N ≤ n) {t : ℝ≥0} (ht : t ≤ T) :
    dist (p t) (p (dyd n t)) ≤ 9 * (9 / 10 : ℝ) ^ n := by
  have hT : Tendsto (fun k => p (dyd (n + k) t)) atTop (𝓝 (p t)) :=
    ((hc.tendsto t).comp (dyd_tendsto t)).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id)
  have hd : Tendsto (fun k => dist (p (dyd (n + k) t)) (p (dyd n t))) atTop
      (𝓝 (dist (p t) (p (dyd n t)))) := hT.dist tendsto_const_nhds
  refine le_of_tendsto hd (Eventually.of_forall fun k => ?_)
  have := dyd_chain hg hn ht k
  have h0 : (0 : ℝ) ≤ (9 / 10) ^ (n + k) := by positivity
  linarith

/-- **Chaining lemma.** Grid increments at levels `≥ N` bounded by `(9/10)ᵐ` give the increment bound
`19 (9/10)ᵐ` for all times at distance at most `2⁻ᵐ`, `m ≥ N`. -/
public theorem ou_modulus_of_grid (hc : Continuous p)
    (hg : ∀ m ≥ N, ∀ j : ℕ, j + 1 ≤ T * 2 ^ m →
      dist (p (((j + 1 : ℕ) : ℝ≥0) / 2 ^ m)) (p ((j : ℝ≥0) / 2 ^ m)) ≤ (9 / 10 : ℝ) ^ m)
    {m : ℕ} (hm : N ≤ m) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (hd : t ≤ s + (1 / 2) ^ m) :
    dist (p s) (p t) ≤ 19 * (9 / 10 : ℝ) ^ m := by
  have hg' : GridSmall p T N := hg
  have hs : s ≤ T := hst.trans ht
  have hps := dist_dyd_le hc hg' hm hs
  have hpt := dist_dyd_le hc hg' hm ht
  have hmid : dist (p (dyd m s)) (p (dyd m t)) ≤ (9 / 10 : ℝ) ^ m := by
    have hfl1 : ⌊s * 2 ^ m⌋₊ ≤ ⌊t * 2 ^ m⌋₊ := Nat.floor_mono (by gcongr)
    have hfl2 : ⌊t * 2 ^ m⌋₊ ≤ ⌊s * 2 ^ m⌋₊ + 1 := by
      rw [← Nat.floor_add_one (by positivity)]
      apply Nat.floor_mono
      calc t * 2 ^ m ≤ (s + (1 / 2) ^ m) * 2 ^ m := by gcongr
        _ = s * 2 ^ m + 1 := by rw [add_mul, ← mul_pow]; norm_num
    rcases Nat.eq_or_lt_of_le hfl1 with h | h
    · unfold dyd; rw [h]; simp; positivity
    · have h' : ⌊t * 2 ^ m⌋₊ = ⌊s * 2 ^ m⌋₊ + 1 := by omega
      have := hg m hm (⌊s * 2 ^ m⌋₊) (by
        rw [← h']
        have : (⌊t * 2 ^ m⌋₊ : ℝ≥0) ≤ T * 2 ^ m := (Nat.floor_le (by positivity)).trans (by gcongr)
        exact_mod_cast this)
      unfold dyd
      rw [h', dist_comm]
      exact this
  calc dist (p s) (p t)
      ≤ dist (p s) (p (dyd m s)) + dist (p (dyd m s)) (p (dyd m t)) + dist (p (dyd m t)) (p t) :=
        dist_triangle4 _ _ _ _
    _ ≤ 9 * (9 / 10 : ℝ) ^ m + (9 / 10 : ℝ) ^ m + 9 * (9 / 10 : ℝ) ^ m := by
        rw [dist_comm (p (dyd m t))]
        gcongr
    _ = 19 * (9 / 10 : ℝ) ^ m := by ring

end Phi44.Proofs
