module

public import KPZ.Proofs.SHF.Fluctuations.Removal.Chain
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Removals at the ends (Lemma 6.1, the consequences)

Source: `paper-shf/sections/06-fluctuations.tex:15` (the last two sentences of Lemma 6.1 `l.rem`)
and `06-fluctuations.tex:21-23` (second paragraph of its proof).

* For `0 < b < 1` and `t - s ≥ 2`, the interval `(s+b, s+1)` is removed in `k + 1 ≤ 1 + log(1/b)`
  steps, where `3^k b < 1 ≤ 3^{k+1} b`: the intervals `[3^j b, 3^{j+1} b]` (`j < k`), the middle
  halves of `[0, 4·3^j b]`, and then `[3^k b, 1]`, the middle half of
  `[(3b'-1)/2, (3-b')/2] ⊆ [0, 3/2]` with `b' = 3^k b` (all relative to `s`). The same at the
  other end (`left_small`, `right_small`).
* For `b > 1` and `t - s ≥ 2b`, the interval `(s+1, s+b)` is removed in `⌈b⌉ ≤ 2b` pieces of
  equal length `(b-1)/⌈b⌉ < 1`, each the middle half of an interval contained in
  `[s, s+2b] ⊆ [s, t]` (`left_large`, `right_large`).

The paper takes `3^k b ≤ 1 < 3^{k+1} b` and a last step only if `3^k b < 1`; the strict choice
`3^k b < 1 ≤ 3^{k+1} b` always has a last step and gives the same count.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.RemovalChain

/-- `k` with `3^k b < 1 ≤ 3^{k+1} b`, for `0 < b < 1`. -/
theorem exists_pow_three {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ k : ℕ, (3 : ℝ) ^ k * b < 1 ∧ 1 ≤ (3 : ℝ) ^ (k + 1) * b := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ (3 : ℝ) ^ m * b := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / b) (by norm_num : (1 : ℝ) < 3)
    exact ⟨m, ((div_lt_iff₀ hb0).1 hm).le⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, pow_zero, one_mul] at this
    linarith
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    exact not_le.1 this
  · rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
    exact Nat.find_spec hex

/-- If `3^k b < 1` then `k ≤ log(1/b)`. -/
theorem nat_le_log {b : ℝ} (hb0 : 0 < b) {k : ℕ} (hk : (3 : ℝ) ^ k * b < 1) :
    (k : ℝ) ≤ Real.log (1 / b) := by
  have h3 : (3 : ℝ) ^ k < 1 / b := by rw [lt_div_iff₀ hb0]; exact hk
  have hlog := Real.log_lt_log (by positivity) h3
  rw [Real.log_pow] at hlog
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact Real.exp_one_lt_three.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

variable {η : Mollifier} {V' d v : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {μ : Measure (Plane × Plane)}
  [IsProbabilityMeasure μ]

/-- A chain of `k + 1` removals whose intervals cover `[c, e]` removes `(c, e)`. -/
theorem chain_Ioo (hV' : 1 ≤ V') (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I) {s t : ℝ} (hst : s < t)
    (x y : ℕ → ℝ) {p : ℝ} (hp : 1 ≤ p) (k : ℕ) {c e : ℝ}
    (hs : ∀ j ≤ k, s ≤ x j - (y j - x j) / 2) (hxy : ∀ j ≤ k, x j < y j)
    (ht : ∀ j ≤ k, y j + (y j - x j) / 2 ≤ t) (h2 : ∀ j ≤ k, y j - x j ≤ 2)
    (hU : ⋃ j ∈ Finset.range (k + 1), Icc (x j) (y j) = Icc c e) :
    eLpNorm (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ Ioo c e) s t μ ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((k + 1) * oneConst η V' p) := by
  have h := chain (μ := μ) (η := η) hV' hW hξ hI hIb hst x y hp (k + 1)
    (fun j hj => hs j (by omega)) (fun j hj => hxy j (by omega)) (fun j hj => ht j (by omega))
    (fun j hj => h2 j (by omega))
  have hr : removed I x y (k + 1) = I \ Icc c e := by
    rw [removed_eq, hU]
  rw [hr, gainOf_diff_Icc hW hI] at h
  push_cast at h
  exact h

/-- `(k + 1) C ≤ C (1 + log(1/b))` for `3^k b < 1`. -/
theorem small_count {b C : ℝ} (hb0 : 0 < b) (hC : 0 ≤ C) {k : ℕ} (hk : (3 : ℝ) ^ k * b < 1) :
    ((k : ℝ) + 1) * C ≤ C * (1 + Real.log (1 / b)) := by
  have := nat_le_log hb0 hk
  nlinarith

/-- **Removing `(s+b, s+1)`, `0 < b < 1`**, changes the gain by `C(p) (1 + log(1/b))`. -/
theorem left_small (hV' : 1 ≤ V') (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I) {s t : ℝ} (hst : s + 2 ≤ t)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ Ioo (s + b) (s + 1)) s t μ ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (oneConst η V' p * (1 + Real.log (1 / b))) := by
  obtain ⟨k, hk, hk'⟩ := exists_pow_three hb0 hb1
  set x : ℕ → ℝ := fun j => s + 3 ^ j * b with hx
  set y : ℕ → ℝ := fun j => if j < k then s + 3 ^ (j + 1) * b else s + 1 with hy
  have hpow : ∀ j, j < k → (3 : ℝ) ^ (j + 1) * b < 1 := fun j hj =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) hb0.le) hk
  have hlt : ∀ j < k, y j = s + 3 * (3 ^ j * b) := fun j hj => by
    simp only [hy, hj, ↓reduceIte]; ring
  have heq : y k = s + 1 := by simp only [hy, lt_irrefl, ↓reduceIte]
  have hk3 : 1 ≤ 3 * (3 ^ k * b) := by rw [pow_succ] at hk'; linarith
  have hu : ∀ j, 0 < (3 : ℝ) ^ j * b := fun j => by positivity
  have hcase : ∀ j ≤ k, (j < k ∧ y j = s + 3 * (3 ^ j * b) ∧ 3 * (3 ^ j * b) < 1) ∨
      (j = k ∧ y j = s + 1) := fun j hj => by
    rcases lt_or_eq_of_le hj with h | rfl
    · refine Or.inl ⟨h, hlt j h, ?_⟩
      have := hpow j h; rw [pow_succ] at this; linarith
    · exact Or.inr ⟨rfl, heq⟩
  refine (chain_Ioo (μ := μ) (η := η) hV' hW hξ hI hIb (by linarith) x y hp k ?_ ?_ ?_ ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal (small_count hb0 (oneConst_pos η V' p).le hk))
  · intro j hj
    rcases hcase j hj with ⟨_, h1, _⟩ | ⟨rfl, h1⟩ <;> simp only [hx, h1] <;> linarith [hu j]
  · intro j hj
    rcases hcase j hj with ⟨_, h1, _⟩ | ⟨rfl, h1⟩ <;> simp only [hx, h1] <;> linarith [hu j]
  · intro j hj
    rcases hcase j hj with ⟨_, h1, h3⟩ | ⟨rfl, h1⟩ <;> simp only [hx, h1] <;> linarith [hu j]
  · intro j hj
    rcases hcase j hj with ⟨_, h1, h3⟩ | ⟨rfl, h1⟩ <;> simp only [hx, h1] <;> linarith [hu j]
  · rw [biUnion_Icc_chain x y k]
    · simp only [hx, heq, pow_zero, one_mul]
    · intro j hj
      rcases hcase j hj with ⟨_, h1, _⟩ | ⟨rfl, h1⟩ <;> simp only [hx, h1] <;> linarith [hu j]
    · intro j hj
      rw [hlt j hj]; simp only [hx, pow_succ]; ring

/-- **Removing `(t-1, t-b)`, `0 < b < 1`**, changes the gain by `C(p) (1 + log(1/b))`. -/
theorem right_small (hV' : 1 ≤ V') (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I) {s t : ℝ} (hst : s + 2 ≤ t)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ Ioo (t - 1) (t - b)) s t μ ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (oneConst η V' p * (1 + Real.log (1 / b))) := by
  obtain ⟨k, hk, hk'⟩ := exists_pow_three hb0 hb1
  set y : ℕ → ℝ := fun j => t - 3 ^ j * b with hy
  set x : ℕ → ℝ := fun j => if j < k then t - 3 ^ (j + 1) * b else t - 1 with hx
  have hpow : ∀ j, j < k → (3 : ℝ) ^ (j + 1) * b < 1 := fun j hj =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) hb0.le) hk
  have hlt : ∀ j < k, x j = t - 3 * (3 ^ j * b) := fun j hj => by
    simp only [hx, hj, ↓reduceIte]; ring
  have heq : x k = t - 1 := by simp only [hx, lt_irrefl, ↓reduceIte]
  have hk3 : 1 ≤ 3 * (3 ^ k * b) := by rw [pow_succ] at hk'; linarith
  have hu : ∀ j, 0 < (3 : ℝ) ^ j * b := fun j => by positivity
  have hcase : ∀ j ≤ k, (j < k ∧ x j = t - 3 * (3 ^ j * b) ∧ 3 * (3 ^ j * b) < 1) ∨
      (j = k ∧ x j = t - 1) := fun j hj => by
    rcases lt_or_eq_of_le hj with h | rfl
    · refine Or.inl ⟨h, hlt j h, ?_⟩
      have := hpow j h; rw [pow_succ] at this; linarith
    · exact Or.inr ⟨rfl, heq⟩
  refine (chain_Ioo (μ := μ) (η := η) hV' hW hξ hI hIb (by linarith) x y hp k ?_ ?_ ?_ ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal (small_count hb0 (oneConst_pos η V' p).le hk))
  · intro j hj
    rcases hcase j hj with ⟨_, h1, h3⟩ | ⟨rfl, h1⟩ <;> simp only [hy, h1] <;> linarith [hu j]
  · intro j hj
    rcases hcase j hj with ⟨_, h1, _⟩ | ⟨rfl, h1⟩ <;> simp only [hy, h1] <;> linarith [hu j]
  · intro j hj
    rcases hcase j hj with ⟨_, h1, _⟩ | ⟨rfl, h1⟩ <;> simp only [hy, h1] <;> linarith [hu j]
  · intro j hj
    rcases hcase j hj with ⟨_, h1, h3⟩ | ⟨rfl, h1⟩ <;> simp only [hy, h1] <;> linarith [hu j]
  · rw [biUnion_Icc_chain_rev x y k]
    · simp only [hy, heq, pow_zero, one_mul]
    · intro j hj
      rcases hcase j hj with ⟨_, h1, _⟩ | ⟨rfl, h1⟩ <;> simp only [hy, h1] <;> linarith [hu j]
    · intro j hj
      rw [hlt j hj]; simp only [hy, pow_succ]; ring

/-- The number of pieces for `b > 1`: `⌈b⌉ ≥ 1`, `⌈b⌉ ≤ 2b`, and the piece length is `< 1`. -/
theorem large_count {b : ℝ} (hb : 1 < b) :
    1 ≤ ⌈b⌉₊ ∧ (⌈b⌉₊ : ℝ) ≤ 2 * b ∧ 0 < (b - 1) / ⌈b⌉₊ ∧ (b - 1) / ⌈b⌉₊ ≤ 1 := by
  have h1 : 1 ≤ ⌈b⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have hn : (0 : ℝ) < ⌈b⌉₊ := by exact_mod_cast h1
  have hle : b ≤ ⌈b⌉₊ := Nat.le_ceil b
  have hlt : (⌈b⌉₊ : ℝ) < b + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨h1, by linarith, div_pos (by linarith) hn, ?_⟩
  rw [div_le_one hn]; linarith

/-- **Removing `(s+1, s+b)`, `b > 1`**, changes the gain by `2 C(p) b`. -/
theorem left_large (hV' : 1 ≤ V') (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I) {s t b : ℝ} (hb : 1 < b)
    (hst : s + 2 * b ≤ t) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ Ioo (s + 1) (s + b)) s t μ ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (oneConst η V' p * (2 * b)) := by
  obtain ⟨h1, h2b, hℓ0, hℓ1⟩ := large_count hb
  obtain ⟨m, hm⟩ : ∃ m, ⌈b⌉₊ = m + 1 := ⟨⌈b⌉₊ - 1, by omega⟩
  rw [hm] at h2b hℓ0 hℓ1
  set ℓ := (b - 1) / ((m + 1 : ℕ) : ℝ) with hℓ
  have hnℓ : ((m + 1 : ℕ) : ℝ) * ℓ = b - 1 := by
    rw [hℓ]; field_simp
  set x : ℕ → ℝ := fun j => s + 1 + j * ℓ with hx
  set y : ℕ → ℝ := fun j => s + 1 + (j + 1) * ℓ with hy
  have hcast : ∀ j ≤ m, ((j : ℝ) + 1) * ℓ ≤ b - 1 := fun j hj => by
    rw [← hnℓ]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) hℓ0.le
  have hj0 : ∀ j : ℕ, (0 : ℝ) ≤ j * ℓ := fun j => by positivity
  refine (chain_Ioo (μ := μ) (η := η) hV' hW hξ hI hIb (by linarith) x y hp m ?_ ?_ ?_ ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro j hj; simp only [hx, hy]; linarith [hj0 j]
  · intro j hj; simp only [hx, hy]; linarith
  · intro j hj; simp only [hx, hy]; linarith [hcast j hj]
  · intro j hj; simp only [hx, hy]; linarith
  · rw [biUnion_Icc_chain x y m (fun j _ => by simp only [hx, hy]; linarith)
      (fun j _ => by simp only [hx, hy]; push_cast; ring)]
    simp only [hx, hy, CharP.cast_eq_zero, zero_mul, add_zero]
    congr 1
    push_cast at hnℓ; linarith
  · push_cast at h2b ⊢
    have := oneConst_pos η V' p
    nlinarith

/-- **Removing `(t-b, t-1)`, `b > 1`**, changes the gain by `2 C(p) b`. -/
theorem right_large (hV' : 1 ≤ V') (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I) {s t b : ℝ} (hb : 1 < b)
    (hst : s + 2 * b ≤ t) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ Ioo (t - b) (t - 1)) s t μ ω)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal (oneConst η V' p * (2 * b)) := by
  obtain ⟨h1, h2b, hℓ0, hℓ1⟩ := large_count hb
  obtain ⟨m, hm⟩ : ∃ m, ⌈b⌉₊ = m + 1 := ⟨⌈b⌉₊ - 1, by omega⟩
  rw [hm] at h2b hℓ0 hℓ1
  set ℓ := (b - 1) / ((m + 1 : ℕ) : ℝ) with hℓ
  have hnℓ : ((m + 1 : ℕ) : ℝ) * ℓ = b - 1 := by
    rw [hℓ]; field_simp
  set x : ℕ → ℝ := fun j => t - 1 - (j + 1) * ℓ with hx
  set y : ℕ → ℝ := fun j => t - 1 - j * ℓ with hy
  have hcast : ∀ j ≤ m, ((j : ℝ) + 1) * ℓ ≤ b - 1 := fun j hj => by
    rw [← hnℓ]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hj) hℓ0.le
  have hj0 : ∀ j : ℕ, (0 : ℝ) ≤ j * ℓ := fun j => by positivity
  refine (chain_Ioo (μ := μ) (η := η) hV' hW hξ hI hIb (by linarith) x y hp m ?_ ?_ ?_ ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro j hj; simp only [hx, hy]; linarith [hcast j hj]
  · intro j hj; simp only [hx, hy]; linarith
  · intro j hj; simp only [hx, hy]; linarith [hj0 j]
  · intro j hj; simp only [hx, hy]; linarith
  · rw [biUnion_Icc_chain_rev x y m (fun j _ => by simp only [hx, hy]; linarith)
      (fun j _ => by simp only [hx, hy]; push_cast; ring)]
    simp only [hx, hy, CharP.cast_eq_zero, zero_mul, sub_zero]
    congr 1
    push_cast at hnℓ; linarith
  · push_cast at h2b ⊢
    have := oneConst_pos η V' p
    nlinarith

end KPZ.SHF.RemovalChain
