module

public import KPZ.Proofs.Sec09a.LongFlat.Convolution
public import KPZ.Proofs.Sec09a.LongFlat.SplitDeficit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting exceptional pairs and averaging the split deficit

The pair count and the weighted one-step deficit estimate in
Step 2 of the proof of Lemma 9.13.
-/

public section

namespace KPZ.LongFlat

/-- The balanced splits where the deficit exceeds the tolerance. -/
@[expose] noncomputable def exceptionalSplits (D : ℕ → ℝ) (N : ℕ) (u : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Ico (centralStart N) (centralStart N + centralLength N)).filter
    fun k => u < D k + D (N - k) - D N

theorem exceptionalSplitsCard {D : ℕ → ℝ} {N : ℕ} (hN : 64 ≤ N) {u θ : ℝ}
    (h : runAverage (centralStart N) (centralLength N) (fun k =>
      if u < D k + D (N - k) - D N then (1 : ℝ) else 0) ≤ θ) :
    ((exceptionalSplits D N u).card : ℝ) ≤ θ * centralLength N := by
  classical
  have hn : 0 < centralLength N := by
    have := (centralForecastRun N hN).2.1
    omega
  have hc : (0 : ℝ) < centralLength N := by exact_mod_cast hn
  have he : (∑ k ∈ Finset.Ico (centralStart N) (centralStart N + centralLength N),
      if u < D k + D (N - k) - D N then (1 : ℝ) else 0) = (exceptionalSplits D N u).card := by
    simp only [exceptionalSplits, Finset.sum_boole]
  rw [runAverage, he, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ hc).1 h

private theorem centralLengthLe (N : ℕ) (hN : 1 ≤ N) : centralLength N ≤ N := by
  unfold centralLength
  simp only [centralStart]
  omega

private theorem exceptionalPairsCard {S : Finset ℕ} {m : ℕ} {D : ℕ → ℝ} {u θ : ℝ}
    (hθ : 0 ≤ θ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, 64 ≤ x + y ∧ x + y ≤ 64 * m ∧ x + y ≤ 3 * x ∧ 3 * x ≤ 2 * (x + y))
    (hcount : ∀ N : ℕ, 64 ≤ N → N ≤ 64 * m →
      ((exceptionalSplits D N u).card : ℝ) ≤ θ * centralLength N) :
    let B := (S ×ˢ S).filter fun xy => u < D xy.1 + D xy.2 - D (xy.1 + xy.2)
    (B.card : ℝ) ≤ 4096 * θ * (m : ℝ) ^ 2 := by
  classical
  let B := (S ×ˢ S).filter fun xy => u < D xy.1 + D xy.2 - D (xy.1 + xy.2)
  let T := Finset.Icc 64 (64 * m)
  let total (xy : ℕ × ℕ) := xy.1 + xy.2
  have hBT : ∀ xy ∈ B, total xy ∈ T := by
    intro xy hxy
    have hh := Finset.mem_product.1 (Finset.mem_filter.1 hxy).1
    obtain ⟨hl, hu, _, _⟩ := hS _ hh.1 _ hh.2
    exact Finset.mem_Icc.2 ⟨hl, hu⟩
  have hfiber (N : ℕ) :
      ((B.filter fun xy => total xy = N).card : ℝ) ≤ (exceptionalSplits D N u).card := by
    apply Nat.cast_le.2
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro xy hxy
      obtain ⟨hxB, hN⟩ := Finset.mem_filter.1 hxy
      obtain ⟨hxS, hbad⟩ := Finset.mem_filter.1 hxB
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxS
      have hh := hS _ hx _ hy
      have hN' : xy.1 + xy.2 = N := hN
      apply Finset.mem_filter.2
      refine ⟨mem_centralRun.2 ?_, ?_⟩
      · rw [← hN']
        exact hh.2.2
      · rw [← hN', Nat.add_sub_cancel_left]
        exact hbad
    · intro x hx y hy hxy
      have hxN := (Finset.mem_filter.1 hx).2
      have hyN := (Finset.mem_filter.1 hy).2
      have he : x.1 + x.2 = y.1 + y.2 := hxN.trans hyN.symm
      exact Prod.ext hxy (Nat.add_left_cancel (by simpa only [hxy] using he))
  have hT : (T.card : ℝ) ≤ 64 * m := by
    have ht : T.card ≤ 64 * m := by
      simp only [T, Nat.card_Icc]
      omega
    exact_mod_cast ht
  change (B.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hBT, Nat.cast_sum]
  calc
    _ ≤ ∑ N ∈ T, (θ * (64 * m)) := by
      refine Finset.sum_le_sum fun N hN => (hfiber N).trans ?_
      obtain ⟨hN₁, hN₂⟩ := Finset.mem_Icc.1 hN
      exact (hcount N hN₁ hN₂).trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (centralLengthLe N (by omega)).trans hN₂) hθ)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (64 * m) * (θ * (64 * m)) := mul_le_mul_of_nonneg_right hT (by positivity)
        _ = _ := by ring

/-- One step of the iteration with a bounded loss and a bound on the number of exceptional splits. -/
theorem deficitOneConvolution {S : Finset ℕ} {p D : ℕ → ℝ} {m : ℕ} {u B θ : ℝ}
    (hm : 0 < m) (hu : 0 ≤ u) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hP : ∑ x ∈ S, p x = 1)
    (hp : ∀ x ∈ S, 0 ≤ p x ∧ p x ≤ 4 / m)
    (hS : ∀ x ∈ S, ∀ y ∈ S, 64 ≤ x + y ∧ x + y ≤ 64 * m ∧ x + y ≤ 3 * x ∧ 3 * x ≤ 2 * (x + y))
    (hcount : ∀ N : ℕ, 64 ≤ N → N ≤ 64 * m →
      ((exceptionalSplits D N u).card : ℝ) ≤ θ * centralLength N)
    (hloss : ∀ x ∈ S, ∀ y ∈ S, D x + D y - D (x + y) ≤ B) :
    2 * (∑ x ∈ S, p x * D x) - (∑ N ∈ sumSupport S, sumWeight S p N * D N) ≤
      u + B * (65536 * θ) := by
  classical
  let T := S ×ˢ S
  let L (xy : ℕ × ℕ) := D xy.1 + D xy.2 - D (xy.1 + xy.2)
  let W (xy : ℕ × ℕ) := p xy.1 * p xy.2
  let Good := T.filter fun xy => ¬ u < L xy
  let Bad := T.filter fun xy => u < L xy
  have hweight (xy : ℕ × ℕ) (hxy : xy ∈ T) : 0 ≤ W xy ∧ W xy ≤ (4 / (m : ℝ)) ^ 2 := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
    refine ⟨mul_nonneg (hp _ hx).1 (hp _ hy).1, ?_⟩
    rw [sq]
    exact mul_le_mul (hp _ hx).2 (hp _ hy).2 (hp _ hy).1 (by positivity)
  have hcountPair : (Bad.card : ℝ) ≤ 4096 * θ * (m : ℝ) ^ 2 :=
    exceptionalPairsCard hθ hS hcount
  have hwBad : (∑ xy ∈ Bad, W xy) ≤ 65536 * θ := by
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    calc
      _ ≤ ∑ _ ∈ Bad, (4 / (m : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun xy hx => (hweight xy (Finset.mem_filter.1 hx).1).2
      _ ≤ (4096 * θ * (m : ℝ) ^ 2) * (4 / (m : ℝ)) ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcountPair (sq_nonneg _)
      _ = _ := by field_simp; ring
  have hwTotal : ∑ xy ∈ T, W xy = 1 := by
    simp only [T, W]
    rw [Finset.sum_product, ← Finset.sum_mul_sum, hP, mul_one]
  have hstep : ∑ xy ∈ T, W xy * L xy ≤ u + B * (65536 * θ) := by
    have hbad (xy : ℕ × ℕ) (hxy : xy ∈ Bad) : W xy * L xy ≤ W xy * B :=
      mul_le_mul_of_nonneg_left (hloss _ (Finset.mem_product.1 (Finset.mem_filter.1 hxy).1).1
        _ (Finset.mem_product.1 (Finset.mem_filter.1 hxy).1).2) (hweight xy (Finset.mem_filter.1 hxy).1).1
    have hgood (xy : ℕ × ℕ) (hxy : xy ∈ Good) : W xy * L xy ≤ W xy * u :=
      mul_le_mul_of_nonneg_left (le_of_not_gt (Finset.mem_filter.1 hxy).2)
        (hweight xy (Finset.mem_filter.1 hxy).1).1
    have hpart : (∑ xy ∈ Bad, W xy * L xy) + (∑ xy ∈ Good, W xy * L xy) =
        ∑ xy ∈ T, W xy * L xy := Finset.sum_filter_add_sum_filter_not T (fun xy => u < L xy) _
    have hpartW : (∑ xy ∈ Bad, W xy) + (∑ xy ∈ Good, W xy) = 1 :=
      (Finset.sum_filter_add_sum_filter_not T (fun xy => u < L xy) W).trans hwTotal
    have hwbad0 : 0 ≤ ∑ xy ∈ Bad, W xy :=
      Finset.sum_nonneg fun xy hx => (hweight xy (Finset.mem_filter.1 hx).1).1
    have huB : ∑ xy ∈ T, W xy * L xy ≤ u + (B - u) * (∑ xy ∈ Bad, W xy) := by
      rw [← hpart]
      have h₁ := Finset.sum_le_sum hbad
      have h₂ := Finset.sum_le_sum hgood
      rw [← Finset.sum_mul] at h₁ h₂
      nlinarith only [h₁, h₂, hpartW, congrArg (u * ·) hpartW]
    exact huB.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (sub_le_self B hu) hwbad0).trans (mul_le_mul_of_nonneg_left hwBad hB)))
  have he : (∑ xy ∈ T, W xy * L xy) =
      2 * (∑ x ∈ S, p x * D x) - (∑ N ∈ sumSupport S, sumWeight S p N * D N) := by
    simp only [T, W, L, mul_sub, Finset.sum_sub_distrib]
    rw [sumWeightTwoInputs hP, sumWeightTest]
  rwa [he] at hstep

end KPZ.LongFlat
