module

public import KPZ.Proofs.Sec09a.LongFlat.SplitCounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four iterations of the nearly additive split estimate

The symmetry of the initial balanced split and the four doubling steps in
Step 2 of the proof of Lemma 9.13.
-/

public section

namespace KPZ.LongFlat

private def balancedSupport (m : ℕ) : ℕ → Finset ℕ
  | 0 => Finset.Ico (centralStart m) (centralStart m + centralLength m)
  | j + 1 => sumSupport (balancedSupport m j)

private noncomputable def balancedWeight (m : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => ((centralLength m : ℝ))⁻¹
  | j + 1 => sumWeight (balancedSupport m j) (balancedWeight m j)

private theorem balancedSupportBounds (m j : ℕ) {x : ℕ} (hx : x ∈ balancedSupport m j) :
    2 ^ j * m ≤ 3 * x ∧ 3 * x ≤ 2 * (2 ^ j * m) := by
  induction j generalizing x with
  | zero =>
    simpa only [pow_zero, one_mul] using mem_centralRun.1 hx
  | succ j ih =>
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    obtain ⟨hl, hu⟩ := ih ha
    obtain ⟨hl', hu'⟩ := ih hb
    rw [pow_succ', mul_assoc]
    omega

private theorem balancedWeightFacts {m : ℕ} (hm : 192 ≤ m) (j : ℕ) :
    (∑ x ∈ balancedSupport m j, balancedWeight m j x = 1) ∧
    ∀ x ∈ balancedSupport m j, 0 ≤ balancedWeight m j x ∧ balancedWeight m j x ≤ 4 / m := by
  have hn : m ≤ 4 * centralLength m := by
    simp only [centralLength, centralStart]
    omega
  have hp : 0 < centralLength m := by omega
  have hp' : (0 : ℝ) < centralLength m := by exact_mod_cast hp
  have hmr : (0 : ℝ) < m := by positivity
  induction j with
  | zero =>
    constructor
    · simp [balancedSupport, balancedWeight, Nat.card_Ico, hp'.ne']
    · intro x hx
      simp only [balancedWeight]
      refine ⟨inv_nonneg.mpr hp'.le, ?_⟩
      rw [inv_eq_one_div, div_le_div_iff₀ hp' hmr, one_mul]
      exact_mod_cast hn
  | succ j ih =>
    constructor
    · exact sumWeightTotal ih.1
    · intro x hx
      exact ⟨sumWeightNonneg (fun t ht => (ih.2 t ht).1) x,
        sumWeightBound (by positivity) ih.1 (fun t ht => (ih.2 t ht).1)
          (fun t ht => (ih.2 t ht).2) x⟩

private theorem balancedSupportRange (m j : ℕ) (hm : 192 ≤ m) (hj : j ≤ 4)
    {x : ℕ} (hx : x ∈ balancedSupport m j) : 64 ≤ x ∧ x ≤ 32 * m := by
  obtain ⟨hl, hu⟩ := balancedSupportBounds m j hx
  have hpow : 2 ^ j ≤ (16 : ℕ) := by
    calc
      _ ≤ (2 : ℕ) ^ 4 := Nat.pow_le_pow_right (by decide) hj
      _ = _ := by decide
  have hpm := Nat.mul_le_mul_right m hpow
  have hpow₀ : 0 < (2 : ℕ) ^ j := by positivity
  have hlm : m ≤ (2 : ℕ) ^ j * m := by
    simpa only [one_mul] using Nat.mul_le_mul_right m (Nat.one_le_of_lt hpow₀)
  omega

private theorem balancedPairRange (m j : ℕ) (hm : 192 ≤ m) (hj : j < 4)
    {x y : ℕ} (hx : x ∈ balancedSupport m j) (hy : y ∈ balancedSupport m j) :
    64 ≤ x + y ∧ x + y ≤ 64 * m ∧ x + y ≤ 3 * x ∧ 3 * x ≤ 2 * (x + y) := by
  have hxRange := balancedSupportRange m j hm hj.le hx
  have hyRange := balancedSupportRange m j hm hj.le hy
  have hx' := balancedSupportBounds m j hx
  have hy' := balancedSupportBounds m j hy
  omega

private theorem initialMeanBound {D : ℕ → ℝ} {m : ℕ} (hm : 192 ≤ m) {C : ℝ}
    (hSub : ∀ x ∈ balancedSupport m 0, D m ≤ D x + D (m - x) + C) :
    D m ≤ 2 * (∑ x ∈ balancedSupport m 0, balancedWeight m 0 x * D x) + C := by
  let S := balancedSupport m 0
  let w := ((centralLength m : ℝ))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have htotal : ∑ _ ∈ S, w = 1 := (balancedWeightFacts hm 0).1
  have hsym (x : ℕ) (hx : x ∈ S) : m - x ∈ S := by
    have hh := mem_centralRun.1 hx
    exact mem_centralRun.2 (by omega)
  have hv : (∑ x ∈ S, w * D (m - x)) = ∑ x ∈ S, w * D x := by
    refine Finset.sum_bij' (fun x _ => m - x) (fun x _ => m - x)
      hsym hsym ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro x hx
      have hh := mem_centralRun.1 hx
      omega
  have hh : (∑ _ ∈ S, w * D m) ≤ ∑ x ∈ S, w * (D x + D (m - x) + C) :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hSub x hx) hw
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul (f := fun _ => w), htotal,
    one_mul, hv, ← two_mul] at hh
  exact hh

/-- The subadditive initial split and four nearly additive doublings contradict a flat maximum. -/
theorem doublingDeficitContradiction {m : ℕ} (hm : 192 ≤ m) (D : ℕ → ℝ) {b C : ℝ}
    (hC : 0 ≤ C) (hb : 8 * C + 64 ≤ b) (hDm : D m = b - 1)
    (hlower : ∀ n : ℕ, 4 ≤ n → -C ≤ D n)
    (hupper : ∀ n : ℕ, 4 ≤ n → n ≤ 64 * m → D n ≤ 2 * b)
    (hSub : ∀ x : ℕ, m ≤ 3 * x → 3 * x ≤ 2 * m → D m ≤ D x + D (m - x) + C)
    (hcount : ∀ N : ℕ, 64 ≤ N → N ≤ 64 * m →
      ((exceptionalSplits D N (b / 8 + 2)).card : ℝ) ≤
        (1 / 4194304 : ℝ) * centralLength N) : False := by
  let V (j : ℕ) := ∑ x ∈ balancedSupport m j, balancedWeight m j x * D x
  have h₀ : b - 1 ≤ 2 * V 0 + C := by
    rw [← hDm]
    exact initialMeanBound hm (fun x hx =>
      hSub x (mem_centralRun.1 hx).1 (mem_centralRun.1 hx).2)
  have h₄ : V 4 ≤ 2 * b := by
    obtain ⟨hP, hp⟩ := balancedWeightFacts hm 4
    calc
      _ ≤ ∑ x ∈ balancedSupport m 4, balancedWeight m 4 x * (2 * b) := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hp x hx).1
        obtain ⟨hx₁, hx₂⟩ := balancedSupportRange m 4 hm le_rfl hx
        exact hupper x (by omega) (by omega)
      _ = _ := by rw [← Finset.sum_mul, hP, one_mul]
  have hstep (j : ℕ) (hj : j < 4) : 2 * V j - V (j + 1) ≤ b / 8 + 2 + (4 * b + C) / 64 := by
    obtain ⟨hP, hp⟩ := balancedWeightFacts hm j
    have h := deficitOneConvolution (S := balancedSupport m j) (p := balancedWeight m j) (D := D)
      (u := b / 8 + 2) (B := 4 * b + C) (θ := 1 / 4194304) (m := m)
      (by omega) (by linarith) (by linarith) (by norm_num) hP hp
      (fun x hx y hy => balancedPairRange m j hm hj hx hy) hcount
      (fun x hx y hy => by
        obtain ⟨hxl, hxu⟩ := balancedSupportRange m j hm hj.le hx
        obtain ⟨hyl, hyu⟩ := balancedSupportRange m j hm hj.le hy
        linarith only [hupper x (by omega) (by omega), hupper y (by omega) (by omega),
          hlower (x + y) (by omega)])
    calc
      _ ≤ b / 8 + 2 + (4 * b + C) * (65536 * (1 / 4194304)) := h
      _ = _ := by ring
  linarith only [h₀, h₄, hstep 0 (by decide), hstep 1 (by decide), hstep 2 (by decide),
    hstep 3 (by decide), hb, hC]

end KPZ.LongFlat
