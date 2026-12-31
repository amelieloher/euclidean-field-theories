module

public import SigmaModel.Statements.Bg.Lp.LyonsZheng
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The discrete Lyons–Zheng estimate

Proves `LyonsZheng.Stmt` for the short-time estimate at L8087–L8091.



-/

public section

open MeasureTheory Finset

namespace SigmaModel.Bg.LyonsZheng

/-- Pointwise binomial bound. -/
private theorem even_binomial (m : ℕ) (hm : 1 ≤ m) (s u : ℝ) :
    (s + u) ^ (2 * m) ≤ s ^ (2 * m) + 2 * m * (s ^ (2 * m - 1) * u)
      + 4 ^ m * ((s ^ 2) ^ (m - 1) * u ^ 2 + (u ^ 2) ^ m) := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  have hterm : ∀ k ∈ range (2 * m + 1), u ^ (k + 1 + 1) * s ^ (2 * m + 1 + 1 - (k + 1 + 1)) *
      ((2 * m + 1 + 1).choose (k + 1 + 1) : ℝ) ≤
      ((s ^ 2) ^ m * u ^ 2 + (u ^ 2) ^ (m + 1)) * ((2 * m + 1 + 1).choose (k + 1 + 1) : ℝ) := by
    intro k hk
    have hk' : k ≤ 2 * m := by simpa [Nat.lt_succ_iff] using hk
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h1 : 2 * m + 1 + 1 - (k + 1 + 1) = 2 * m - k := by omega
    rw [h1]
    have h2 : u ^ (k + 1 + 1) * s ^ (2 * m - k) ≤ u ^ 2 * (|u| ^ k * |s| ^ (2 * m - k)) := by
      have : u ^ (k + 1 + 1) * s ^ (2 * m - k) = u ^ 2 * (u ^ k * s ^ (2 * m - k)) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
      calc u ^ k * s ^ (2 * m - k) ≤ |u ^ k * s ^ (2 * m - k)| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_pow, abs_pow]
    have h3 : |u| ^ k * |s| ^ (2 * m - k) ≤ |u| ^ (2 * m) + |s| ^ (2 * m) := by
      rcases le_total |u| |s| with h | h
      · calc |u| ^ k * |s| ^ (2 * m - k) ≤ |s| ^ k * |s| ^ (2 * m - k) := by gcongr
          _ = |s| ^ (2 * m) := by rw [← pow_add]; congr 1; omega
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · calc |u| ^ k * |s| ^ (2 * m - k) ≤ |u| ^ k * |u| ^ (2 * m - k) := by gcongr
          _ = |u| ^ (2 * m) := by rw [← pow_add]; congr 1; omega
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
    have hu : |u| ^ (2 * m) = (u ^ 2) ^ m := by rw [pow_mul, sq_abs]
    have hs : |s| ^ (2 * m) = (s ^ 2) ^ m := by rw [pow_mul, sq_abs]
    rw [hu, hs] at h3
    calc _ ≤ _ := h2
      _ ≤ u ^ 2 * ((u ^ 2) ^ m + (s ^ 2) ^ m) := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
      _ = _ := by ring
  have hchoose :
      ∑ k ∈ range (2 * m + 1), ((2 * m + 1 + 1).choose (k + 1 + 1) : ℝ) ≤ 4 ^ (m + 1) := by
    have h := Nat.sum_range_choose (2 * m + 1 + 1)
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have h' : ∑ k ∈ range (2 * m + 1), (2 * m + 1 + 1).choose (k + 1 + 1) ≤ 4 ^ (m + 1) := by
      have : (4 : ℕ) ^ (m + 1) = 2 ^ (2 * m + 1 + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1
      omega
    exact_mod_cast h'
  have hA : 0 ≤ (s ^ 2) ^ m * u ^ 2 + (u ^ 2) ^ (m + 1) := by positivity
  rw [e, add_comm s u, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left hchoose hA)
  have e1 : 2 * m + 1 + 1 - (0 + 1) = 2 * m + 1 := by omega
  have e2 : 2 * m + 1 + 1 - 0 = 2 * m + 1 + 1 := by omega
  rw [e1, e2]
  simp only [zero_add, Nat.choose_one_right, Nat.choose_zero_right, pow_zero, pow_one]
  push_cast
  simp only [Nat.add_sub_add_right] at hsum' ⊢
  linarith [hsum']

/-- `(x-y)^{2m} ≤ (4^m/2)(x^{2m}+y^{2m})`. -/
private theorem even_sub_pow (x y : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (x - y) ^ (2 * m) ≤ 4 ^ m / 2 * (x ^ (2 * m) + y ^ (2 * m)) := by
  have h1 : (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x + y)]
  have h2 := add_pow_le (sq_nonneg x) (sq_nonneg y) m
  have h3 : (2 : ℝ) ^ m * 2 ^ (m - 1) = 4 ^ m / 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  calc (x - y) ^ (2 * m) = ((x - y) ^ 2) ^ m := pow_mul _ _ _
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ m := pow_le_pow_left₀ (sq_nonneg _) h1 m
    _ = 2 ^ m * (x ^ 2 + y ^ 2) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (2 ^ (m - 1) * ((x ^ 2) ^ m + (y ^ 2) ^ m)) := by gcongr
    _ = _ := by rw [← mul_assoc, h3, ← pow_mul, ← pow_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_of_bdd {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ w, |f w| ≤ M) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

private theorem abs_pow_le' {x M : ℝ} (h : |x| ≤ M) (k : ℕ) : |x ^ k| ≤ M ^ k := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h k

/-- Even moments of a sum with orthogonal increments: the discrete replacement of the
Burkholder-Davis-Gundy inequality. Only `E[S^{2m-1} a] = 0` is used. -/
private theorem even_moment_sum (m : ℕ) (hm : 1 ≤ m) (a : ℕ → Ω → ℝ)
    (ha : ∀ k, Measurable (a k)) (M : ℝ) (hM : ∀ k w, |a k w| ≤ M) (y : ℝ) (N : ℕ)
    (hy : ∀ k < N, ∫ w, (a k w) ^ (2 * m) ∂P ≤ y)
    (h0 : ∀ k < N, ∫ w, (∑ i ∈ range k, a i w) ^ (2 * m - 1) * a k w ∂P = 0) :
    ∫ w, (∑ i ∈ range N, a i w) ^ (2 * m) ∂P ≤ (3 * 4 ^ m * N) ^ m * y := by
  have hSm : ∀ k, Measurable fun w => ∑ i ∈ range k, a i w := fun k =>
    Finset.measurable_fun_sum _ fun i _ => ha i
  have hSb : ∀ k w, |∑ i ∈ range k, a i w| ≤ k * M := fun k w => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hM i w).trans ?_
    simp
  induction N with
  | zero => simp [show m ≠ 0 by omega, show 2 * m ≠ 0 by omega]
  | succ k ih =>
    have hy0 : 0 ≤ y :=
      (integral_nonneg fun w => (even_two_mul m).pow_nonneg _).trans (hy k (Nat.lt_succ_self k))
    have ih := ih (fun j hj => hy j (hj.trans (Nat.lt_succ_self k)))
      fun j hj => h0 j (hj.trans (Nat.lt_succ_self k))
    set S : Ω → ℝ := fun w => ∑ i ∈ range k, a i w with hS
    have i1 : Integrable (fun w => S w ^ (2 * m)) P :=
      integrable_of_bdd ((hSm k).pow_const _) fun w => abs_pow_le' (hSb k w) _
    have i2 : Integrable (fun w => S w ^ (2 * m - 1) * a k w) P :=
      integrable_of_bdd (((hSm k).pow_const _).mul (ha k))
        (M := (k * M) ^ (2 * m - 1) * M) fun w => by
        rw [abs_mul]
        exact mul_le_mul (abs_pow_le' (hSb k w) _) (hM k w) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_pow_le' (hSb k w) _))
    have i3 : Integrable (fun w => (a k w ^ 2) ^ m) P :=
      integrable_of_bdd (((ha k).pow_const _).pow_const _) fun w =>
        abs_pow_le' (abs_pow_le' (hM k w) _) _
    have i4 : Integrable (fun w => (S w ^ 2) ^ (m - 1) * a k w ^ 2) P :=
      integrable_of_bdd ((((hSm k).pow_const _).pow_const _).mul ((ha k).pow_const _))
        (M := ((k * M) ^ 2) ^ (m - 1) * M ^ 2) fun w => by
        rw [abs_mul]
        exact mul_le_mul (abs_pow_le' (abs_pow_le' (hSb k w) _) _) (abs_pow_le' (hM k w) _)
          (abs_nonneg _) ((abs_nonneg _).trans (abs_pow_le' (abs_pow_le' (hSb k w) _) _))
    have hyk : ∫ w, (a k w ^ 2) ^ m ∂P ≤ y := by
      simpa only [← pow_mul] using hy k (Nat.lt_succ_self k)
    have key : ∫ w, (S w + a k w) ^ (2 * m) ∂P ≤ ∫ w, S w ^ (2 * m) ∂P +
        4 ^ m * (∫ w, (S w ^ 2) ^ (m - 1) * a k w ^ 2 ∂P + y) := by
      calc ∫ w, (S w + a k w) ^ (2 * m) ∂P
          ≤ ∫ w, (S w ^ (2 * m) + 2 * m * (S w ^ (2 * m - 1) * a k w)
              + 4 ^ m * ((S w ^ 2) ^ (m - 1) * a k w ^ 2 + (a k w ^ 2) ^ m)) ∂P := by
            refine integral_mono ?_ ((i1.add (i2.const_mul _)).add ((i4.add i3).const_mul _))
              fun w => even_binomial m hm _ _
            refine integrable_of_bdd (((hSm k).add (ha k)).pow_const _) (M := (k * M + M) ^ (2 * m))
              fun w => abs_pow_le' ((abs_add_le _ _).trans (add_le_add (hSb k w) (hM k w))) _
        _ = ∫ w, S w ^ (2 * m) ∂P + 4 ^ m * (∫ w, (S w ^ 2) ^ (m - 1) * a k w ^ 2 ∂P +
              ∫ w, (a k w ^ 2) ^ m ∂P) := by
            have e1 := integral_add (μ := P) (i1.add (i2.const_mul (2 * (m : ℝ))))
              ((i4.add i3).const_mul (4 ^ m : ℝ))
            have e2 := integral_add (μ := P) i1 (i2.const_mul (2 * (m : ℝ)))
            have e3 := integral_add (μ := P) i4 i3
            simp only [Pi.add_apply] at e1 e2 e3
            rw [e1, e2, integral_const_mul, integral_const_mul, e3, h0 k (Nat.lt_succ_self k)]
            ring
        _ ≤ _ := by gcongr
    simp only [Finset.sum_range_succ]
    refine key.trans ?_
    set K : ℝ := 3 * 4 ^ m with hK
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have hK1 : 1 ≤ K := by nlinarith
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- the first step: `S = 0`
      have hS0 : ∀ w, S w = 0 := fun w => by simp [hS]
      have hle : ∫ w, (S w ^ 2) ^ (m - 1) * a 0 w ^ 2 ∂P ≤ y := by
        refine le_trans ?_ hyk
        refine integral_mono i4 i3 fun w => ?_
        simp only [hS0]
        rcases Nat.lt_or_ge 1 m with h | h
        · have : m - 1 ≠ 0 := by omega
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, this, zero_mul]
          positivity
        · have : m = 1 := by omega
          subst this; simp
      have hz : ∫ w, S w ^ (2 * m) ∂P = 0 := by
        simp [hS0, show m ≠ 0 by omega]
      rw [hz]
      have : K * 1 ≤ K ^ m := by simpa using pow_le_pow_right₀ hK1 hm
      have hfin : (4 : ℝ) ^ m * (y + y) ≤ K ^ m * y := by
        calc (4 : ℝ) ^ m * (y + y) ≤ (K * 1) * y := by
               rw [hK]
               nlinarith [mul_nonneg (zero_le_one.trans h4) hy0]
          _ ≤ _ := mul_le_mul_of_nonneg_right this hy0
      calc 0 + 4 ^ m * (∫ w, (S w ^ 2) ^ (m - 1) * a 0 w ^ 2 ∂P + y) ≤ 4 ^ m * (y + y) := by
            rw [zero_add]; gcongr
        _ ≤ _ := by simpa using hfin
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      set lam : ℝ := K * k with hlam
      have hl1 : 1 ≤ lam := by nlinarith
      have hl0 : 0 < lam := by linarith
      -- pointwise weighted bound instead of Hölder
      have hcross : ∫ w, (S w ^ 2) ^ (m - 1) * a k w ^ 2 ∂P ≤ lam ^ (m - 1) * (y + y) := by
        have hp : ∀ w, (S w ^ 2) ^ (m - 1) * a k w ^ 2 ≤
            lam ^ (m - 1) * ((lam ^ m)⁻¹ * S w ^ (2 * m) + (a k w ^ 2) ^ m) := by
          intro w
          have hx : 0 ≤ S w ^ 2 / lam := by positivity
          have hb : 0 ≤ a k w ^ 2 := sq_nonneg _
          have : (S w ^ 2 / lam) ^ (m - 1) * a k w ^ 2 ≤ (S w ^ 2 / lam) ^ m + (a k w ^ 2) ^ m := by
            have hm' : m - 1 + 1 = m := by omega
            rcases le_total (S w ^ 2 / lam) (a k w ^ 2) with h | h
            · calc _ ≤ (a k w ^ 2) ^ (m - 1) * a k w ^ 2 := by gcongr
                _ = (a k w ^ 2) ^ m := by rw [← pow_succ, hm']
                _ ≤ _ := le_add_of_nonneg_left (by positivity)
            · calc _ ≤ (S w ^ 2 / lam) ^ (m - 1) * (S w ^ 2 / lam) := by gcongr
                _ = (S w ^ 2 / lam) ^ m := by rw [← pow_succ, hm']
                _ ≤ _ := le_add_of_nonneg_right (by positivity)
          calc (S w ^ 2) ^ (m - 1) * a k w ^ 2
              = lam ^ (m - 1) * ((S w ^ 2 / lam) ^ (m - 1) * a k w ^ 2) := by
                rw [div_pow]; field_simp
            _ ≤ lam ^ (m - 1) * ((S w ^ 2 / lam) ^ m + (a k w ^ 2) ^ m) := by gcongr
            _ = _ := by rw [div_pow, ← pow_mul, div_eq_inv_mul]
        calc _ ≤ ∫ w, lam ^ (m - 1) * ((lam ^ m)⁻¹ * S w ^ (2 * m) + (a k w ^ 2) ^ m) ∂P :=
              integral_mono i4 (((i1.const_mul _).add i3).const_mul _) hp
          _ = lam ^ (m - 1) * ((lam ^ m)⁻¹ * ∫ w, S w ^ (2 * m) ∂P + ∫ w, (a k w ^ 2) ^ m ∂P) := by
              have e := integral_add (μ := P) (i1.const_mul (lam ^ m)⁻¹) i3
              rw [integral_const_mul, e, integral_const_mul]
          _ ≤ lam ^ (m - 1) * ((lam ^ m)⁻¹ * (lam ^ m * y) + y) := by gcongr
          _ = _ := by rw [inv_mul_cancel_left₀ (by positivity)]
      have hlm : 1 ≤ lam ^ (m - 1) := one_le_pow₀ hl1
      have hbern : lam ^ m + lam ^ (m - 1) * K ≤ (K * ((k + 1 : ℕ) : ℝ)) ^ m := by
        have hm' : m - 1 + 1 = m := by omega
        have : lam ^ m + lam ^ (m - 1) * K = lam ^ (m - 1) * (lam + K) := by
          rw [mul_add, ← pow_succ, hm']
        rw [this]
        have hle : lam ≤ K * ((k + 1 : ℕ) : ℝ) := by push_cast; nlinarith
        calc lam ^ (m - 1) * (lam + K) ≤
              (K * ((k + 1 : ℕ) : ℝ)) ^ (m - 1) * (K * ((k + 1 : ℕ) : ℝ)) := by
              gcongr
              push_cast
              rw [hlam]
              linarith
          _ = _ := by rw [← pow_succ, hm']
      calc ∫ w, S w ^ (2 * m) ∂P + 4 ^ m * (∫ w, (S w ^ 2) ^ (m - 1) * a k w ^ 2 ∂P + y)
          ≤ lam ^ m * y + 4 ^ m * (lam ^ (m - 1) * (y + y) + lam ^ (m - 1) * y) := by
            gcongr
            exact le_mul_of_one_le_left hy0 hlm
        _ = (lam ^ m + lam ^ (m - 1) * K) * y := by rw [hK]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbern hy0

private theorem reversal_identity : Identity := by
  intro _ x G H N
  have hReverse :
      (∑ i ∈ range N, (G (x (N - (i + 1))) - H (x (N - i)))) =
        ∑ i ∈ range N, (G (x i) - H (x (i + 1))) := by
    rw [← Finset.sum_range_reflect (fun i => G (x i) - H (x (i + 1)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show N - 1 - i = N - (i + 1) by omega,
      show N - (i + 1) + 1 = N - i by omega]
  rw [hReverse, ← Finset.sum_sub_distrib,
    ← Finset.sum_range_sub (fun i => G (x i) + H (x i)) N]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `H` is the one-step conditional mean of `G` in each time direction. -/
private theorem lyonsZheng_discrete {E : Type} [MeasurableSpace E] (m : ℕ) (hm : 1 ≤ m)
    (X : ℕ → Ω → E) (hX : ∀ k, Measurable (X k)) (G H : E → ℝ) (hG : Measurable G)
    (hH : Measurable H) (M : ℝ)
    (hGM : ∀ x, |G x| ≤ M) (hHM : ∀ x, |H x| ≤ M) (y : ℝ) (N : ℕ)
    (hf : ∀ k < N, ∫ w, (G (X (k + 1) w) - H (X k w)) ^ (2 * m) ∂P ≤ y)
    (hb : ∀ k < N, ∫ w, (G (X (N - (k + 1)) w) - H (X (N - k) w)) ^ (2 * m) ∂P ≤ y)
    (h0f : ∀ k < N, ∫ w, (∑ i ∈ range k, (G (X (i + 1) w) - H (X i w))) ^ (2 * m - 1) *
      (G (X (k + 1) w) - H (X k w)) ∂P = 0)
    (h0b : ∀ k < N, ∫ w, (∑ i ∈ range k, (G (X (N - (i + 1)) w) - H (X (N - i) w))) ^ (2 * m - 1) *
      (G (X (N - (k + 1)) w) - H (X (N - k) w)) ∂P = 0) :
    ∫ w, ((G (X N w) + H (X N w)) - (G (X 0 w) + H (X 0 w))) ^ (2 * m) ∂P ≤
      4 ^ m * ((3 * 4 ^ m * N) ^ m * y) := by
  set A : Ω → ℝ := fun w => ∑ i ∈ range N, (G (X (i + 1) w) - H (X i w)) with hA
  set B : Ω → ℝ := fun w => ∑ i ∈ range N, (G (X (N - (i + 1)) w) - H (X (N - i) w)) with hB
  have bdd : ∀ j l w, |G (X j w) - H (X l w)| ≤ M + M := fun j l w =>
    (abs_sub _ _).trans (add_le_add (hGM _) (hHM _))
  have hid : ∀ w, (G (X N w) + H (X N w)) - (G (X 0 w) + H (X 0 w)) = A w - B w := by
    intro w
    exact (reversal_identity E (fun i => X i w) G H N).symm
  have mA := even_moment_sum (P := P) m hm (fun k w => G (X (k + 1) w) - H (X k w))
    (fun k => (hG.comp (hX _)).sub (hH.comp (hX _))) (M + M) (fun k w => bdd _ _ w) y N hf h0f
  have mB := even_moment_sum (P := P) m hm (fun k w => G (X (N - (k + 1)) w) - H (X (N - k) w))
    (fun k => (hG.comp (hX _)).sub (hH.comp (hX _))) (M + M) (fun k w => bdd _ _ w) y N hb h0b
  have hAm : Measurable A :=
    Finset.measurable_fun_sum _ fun i _ => (hG.comp (hX _)).sub (hH.comp (hX _))
  have hBm : Measurable B :=
    Finset.measurable_fun_sum _ fun i _ => (hG.comp (hX _)).sub (hH.comp (hX _))
  have hAb : ∀ w, |A w| ≤ N * (M + M) := fun w =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => bdd _ _ w).trans (by simp [mul_add]))
  have hBb : ∀ w, |B w| ≤ N * (M + M) := fun w =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => bdd _ _ w).trans (by simp [mul_add]))
  have iA : Integrable (fun w => A w ^ (2 * m)) P :=
    integrable_of_bdd (hAm.pow_const _) fun w => abs_pow_le' (hAb w) _
  have iB : Integrable (fun w => B w ^ (2 * m)) P :=
    integrable_of_bdd (hBm.pow_const _) fun w => abs_pow_le' (hBb w) _
  have hpt : ∀ w, (A w - B w) ^ (2 * m) ≤ 4 ^ m / 2 * (A w ^ (2 * m) + B w ^ (2 * m)) :=
    fun w => even_sub_pow _ _ m hm
  simp only [hid]
  calc ∫ w, (A w - B w) ^ (2 * m) ∂P ≤ ∫ w, 4 ^ m / 2 * (A w ^ (2 * m) + B w ^ (2 * m)) ∂P :=
        integral_mono (integrable_of_bdd ((hAm.sub hBm).pow_const _)
          (M := (N * (M + M) + N * (M + M)) ^ (2 * m)) fun w =>
            abs_pow_le' ((abs_sub _ _).trans (add_le_add (hAb w) (hBb w))) _)
          ((iA.add iB).const_mul _) hpt
    _ = 4 ^ m / 2 * (∫ w, A w ^ (2 * m) ∂P + ∫ w, B w ^ (2 * m) ∂P) := by
        rw [integral_const_mul, integral_add iA iB]
    _ ≤ 4 ^ m / 2 * ((3 * 4 ^ m * N) ^ m * y + (3 * 4 ^ m * N) ^ m * y) := by gcongr
    _ = _ := by ring

private theorem even_moment : EvenMoment := by
  intro Ω _ P _ m a M y N hm ha hM hy h0
  exact even_moment_sum (P := P) m hm a ha M hM y N hy h0

private theorem reversal_bound : ReversalBound := by
  intro Ω E _ _ P _ m X G H M y N hm hX hG hH hGM hHM
  dsimp only
  intro hf hb h0f h0b
  exact lyonsZheng_discrete (P := P) m hm X hX G H hG hH M hGM hHM y N hf hb h0f h0b

end SigmaModel.Bg.LyonsZheng

namespace SigmaModel

theorem Bg.LyonsZheng.proof : Bg.LyonsZheng.Stmt :=
  ⟨Bg.LyonsZheng.even_moment, Bg.LyonsZheng.reversal_identity, Bg.LyonsZheng.reversal_bound⟩

end SigmaModel
