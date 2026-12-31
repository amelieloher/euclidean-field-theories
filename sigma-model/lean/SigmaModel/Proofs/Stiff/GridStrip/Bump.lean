module

public import SigmaModel.Defs.Observations
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.Compact

/-!
# One-dimensional normalised bump weights (towards `GridStrip`, P2:L2912–2920)

The weights of an interval of length `n` are read on all of `ℤ`, since the bump vanishes outside
the interval. The `ℓ¹` distance between two such weights, shifted by `δ` and with lengths
differing by at most one, is at most `C (1 + |δ|) / n`.
-/

public section

namespace SigmaModel.GridStrip

/-- The unnormalised weight of the offset `t` in an interval of `n` sites. -/
@[expose] noncomputable def rawLine (φ : ℝ → ℝ) (n : ℕ) (t : ℤ) : ℝ :=
  φ (((t : ℝ) - ((n : ℝ) - 1) / 2) / n)

/-- The normaliser of `rawLine`. -/
@[expose] noncomputable def massLine (φ : ℝ → ℝ) (n : ℕ) : ℝ := ∑' t : ℤ, rawLine φ n t

/-- The probability weights of an interval of `n` sites, extended by zero. -/
@[expose] noncomputable def lineWeight (φ : ℝ → ℝ) (n : ℕ) (t : ℤ) : ℝ :=
  rawLine φ n t / massLine φ n

variable {φ : ℝ → ℝ} {n : ℕ}

theorem rawLine_eq_zero (hφ : IsBump φ) (hn : 0 < n) {t : ℤ} (ht : t < 0 ∨ (n : ℤ) ≤ t) :
    rawLine φ n t = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply hφ.support
  rw [abs_div, abs_of_pos hn', lt_div_iff₀ hn']
  rcases ht with ht | ht
  · have h : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith)]
    norm_num
    linarith
  · have h : (n : ℝ) ≤ t := by exact_mod_cast ht
    rw [abs_of_nonneg (by linarith)]
    norm_num
    linarith

theorem rawLine_nonneg (hφ : IsBump φ) (t : ℤ) : 0 ≤ rawLine φ n t := hφ.nonneg _

private theorem rawLine_finset (hφ : IsBump φ) (hn : 0 < n) (t : ℤ)
    (ht : t ∉ Finset.Ico (0 : ℤ) n) : rawLine φ n t = 0 := by
  rw [Finset.mem_Ico] at ht
  exact rawLine_eq_zero hφ hn (by omega)

theorem summable_rawLine (hφ : IsBump φ) (hn : 0 < n) : Summable (rawLine φ n) :=
  summable_of_ne_finset_zero (rawLine_finset hφ hn)

private theorem mass_sum (hφ : IsBump φ) (hn : 0 < n) :
    massLine φ n = ∑ t ∈ Finset.Ico (0 : ℤ) n, rawLine φ n t :=
  tsum_eq_sum (rawLine_finset hφ hn)

private theorem bump_constants (hφ : IsBump φ) :
    ∃ m M Λ : ℝ, 0 < m ∧ 0 < M ∧ 0 < Λ ∧ (∀ a, |a| ≤ 0.1 → m ≤ φ a) ∧ (∀ a, φ a ≤ M) ∧
      ∀ a b, |φ a - φ b| ≤ Λ * |a - b| := by
  have hc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => ?_
    apply hφ.support
    by_contra h
    push Not at h
    exact hx (abs_le.mp (by linarith))
  obtain ⟨K, hK⟩ := hφ.smooth.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨a, ha, hmin⟩ := (isCompact_Icc (a := (-0.1 : ℝ)) (b := 0.1)).exists_isMinOn
    ⟨0, by norm_num⟩ hφ.smooth.continuous.continuousOn
  obtain ⟨b, hb⟩ := hφ.smooth.continuous.exists_forall_ge_of_hasCompactSupport hc
  have hm := hφ.pos a (abs_le.mpr ha)
  have hM : 0 < φ b := (hφ.pos 0 (by norm_num)).trans_le (hb 0)
  refine ⟨φ a, φ b, K + 1, hm, hM, by positivity, fun x hx => hmin (abs_le.mp hx), hb,
    fun x y => ?_⟩
  have h := hK.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

private theorem mass_lower (hφ : IsBump φ) (hn : 10 ≤ n) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ a, |a| ≤ 0.1 → m ≤ φ a) : m / 20 * n ≤ massLine φ n := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  let s := (Finset.range (n / 10)).image fun k : ℕ => (((n - 1) / 2 + k : ℕ) : ℤ)
  have hcard : s.card = n / 10 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    simp only at h
    omega
  have hs (t : ℤ) (ht : t ∈ s) : m ≤ rawLine φ n t := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at hk
    apply hmin
    have hk' : 10 * k + 10 ≤ n := by omega
    have hkr : 10 * (k : ℝ) + 10 ≤ n := by exact_mod_cast hk'
    have h1 : (n : ℝ) - 2 ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) := by
      have h : n ≤ 2 * ((n - 1) / 2) + 2 := by omega
      have h' : (n : ℝ) ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h
      linarith
    have h2 : 2 * (((n - 1) / 2 : ℕ) : ℝ) ≤ n - 1 := by
      have h : 2 * ((n - 1) / 2) + 1 ≤ n := by omega
      have h' : 2 * (((n - 1) / 2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [Int.cast_natCast, Nat.cast_add, abs_div, abs_of_pos hnr, div_le_iff₀ hnr, abs_le]
    constructor <;> norm_num <;> linarith
  have hsize : (n : ℝ) / 20 ≤ ((n / 10 : ℕ) : ℝ) := by
    have h : n ≤ 20 * (n / 10) := by omega
    have h' : (n : ℝ) ≤ 20 * ((n / 10 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  calc m / 20 * n = (n : ℝ) / 20 * m := by ring
    _ ≤ ((n / 10 : ℕ) : ℝ) * m := mul_le_mul_of_nonneg_right hsize hm.le
    _ = ∑ _t ∈ s, m := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ t ∈ s, rawLine φ n t := Finset.sum_le_sum hs
    _ ≤ massLine φ n := (summable_rawLine hφ hn0).sum_le_tsum _
      (fun t _ => rawLine_nonneg hφ t)

theorem massLine_pos (hφ : IsBump φ) (hn : 10 ≤ n) : 0 < massLine φ n := by
  obtain ⟨m, _, _, hm, _, _, hmin, _, _⟩ := bump_constants hφ
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_lt_of_le (by positivity) (mass_lower hφ hn hm hmin)

theorem lineWeight_nonneg (hφ : IsBump φ) (t : ℤ) : 0 ≤ lineWeight φ n t :=
  div_nonneg (rawLine_nonneg hφ t) (tsum_nonneg fun _ => rawLine_nonneg hφ _)

theorem lineWeight_eq_zero (hφ : IsBump φ) (hn : 0 < n) {t : ℤ} (ht : t < 0 ∨ (n : ℤ) ≤ t) :
    lineWeight φ n t = 0 := by
  rw [lineWeight, rawLine_eq_zero hφ hn ht, zero_div]

theorem summable_lineWeight (hφ : IsBump φ) (hn : 0 < n) : Summable (lineWeight φ n) :=
  (summable_rawLine hφ hn).div_const _

theorem tsum_lineWeight (hφ : IsBump φ) (hn : 10 ≤ n) : ∑' t, lineWeight φ n t = 1 := by
  unfold lineWeight
  rw [tsum_div_const]
  exact div_self (massLine_pos hφ hn).ne'

/-- Summing a function which vanishes outside `[-1, n+1]`. -/
private theorem tsum_window {f : ℤ → ℝ} {n : ℕ} {M : ℝ}
    (h0 : ∀ t : ℤ, t < -1 ∨ (n : ℤ) + 1 < t → f t = 0) (hf : ∀ t, f t ≤ M) :
    Summable f ∧ ∑' t, f t ≤ ((n : ℝ) + 3) * M := by
  have hz (t : ℤ) (ht : t ∉ Finset.Icc (-1 : ℤ) (n + 1)) : f t = 0 := by
    rw [Finset.mem_Icc] at ht
    exact h0 t (by omega)
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  refine (Finset.sum_le_sum fun t _ => hf t).trans_eq ?_
  have hc : (Finset.Icc (-1 : ℤ) (n + 1)).card = n + 3 := by
    rw [Int.card_Icc]
    omega
  rw [Finset.sum_const, hc, nsmul_eq_mul]
  push_cast
  ring

private theorem summable_shift (hφ : IsBump φ) (hn : 0 < n) (δ : ℤ) :
    Summable (fun t => lineWeight φ n (t - δ)) :=
  (Equiv.subRight δ).summable_iff.mpr (summable_lineWeight hφ hn)

/-- Translating by `δ` costs `|δ|` translations by one. -/
private theorem shift_bound {v : ℤ → ℝ} (hv : Summable v) (δ : ℤ) :
    ∑' t, |v (t - δ) - v t| ≤ |(δ : ℝ)| * ∑' t, |v (t + 1) - v t| := by
  have hs (a : ℤ) : Summable (fun t => v (t + a)) := (Equiv.addRight a).summable_iff.mpr hv
  have hd (a b : ℤ) : Summable (fun t => |v (t + a) - v (t + b)|) := ((hs a).sub (hs b)).abs
  have hstep : Summable (fun t => |v (t + 1) - v t|) := by simpa using hd 1 0
  have hmove (a : ℤ) : ∑' t, |v (t + a + 1) - v (t + a)| = ∑' t, |v (t + 1) - v t| :=
    (Equiv.addRight a).tsum_eq (fun t => |v (t + 1) - v t|)
  have hnat (k : ℕ) : ∑' t, |v (t + k) - v t| ≤ k * ∑' t, |v (t + 1) - v t| := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Summable (fun t => |v (t + k + 1) - v (t + k)|) := by
        simpa only [add_assoc] using hd (k + 1) k
      have h2 : Summable (fun t => |v (t + k) - v t|) := by simpa using hd k 0
      have h3 : Summable (fun t => |v (t + (k + 1 : ℕ)) - v t|) := by
        simpa using hd (k + 1 : ℕ) 0
      refine (h3.tsum_le_tsum (fun t => ?_) (h1.add h2)).trans ?_
      · have : t + ((k + 1 : ℕ) : ℤ) = t + k + 1 := by push_cast; ring
        rw [this]
        exact abs_sub_le _ _ _
      · rw [h1.tsum_add h2, hmove]
        push_cast
        linarith
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg δ
  · have h : ∑' t, |v (t - (k : ℤ)) - v t| = ∑' t, |v (t + k) - v t| := by
      rw [← (Equiv.addRight (k : ℤ)).tsum_eq (fun t => |v (t - (k : ℤ)) - v t|)]
      exact tsum_congr fun t => by
        rw [Equiv.coe_addRight, add_sub_cancel_right, abs_sub_comm]
    rw [h, Int.cast_natCast, Nat.abs_cast]
    exact hnat k
  · simp only [sub_neg_eq_add, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    exact hnat k

private theorem step_bound (hφ : IsBump φ) (hn : 10 ≤ n) {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (hmin : ∀ a, |a| ≤ 0.1 → m ≤ φ a) (hlip : ∀ a b, |φ a - φ b| ≤ Λ * |a - b|) :
    ∑' t, |lineWeight φ n (t + 1) - lineWeight φ n t| ≤ 40 * Λ / m / n := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hZ := massLine_pos hφ hn
  have hZl := mass_lower hφ hn hm hmin
  have hpoint (t : ℤ) : |lineWeight φ n (t + 1) - lineWeight φ n t| ≤
      20 * Λ / m / (n : ℝ) ^ 2 := by
    have h1 : |rawLine φ n (t + 1) - rawLine φ n t| ≤ Λ / n := by
      refine (hlip _ _).trans_eq ?_
      have h : ((((t + 1 : ℤ) : ℝ) - ((n : ℝ) - 1) / 2) / n -
          ((t : ℝ) - ((n : ℝ) - 1) / 2) / n) = 1 / n := by
        push_cast
        ring
      rw [h, abs_of_pos (by positivity)]
      ring
    have h2 : |lineWeight φ n (t + 1) - lineWeight φ n t| =
        |rawLine φ n (t + 1) - rawLine φ n t| / massLine φ n := by
      rw [lineWeight, lineWeight, ← sub_div, abs_div, abs_of_pos hZ]
    rw [h2]
    calc |rawLine φ n (t + 1) - rawLine φ n t| / massLine φ n
        ≤ (Λ / n) / (m / 20 * n) := div_le_div₀ (by positivity) h1 (by positivity) hZl
      _ = _ := by field_simp
  have h := (tsum_window (n := n) (f := fun t => |lineWeight φ n (t + 1) - lineWeight φ n t|)
    (fun t ht => by
      rw [lineWeight_eq_zero hφ hn0 (by omega), lineWeight_eq_zero hφ hn0 (by omega),
        sub_self, abs_zero]) hpoint).2
  refine h.trans ?_
  have h3 : (n : ℝ) + 3 ≤ 2 * n := by linarith
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  field_simp
  ring

private theorem width_bound (hφ : IsBump φ) (hn : 10 ≤ n) {m M Λ : ℝ} (hm : 0 < m)
    (hM : 0 < M) (hΛ : 0 < Λ) (hmin : ∀ a, |a| ≤ 0.1 → m ≤ φ a) (hmax : ∀ a, φ a ≤ M)
    (hlip : ∀ a b, |φ a - φ b| ≤ Λ * |a - b|) :
    ∑' t, |lineWeight φ (n + 1) t - lineWeight φ n t| ≤
      2 * (40 * Λ / m + 2400 * M * Λ / m ^ 2) / n := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hZ := massLine_pos hφ hn
  have hZ' := massLine_pos hφ (show 10 ≤ n + 1 by omega)
  have hZl := mass_lower hφ hn hm hmin
  have hZl' : m / 20 * n ≤ massLine φ (n + 1) := by
    refine le_trans ?_ (mass_lower hφ (show 10 ≤ n + 1 by omega) hm hmin)
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
  have harg (t : ℤ) (ht1 : -1 ≤ t) (ht2 : t ≤ n + 1) :
      |rawLine φ (n + 1) t - rawLine φ n t| ≤ 2 * Λ / n := by
    refine (hlip _ _).trans ?_
    have h : (((t : ℝ) - (((n + 1 : ℕ) : ℝ) - 1) / 2) / ((n + 1 : ℕ) : ℝ) -
        ((t : ℝ) - ((n : ℝ) - 1) / 2) / n) = -((2 * t + 1) / (2 * n * (n + 1))) := by
      push_cast
      field_simp
      ring
    have ht1' : (-1 : ℝ) ≤ t := by exact_mod_cast ht1
    have ht2' : (t : ℝ) ≤ n + 1 := by exact_mod_cast ht2
    rw [h, abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < 2 * n * (n + 1) by positivity)]
    have h' : |2 * (t : ℝ) + 1| ≤ 4 * (n + 1) := by
      rw [abs_le]
      constructor <;> linarith
    calc Λ * (|2 * (t : ℝ) + 1| / (2 * n * (n + 1)))
        ≤ Λ * (4 * (n + 1) / (2 * n * (n + 1))) := by gcongr
      _ = _ := by field_simp; ring
  have hmass : |massLine φ (n + 1) - massLine φ n| ≤ 3 * Λ := by
    have hs := summable_rawLine hφ (show 0 < n + 1 by omega)
    have hs' := summable_rawLine hφ hn0
    have h := (tsum_window (n := n) (f := fun t => |rawLine φ (n + 1) t - rawLine φ n t|)
      (M := 2 * Λ / n) (fun t ht => by
        rw [rawLine_eq_zero hφ (by omega) (by omega), rawLine_eq_zero hφ hn0 (by omega),
          sub_self, abs_zero]) (fun t => by
        by_cases ht : -1 ≤ t ∧ t ≤ (n : ℤ) + 1
        · exact harg t ht.1 ht.2
        · rw [rawLine_eq_zero hφ (by omega) (by omega), rawLine_eq_zero hφ hn0 (by omega),
            sub_self, abs_zero]
          positivity))
    have hn' : |massLine φ (n + 1) - massLine φ n| ≤
        ∑' t, |rawLine φ (n + 1) t - rawLine φ n t| := by
      unfold massLine
      rw [← hs.tsum_sub hs']
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hs.sub hs').norm
    refine (hn'.trans h.2).trans ?_
    have h3 : ((n : ℝ) + 3) ≤ 3 / 2 * n := by linarith
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
    field_simp
  have hpoint (t : ℤ) (ht1 : -1 ≤ t) (ht2 : t ≤ n + 1) :
      |lineWeight φ (n + 1) t - lineWeight φ n t| ≤
        (40 * Λ / m + 2400 * M * Λ / m ^ 2 / 2) / (n : ℝ) ^ 2 * 1 := by
    have he : lineWeight φ (n + 1) t - lineWeight φ n t =
        (rawLine φ (n + 1) t - rawLine φ n t) / massLine φ (n + 1) +
          rawLine φ n t * (massLine φ n - massLine φ (n + 1)) /
            (massLine φ n * massLine φ (n + 1)) := by
      unfold lineWeight
      field_simp
      ring
    have h1 : |rawLine φ (n + 1) t - rawLine φ n t| / massLine φ (n + 1) ≤
        40 * Λ / m / (n : ℝ) ^ 2 := by
      calc _ ≤ (2 * Λ / n) / (m / 20 * n) :=
            div_le_div₀ (by positivity) (harg t ht1 ht2) (by positivity) hZl'
        _ = _ := by field_simp; ring
    have h2 : |rawLine φ n t * (massLine φ n - massLine φ (n + 1))| /
        (massLine φ n * massLine φ (n + 1)) ≤ 2400 * M * Λ / m ^ 2 / 2 / (n : ℝ) ^ 2 := by
      have hnum : |rawLine φ n t * (massLine φ n - massLine φ (n + 1))| ≤ M * (3 * Λ) := by
        rw [abs_mul, abs_of_nonneg (rawLine_nonneg hφ t), abs_sub_comm]
        exact mul_le_mul (hmax _) hmass (abs_nonneg _) hM.le
      calc _ ≤ M * (3 * Λ) / ((m / 20 * n) * (m / 20 * n)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul hZl hZl' (by positivity) hZ.le)
        _ = _ := by field_simp; ring
    rw [he, mul_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hZ', abs_of_pos (mul_pos hZ hZ'), add_div]
    exact add_le_add h1 h2
  have h := (tsum_window (n := n) (f := fun t => |lineWeight φ (n + 1) t - lineWeight φ n t|)
    (M := (40 * Λ / m + 2400 * M * Λ / m ^ 2 / 2) / (n : ℝ) ^ 2) (fun t ht => by
      rw [lineWeight_eq_zero hφ (by omega) (by omega), lineWeight_eq_zero hφ hn0 (by omega),
        sub_self, abs_zero]) (fun t => by
      by_cases ht : -1 ≤ t ∧ t ≤ (n : ℤ) + 1
      · exact (hpoint t ht.1 ht.2).trans_eq (mul_one _)
      · rw [lineWeight_eq_zero hφ (by omega) (by omega), lineWeight_eq_zero hφ hn0 (by omega),
          sub_self, abs_zero]
        positivity)).2
  refine h.trans ?_
  have h3 : (n : ℝ) + 3 ≤ 2 * n := by linarith
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
  have h4 : 2 * (n : ℝ) * ((40 * Λ / m + 2400 * M * Λ / m ^ 2 / 2) / (n : ℝ) ^ 2) =
      2 * (40 * Λ / m + 2400 * M * Λ / m ^ 2 / 2) / n := by
    field_simp
  rw [h4]
  apply div_le_div_of_nonneg_right _ hnr.le
  have : (0 : ℝ) ≤ 2400 * M * Λ / m ^ 2 := by positivity
  linarith

/-- Total variation of two interval weights: a shift by `δ` and lengths differing by at most
one cost `C (1 + |δ|) / n`. -/
theorem lineWeight_variation (hφ : IsBump φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n n' : ℕ, 10 ≤ n → n' = n ∨ n' = n + 1 → ∀ δ : ℤ,
      Summable (fun t => |lineWeight φ n' (t - δ) - lineWeight φ n t|) ∧
      ∑' t, |lineWeight φ n' (t - δ) - lineWeight φ n t| ≤ C * (1 + |(δ : ℝ)|) / n := by
  obtain ⟨m, M, Λ, hm, hM, hΛ, hmin, hmax, hlip⟩ := bump_constants hφ
  let C₁ := 40 * Λ / m
  let C₂ := 2 * (40 * Λ / m + 2400 * M * Λ / m ^ 2)
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun n n' hn hn' δ => ?_⟩
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn'10 : 10 ≤ n' := by omega
  have hn'0 : 0 < n' := by omega
  have hs1 := summable_shift hφ hn'0 δ
  have hsn' := summable_lineWeight hφ hn'0
  have hsn := summable_lineWeight hφ hn0
  refine ⟨(hs1.sub hsn).abs, ?_⟩
  have hsh : ∑' t, |lineWeight φ n' (t - δ) - lineWeight φ n' t| ≤ |(δ : ℝ)| * (C₁ / n) := by
    refine (shift_bound hsn' δ).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    refine (step_bound hφ hn'10 hm hΛ hmin hlip).trans ?_
    exact div_le_div_of_nonneg_left hC₁.le hnr (by exact_mod_cast (show n ≤ n' by omega))
  have hwd : ∑' t, |lineWeight φ n' t - lineWeight φ n t| ≤ C₂ / n := by
    rcases hn' with h | h
    · subst n'
      simp only [sub_self, abs_zero, tsum_zero]
      positivity
    · subst n'
      exact width_bound hφ hn hm hM hΛ hmin hmax hlip
  refine ((hs1.sub hsn).abs.tsum_le_tsum (fun t => abs_sub_le _ (lineWeight φ n' t) _)
    ((hs1.sub hsn').abs.add (hsn'.sub hsn).abs)).trans ?_
  rw [(hs1.sub hsn').abs.tsum_add (hsn'.sub hsn).abs]
  refine (add_le_add hsh hwd).trans ?_
  have hd := abs_nonneg (δ : ℝ)
  have h : |(δ : ℝ)| * (C₁ / n) + C₂ / n = (C₁ * |(δ : ℝ)| + C₂) / n := by ring
  rw [h]
  apply div_le_div_of_nonneg_right _ hnr.le
  nlinarith [mul_nonneg hC₂.le hd]

end SigmaModel.GridStrip
