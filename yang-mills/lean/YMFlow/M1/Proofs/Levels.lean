module

public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
import YMFlow.Lib.Laplace.Laplace01

public section

namespace YMFlow.M1.Levels

/-- The thresholds for large `β`. -/
theorem threshold (βs k ε c : ℝ) (hk : 0 < k) (hε : 0 < ε) (hc : 0 < c) :
    ∃ B : ℝ, ∀ β : ℝ, B ≤ β →
      βs + k ≤ β ∧ 2 * k ≤ β ∧ 2 * βs + 2 * k ≤ β ∧ 1 ≤ β ∧
      k * (2 * (c⁻¹ * Real.log β + 1) + 1) ≤ ε * (β - βs - k) ∧
      4 * k * (c⁻¹ * Real.log β + 1) ≤ ε * β := by
  set q := c⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr hc
  set a := ε / (8 * k * q) with ha
  have ha0 : 0 < a := by positivity
  have hqa : q * a = ε / (8 * k) := by rw [ha]; field_simp
  set C := -Real.log a - 1 with hC
  have hlog : ∀ β : ℝ, 0 < β → Real.log β ≤ a * β + C := by
    intro β hβ
    have h1 := Real.log_le_sub_one_of_pos (mul_pos ha0 hβ)
    rw [Real.log_mul ha0.ne' hβ.ne'] at h1
    rw [hC]; linarith
  set D1 := 2 * k * q * C + 3 * k + ε * βs + ε * k with hD1
  set D2 := 4 * k * q * C + 4 * k with hD2
  have hε3 : 0 < 3 * ε / 4 := by positivity
  have hε2 : 0 < ε / 2 := by positivity
  refine ⟨max (max (max (max (βs + k) (2 * k)) (2 * βs + 2 * k)) 1)
    (max (D1 / (3 * ε / 4)) (D2 / (ε / 2))), fun β hβ => ?_⟩
  have b1 : βs + k ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _) |>.trans (le_max_left _ _)) hβ
  have b2 : 2 * k ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _) |>.trans (le_max_left _ _)) hβ
  have b3 : 2 * βs + 2 * k ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)
    |>.trans (le_max_left _ _)) hβ
  have b4 : 1 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have b5 : D1 / (3 * ε / 4) ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have b6 : D2 / (ε / 2) ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  rw [div_le_iff₀ hε3] at b5
  rw [div_le_iff₀ hε2] at b6
  have hl := hlog β (by linarith)
  have hql : q * Real.log β ≤ q * (a * β + C) := mul_le_mul_of_nonneg_left hl hq0.le
  have hkq : k * (q * Real.log β) ≤ k * (q * (a * β + C)) := mul_le_mul_of_nonneg_left hql hk.le
  have hka : k * (q * a) = ε / 8 := by rw [hqa]; field_simp
  refine ⟨b1, b2, b3, b4, ?_, ?_⟩
  · have : k * (q * (a * β + C)) = ε / 8 * β + k * q * C := by
      have : k * (q * (a * β)) = (k * (q * a)) * β := by ring
      rw [hka] at this
      linarith [this]
    nlinarith [hkq, this, b5]
  · have : k * (q * (a * β + C)) = ε / 8 * β + k * q * C := by
      have : k * (q * (a * β)) = (k * (q * a)) * β := by ring
      rw [hka] at this
      linarith [this]
    nlinarith [hkq, this, b6]

theorem hseq_eq (N b : ℕ) (βs k : ℝ) (hk : kappa N * Real.log b = k) (n m : ℕ) :
    hseq N b βs n m = βs + k * ((n : ℝ) - m) := by
  rw [← hk]; unfold hseq; ring

/-- Induction on the levels: `U_m` is defined and `β_m` is in the cone, while `n - j ≥ 1 + 2εj`. -/
theorem flow_bounds {N : ℕ} {ε : ℝ} (K : Construction N ε) (F : Flow K) (k : ℝ)
    (hkd : kappa N * Real.log K.b = k) (hk : 0 < k) (β : ℝ) (h0 : F.βs 0 = β)
    (hn1 : β < K.βstar + k * ((F.n : ℝ) + 1)) (hn2 : K.βstar + k * (F.n : ℝ) ≤ β) :
    ∀ m : ℕ, (∀ j < m, 1 + 2 * ε * j ≤ (F.n : ℝ) - j) → F.Def m ∧
      β - (1 + ε) * m * k ≤ F.βs m ∧ F.βs m ≤ β - (1 - ε) * m * k := by
  have hε := K.ε_pos
  have hβs := K.three_le_βstar
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, ?_, ?_⟩ <;> simp [h0]
  | succ m ih =>
    intro hC
    obtain ⟨hD, hlo, hhi⟩ := ih (fun j hj => hC j (by omega))
    have hCm := hC m (Nat.lt_succ_self m)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hεm : 0 ≤ ε * m := by positivity
    have hnm : (m : ℝ) + 1 ≤ F.n := by nlinarith
    have hnm' : m + 1 ≤ F.n := by exact_mod_cast hnm
    have hp1 : 0 ≤ k * ((F.n : ℝ) - m - 1 - 2 * ε * m) := mul_nonneg hk.le (by linarith)
    have hp2 : 0 ≤ ε * m * k := by positivity
    have hwin : hseq N K.b K.βstar F.n m / 2 ≤ F.βs m ∧ F.βs m ≤ 2 * hseq N K.b K.βstar F.n m := by
      rw [hseq_eq N K.b K.βstar k hkd]
      constructor <;> nlinarith
    have hD1 : F.Def (m + 1) := by
      refine ⟨hnm', fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact hD.2 j h
      · subst h; exact hwin
    have hr := F.rough m hD1
    rw [hkd] at hr
    have hr' : |F.βs (m + 1) - F.βs m + k| ≤ ε * k := by
      have : ε * kappa N * Real.log K.b = ε * (kappa N * Real.log K.b) := by ring
      rw [this, hkd] at hr; exact hr
    obtain ⟨hr1, hr2⟩ := abs_le.mp hr'
    refine ⟨hD1, ?_, ?_⟩ <;> push_cast <;> nlinarith [mul_nonneg hε.le hk.le]

/-- The drift of Statement 2.11 over `d` steps. -/
theorem drift {N : ℕ} {ε : ℝ} (K : Construction N ε) (hweak : _root_.YMFlow.Weak.Stmt N ε K)
    (F : Flow K) (a : ℕ) : ∀ d : ℕ, F.Def (a + d) →
      F.βs (a + d) ≤ F.βs a ∧ F.βs a - 2 * (kappa N * Real.log K.b) * d ≤ F.βs (a + d) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hD
    rw [← Nat.add_assoc] at hD ⊢
    obtain ⟨h1, h2⟩ := ih hD.prev
    obtain ⟨h3, h4⟩ := hweak F (a + d) hD
    push_cast
    constructor <;> linarith

/-- The numerical consequences of `M ≤ (1-3ε) n` and `2I + 1 ≤ ε n` for the levels `m ≤ M + I`. -/
theorem level_arith {ε n : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hn : 0 ≤ n) {M I m : ℕ}
    (hM : (M : ℝ) ≤ (1 - 3 * ε) * n) (hE : 2 * (I : ℝ) + 1 ≤ ε * n) (hm : m ≤ M + I) :
    1 + 2 * ε * m ≤ n - m ∧ (1 + ε) * m ≤ (1 - 2 * ε) * n + 2 * I := by
  have hm' : (m : ℝ) ≤ M + I := by exact_mod_cast hm
  have hI : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hεn : 0 ≤ ε ^ 2 * n := by positivity
  have e1 : (1 + 2 * ε) * M ≤ (1 - ε) * n := by
    have := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ 1 + 2 * ε)
    nlinarith
  have e2 : (1 + ε) * M ≤ (1 - 2 * ε) * n := by
    have := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ 1 + ε)
    nlinarith
  have e3 := mul_le_mul_of_nonneg_left hm' (by linarith : 0 ≤ 1 + 2 * ε)
  have e4 := mul_le_mul_of_nonneg_left hm' (by linarith : 0 ≤ 1 + ε)
  constructor <;> nlinarith [mul_nonneg hε.le hI]

/-- The flow part of (ii). -/
theorem flow_part {N : ℕ} {ε : ℝ} (K : Construction N ε) (hweak : _root_.YMFlow.Weak.Stmt N ε K)
    (F : Flow K) (k : ℝ) (hkd : kappa N * Real.log K.b = k) (hk : 0 < k) (β : ℝ)
    (h0 : F.βs 0 = β) (hn1 : β < K.βstar + k * ((F.n : ℝ) + 1))
    (hn2 : K.βstar + k * (F.n : ℝ) ≤ β) (M I : ℕ) (hM : (M : ℝ) ≤ (1 - 3 * ε) * F.n)
    (hE : 2 * (I : ℝ) + 1 ≤ ε * F.n) (hI : 4 * k * I ≤ ε * β) :
    (∀ m ≤ M + I + 1, F.Def m) ∧ (∀ m ≤ M + I, ε * β ≤ F.βs m ∧ F.βs m ≤ β) ∧
      (∀ i ≤ I, F.βs M / 2 ≤ F.βs (M + i) ∧ F.βs (M + i) ≤ F.βs M) := by
  have hε := K.ε_pos
  have hε4 := K.ε_le
  have hβs := K.three_le_βstar
  have hn0 : (0 : ℝ) ≤ F.n := Nat.cast_nonneg _
  have hDef : ∀ m ≤ M + I + 1, F.Def m ∧ β - (1 + ε) * m * k ≤ F.βs m ∧
      F.βs m ≤ β - (1 - ε) * m * k := fun m hm =>
    flow_bounds K F k hkd hk β h0 hn1 hn2 m fun j hj =>
      (level_arith hε hε4 hn0 hM hE (by omega : j ≤ M + I)).1
  have hlow : ∀ m ≤ M + I, ε * β ≤ F.βs m := by
    intro m hm
    have h1 := (hDef m (by omega)).2.1
    have h2 := (level_arith hε hε4 hn0 hM hE hm).2
    have h3 := mul_le_mul_of_nonneg_right h2 hk.le
    have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
    have h4 : (1 - 2 * ε) * (k * F.n) ≤ (1 - 2 * ε) * (β - K.βstar) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  refine ⟨fun m hm => (hDef m hm).1, fun m hm => ⟨hlow m hm, ?_⟩, fun i hi => ?_⟩
  · have := (drift K hweak F 0 m (by simpa using (hDef m (by omega)).1)).1
    simpa [h0] using this
  · have hD : F.Def (M + i) := (hDef (M + i) (by omega)).1
    obtain ⟨d1, d2⟩ := drift K hweak F M i hD
    rw [hkd] at d2
    have hiI : (i : ℝ) ≤ I := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_left hiI (by linarith : 0 ≤ 4 * k)
    have := hlow M (by omega)
    constructor <;> nlinarith

theorem steps_spec {N : ℕ} {ε : ℝ} (K : Construction N ε) (k : ℝ)
    (hkd : kappa N * Real.log K.b = k) (hk : 0 < k) (β : ℝ) (hβ : K.βstar ≤ β) :
    K.βstar + k * (K.stepsM1 β : ℝ) ≤ β ∧ β < K.βstar + k * ((K.stepsM1 β : ℝ) + 1) := by
  have hx : 0 ≤ (β - K.βstar) / k := div_nonneg (by linarith) hk.le
  have e : K.stepsM1 β = ⌊(β - K.βstar) / k⌋₊ := by rw [Construction.stepsM1, hkd]
  rw [e]
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((β - K.βstar) / k)
  rw [le_div_iff₀ hk] at h1
  rw [div_lt_iff₀ hk] at h2
  constructor <;> nlinarith

theorem levelM_spec {N : ℕ} {ε : ℝ} (K : Construction N ε) (β : ℝ) :
    (K.levelM β : ℝ) ≤ (1 - 3 * ε) * (K.stepsM1 β : ℝ) ∧
      (1 - 3 * ε) * (K.stepsM1 β : ℝ) < (K.levelM β : ℝ) + 1 := by
  have hε := K.ε_le
  have hx : 0 ≤ (1 - 3 * ε) * (K.stepsM1 β : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one _⟩

/-- Conclusions (i), (iii) and (iv) of Statement 3.1 at a given `β`. -/
theorem scalar_part {N : ℕ} {ε : ℝ} (K : Construction N ε) (k : ℝ)
    (hkd : kappa N * Real.log K.b = k) (hk : 0 < k) (β : ℝ) (hβ : K.βstar ≤ β)
    (_h1 : K.βstar + k ≤ β) (_h2 : 2 * k ≤ β) (h3 : 2 * K.βstar + 2 * k ≤ β) (I : ℕ)
    (hE : 2 * (I : ℝ) + 1 ≤ ε * K.stepsM1 β) :
    1 ≤ K.stepsM1 β ∧
    hseq N K.b K.βstar (K.stepsM1 β) 0 / 2 ≤ β ∧ β ≤ 2 * hseq N K.b K.βstar (K.stepsM1 β) 0 ∧
    (∀ m ≤ K.levelM β + I, ε * K.stepsM1 β ≤ (K.stepsM1 β : ℝ) - m) ∧
    3 * ε * K.stepsM1 β ≤ (K.stepsM1 β : ℝ) - K.levelM β ∧
    Real.exp (ε * β / (2 * kappa N)) ≤ (K.b : ℝ) ^ (ε * K.stepsM1 β) ∧
    (1 - 3 * ε) * β / kappa N - (K.βstar / kappa N + 2 * Real.log K.b) ≤
      Real.log ((K.b : ℝ) ^ K.levelM β) := by
  have hε := K.ε_pos
  have hε4 := K.ε_le
  have hβs := K.three_le_βstar
  have hκ : 0 < kappa N := Lib.Laplace.kappa_pos N K.two_le_N
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (by have := K.three_le_b; omega : 1 < K.b)
  have hlb : 0 < Real.log K.b := Real.log_pos hb
  obtain ⟨s1, s2⟩ := steps_spec K k hkd hk β hβ
  obtain ⟨m1, m2⟩ := levelM_spec K β
  set n := K.stepsM1 β with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by
      by_contra h
      push Not at h
      nlinarith
    exact_mod_cast this
  have hh : hseq N K.b K.βstar n 0 = K.βstar + k * n := by
    rw [hseq_eq N K.b K.βstar k hkd]; simp
  have hEn : ε * n ≤ n - K.levelM β - I := by nlinarith
  refine ⟨hn1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]; linarith
  · rw [hh]; linarith
  · intro m hm
    have : (m : ℝ) ≤ K.levelM β + I := by exact_mod_cast hm
    linarith
  · linarith
  · rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp, div_le_iff₀ (by positivity)]
    have : β ≤ 2 * (k * n) := by linarith
    have h4 := mul_le_mul_of_nonneg_left this hε.le
    rw [← hkd] at h4
    nlinarith
  · rw [Real.log_pow]
    have e : (1 - 3 * ε) * β / kappa N - (K.βstar / kappa N + 2 * Real.log K.b) =
        ((1 - 3 * ε) * β - K.βstar - 2 * k) / kappa N := by
      rw [← hkd]; field_simp; ring
    rw [e, div_le_iff₀ hκ]
    have h5 : (0 : ℝ) ≤ 1 - 3 * ε := by linarith
    have h6 := mul_le_mul_of_nonneg_left (by linarith : β - K.βstar - k ≤ k * n) h5
    have h7 : ((1 - 3 * ε) * n - 1) * k ≤ K.levelM β * k :=
      mul_le_mul_of_nonneg_right (by linarith) hk.le
    rw [← hkd] at h7 ⊢
    nlinarith [mul_nonneg h5 hk.le, mul_nonneg h5 (by linarith : 0 ≤ K.βstar)]

theorem istar_lt (cstar β : ℝ) (hc : 0 < cstar) (hβ : 1 ≤ β) :
    (levelIstar cstar β : ℝ) < cstar⁻¹ * Real.log β + 1 :=
  Nat.ceil_lt_add_one (mul_nonneg (inv_pos.mpr hc).le (Real.log_nonneg hβ))

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.Weak.Stmt N ε K → _root_.YMFlow.Levels.Stmt N ε K := by
  intro N ε K hweak cstar hc0 hc1
  have hε := K.ε_pos
  have hκ : 0 < kappa N := Lib.Laplace.kappa_pos N K.two_le_N
  have hb : (1 : ℝ) < K.b := by exact_mod_cast (by have := K.three_le_b; omega : 1 < K.b)
  have hk : 0 < kappa N * Real.log K.b := mul_pos hκ (Real.log_pos hb)
  obtain ⟨B, hB⟩ := threshold K.βstar _ ε cstar hk hε hc0
  have hβs := K.three_le_βstar
  -- the conclusions at each `β ≥ max B β*`
  have key : ∀ β : ℝ, max B K.βstar ≤ β →
      (K.βstar + kappa N * Real.log K.b * (K.stepsM1 β : ℝ) ≤ β ∧
        β < K.βstar + kappa N * Real.log K.b * ((K.stepsM1 β : ℝ) + 1)) ∧
      2 * (levelIstar cstar β : ℝ) + 1 ≤ ε * K.stepsM1 β ∧
      4 * (kappa N * Real.log K.b) * (levelIstar cstar β : ℝ) ≤ ε * β := by
    intro β hβ
    have hβB := le_trans (le_max_left _ _) hβ
    have hβ0 := le_trans (le_max_right _ _) hβ
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hB β hβB
    obtain ⟨s1, s2⟩ := steps_spec K _ rfl hk β hβ0
    have hi := istar_lt cstar β hc0 g4
    refine ⟨⟨s1, s2⟩, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hi.le (by linarith : 0 ≤ 2 * (kappa N * Real.log K.b))
      have h7 : 0 ≤ ε * K.stepsM1 β - (2 * (levelIstar cstar β : ℝ) + 1) := by
        by_contra h
        push Not at h
        nlinarith
      linarith
    · have := mul_le_mul_of_nonneg_left hi.le (by linarith : 0 ≤ 4 * (kappa N * Real.log K.b))
      nlinarith
  refine ⟨max B K.βstar, ⟨le_max_right _ _, fun β hβ => ?_⟩, fun β hβ L hL => ?_⟩
  · have hβB := le_trans (le_max_left _ _) hβ
    have hβ0 := le_trans (le_max_right _ _) hβ
    obtain ⟨⟨s1, s2⟩, hE, hI⟩ := key β hβ
    obtain ⟨g1, g2, g3, g4, -, -⟩ := hB β hβB
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := scalar_part K _ rfl hk β hβ0 g1 g2 g3 _ hE
    refine ⟨c1, c2, c3, c4, c5, c6, c7, fun L _ F hF => ?_⟩
    obtain ⟨hFn, -, hF0⟩ := hF
    obtain ⟨d1, d2, d3⟩ := flow_part K hweak F _ rfl hk β hF0 (by rw [hFn]; exact s2)
      (by rw [hFn]; exact s1) (K.levelM β) (levelIstar cstar β)
      (by rw [hFn]; exact (levelM_spec K β).1) (by rw [hFn]; exact hE) hI
    refine ⟨d1, d2, d3, fun m _ => ?_⟩
    show 4 ∣ ((sideAt K.b K.b_pos F.n F.L' m : ℕ+) : ℕ)
    simp only [sideAt, PNat.mk_coe]
    exact (K.four_dvd_L₀.trans F.dvd_L').trans (dvd_mul_left _ _)
  · have hβB := le_trans (le_max_left _ _) hβ
    have hβ0 := le_trans (le_max_right _ _) hβ
    obtain ⟨⟨s1, s2⟩, hE, hI⟩ := key β hβ
    obtain ⟨g1, g2, g3, g4, -, -⟩ := hB β hβB
    obtain ⟨c1, c2, c3, -⟩ := scalar_part K _ rfl hk β hβ0 g1 g2 g3 _ hE
    obtain ⟨q, hq⟩ := hL
    have hq' : ((K.sideM1 β : ℕ+) : ℕ) = K.L₀ * K.b ^ K.stepsM1 β := rfl
    rw [hq'] at hq
    have hpos : 0 < K.L₀ * q := by
      rcases Nat.eq_zero_or_pos (K.L₀ * q) with h | h
      · exfalso
        have e : (L : ℕ) = (K.L₀ * q) * K.b ^ K.stepsM1 β := by rw [hq]; ring
        rw [h, zero_mul] at e
        exact L.ne_zero e
      · exact h
    obtain ⟨F, hFn, hFL, hF0⟩ := Flow.exists_flow K (K.stepsM1 β) c1 ⟨K.L₀ * q, hpos⟩
      (Dvd.intro _ rfl) β c2 c3
    refine ⟨F, hFn, ?_, hF0⟩
    rw [hFL, hFn]
    simp only [PNat.mk_coe]
    rw [hq]; ring

end YMFlow.M1.Levels
