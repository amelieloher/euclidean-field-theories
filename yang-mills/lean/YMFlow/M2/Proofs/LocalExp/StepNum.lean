module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Proofs.LocalExp.StepAlg
public import YMFlow.M2.Proofs.LocalExp.Beta
public import YMFlow.M2.Proofs.LocalExp.Cauchy

/-!
# p.local, Step 3 (12:350-354): the size of the factors

With `n = 2q+3`, `s = β_m^{-1/2}`, `s' = β_{m+i}^{-1/2}`, `ϱ' = (β_{m+i}/β_{m+i+1})^{1/2}`: the factors of
`step_diff` are at most `C (1+i)^{q+2} β_m^{-q-2}` if `B (2+i)^2 ≤ β_m`. Replacing `(s', ϱ')` by
`(s̃_i(s), ϱ̃_i(s))` costs `C(1+i) β_m^{-n-1}` (l.betaexp), and the Taylor remainder of
`s̃_i^p ϱ̃_i^d` is bounded by Cauchy's estimate on the disc of radius `(c/(2+i))^{1/2}`.
-/

public section

open Finset Metric

namespace YMFlow.M2.Proofs.LocalExp

open YMFlow M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ}

theorem pow_sub_le {x y δ : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (h : |x - y| ≤ δ) (p : ℕ) :
    |x ^ p - y ^ p| ≤ p * 2 ^ p * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  induction p with
  | zero => simp
  | succ p ih =>
    have e : x ^ (p + 1) - y ^ (p + 1) = x * (x ^ p - y ^ p) + (x - y) * y ^ p := by ring
    have hyp : |y ^ p| ≤ 2 ^ p := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy p
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |x| * |x ^ p - y ^ p| + |x - y| * |y ^ p| ≤ 2 * (p * 2 ^ p * δ) + δ * 2 ^ p := by gcongr
      _ ≤ ((p + 1 : ℕ) : ℝ) * 2 ^ (p + 1) * δ := by
        have : 0 ≤ δ * 2 ^ p := by positivity
        push_cast; rw [pow_succ]; nlinarith

theorem prod_sub_le {x x' y y' δ : ℝ} (hx : |x| ≤ 2) (hx' : |x'| ≤ 2) (hy : |y| ≤ 2) (hy' : |y'| ≤ 2)
    (h : |x - x'| ≤ δ) (h' : |y - y'| ≤ δ) (p d : ℕ) :
    |x ^ p * y ^ d - x' ^ p * y' ^ d| ≤ ((p : ℝ) + d) * 2 ^ (p + d) * δ := by
  have h1 := pow_sub_le hx hx' h p
  have h2 := pow_sub_le hy hy' h' d
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have h3 : |y ^ d| ≤ 2 ^ d := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy d
  have h4 : |x' ^ p| ≤ 2 ^ p := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx' p
  rw [show x ^ p * y ^ d - x' ^ p * y' ^ d = (x ^ p - x' ^ p) * y ^ d + x' ^ p * (y ^ d - y' ^ d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ (p * 2 ^ p * δ) * 2 ^ d + 2 ^ p * (d * 2 ^ d * δ) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- The Taylor remainder of `s̃_i^p ϱ̃_i^d`, times `s^l`. -/
theorem sr_remainder (a : ℕ → ℕ → ℝ) (m n i : ℕ) {c : ℝ} (hc : 0 < c)
    (hden : ∀ z : ℂ, ‖z‖ ≤ c / (1 + ((i + 1 : ℕ) : ℝ)) → ∀ i' < i + 1,
      1 + ∑ h ∈ Finset.Icc 1 n, (a (m + i') h : ℂ) * zflowC a m n i' z ^ h ≠ 0)
    (hb0 : ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4)
    (hb1 : ∀ z : ℂ, ‖z‖ ≤ c / (1 + ((i + 1 : ℕ) : ℝ)) → ‖zflowC a m n (i + 1) z - z‖ ≤ ‖z‖ / 4)
    {R s : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hR2 : R ^ 2 ≤ c / (2 + (i : ℝ))) (hs : 0 ≤ s) (hsR : s ≤ R / 2)
    {l : ℕ} (hl : l ≤ n) (p d : ℕ) :
    |sTilde a m n i s| ≤ 2 ∧ |rhoTilde a m n i s| ≤ 2 ∧
    s ^ l * |sr a m n i p d s - ∑ r ∈ range (n + 1 - l), tau a m n i r p d * s ^ r| ≤
      2 * 2 ^ (p + d) * (s / R) ^ (n + 1) := by
  obtain ⟨S, Rh, hS, hRh, hb, hre⟩ := tilde_package a m n c hc i hden hb0 hb1 R hR2
  have hmem : (s : ℂ) ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs]; linarith
  have habs : |s| ≤ R := by rw [abs_of_nonneg hs]; linarith
  have e1 := (hre s habs).1
  have e2 := (hre s habs).2
  have b1 := (hb _ hmem).1
  have b2 := (hb _ hmem).2
  rw [e1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hs] at b1
  rw [e2, Complex.norm_real, Real.norm_eq_abs] at b2
  refine ⟨by linarith, b2, ?_⟩
  have hM : ∀ z ∈ closedBall (0 : ℂ) R, ‖S z ^ p * Rh z ^ d‖ ≤ 2 ^ (p + d) := fun z hz => by
    have h1 := hb z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.1 hz).trans hR1
    rw [norm_mul, norm_pow, norm_pow, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (by linarith [h1.1]) p)
      (pow_le_pow_left₀ (norm_nonneg _) h1.2 d) (by positivity) (by positivity)
  have h := taylor_remainder_re (fun z => S z ^ p * Rh z ^ d) (sr a m n i p d) R (2 ^ (p + d)) hR
    ((hS.pow p).mul (hRh.pow d)) hM (fun x hx => by
      rw [(hre x hx.le).1, (hre x hx.le).2, sr, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]) (n - l) s (by rw [abs_of_nonneg hs]; exact hsR)
  rw [abs_of_nonneg hs, show n - l + 1 = n + 1 - l by omega] at h
  have hsl : s ^ l ≤ (s / R) ^ l := pow_le_pow_left₀ hs (by rw [le_div_iff₀ hR]; nlinarith) l
  calc _ ≤ (s / R) ^ l * (2 * 2 ^ (p + d) * (s / R) ^ (n + 1 - l)) :=
        mul_le_mul hsl h (abs_nonneg _) (by positivity)
    _ = 2 * 2 ^ (p + d) * ((s / R) ^ l * (s / R) ^ (n + 1 - l)) := by ring
    _ = _ := by rw [← pow_add, show l + (n + 1 - l) = n + 1 by omega]

/-- The consequences of `B(2+i)² ≤ β` used below. -/
theorem thresholds {c C B β i : ℝ} (hB1 : 1 ≤ B) (hBC : 4 * |C| ≤ B) (hBc : 4 / c ≤ B)
    (hi : 0 ≤ i) (h : B * (2 + i) ^ 2 ≤ β) :
    1 ≤ β ∧ C ≤ β ∧ i + 1 ≤ Real.sqrt β ∧ 4 * (2 + i) / c ≤ β ∧ 4 * |C| * (1 + i) ≤ β := by
  have h2 : (2 + i) ≤ (2 + i) ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ (2 + i) ^ 2 := by nlinarith
  have h4 : B ≤ β := by nlinarith
  have h5 : B * (2 + i) ≤ β := by nlinarith
  have hC := abs_nonneg C
  refine ⟨by linarith, by linarith [le_abs_self C], Real.le_sqrt_of_sq_le (by nlinarith), ?_, by nlinarith⟩
  calc 4 * (2 + i) / c = 4 / c * (2 + i) := by ring
    _ ≤ B * (2 + i) := by gcongr
    _ ≤ β := h5

/-- `(s', ϱ')` against `(s̃_i(s), ϱ̃_i(s))`, one bound for both (from `beta_close`). -/
theorem betas_le {K : Construction N ε} (n : ℕ) (a : ℕ → ℕ → ℝ) {c C : ℝ}
    (hI : ∀ m i : ℕ, ∀ z : ℂ, ‖z‖ ≤ c / (1 + (i : ℝ)) → ‖zflowC a m n i z - z‖ ≤ ‖z‖ / 4)
    (hII : ∀ (F : Flow K) (m i : ℕ), C ≤ F.βs m → (i : ℝ) ≤ Real.sqrt (F.βs m) → F.Def (m + i) →
      |(F.βs (m + i))⁻¹ - zflow a m n i (F.βs m)⁻¹| ≤ C * (1 + (i : ℝ)) * F.βs m ^ (-((n : ℝ) + 2)))
    (Fl : Flow K) (m i : ℕ) (hβ1 : 1 ≤ Fl.βs m) (hCβ : |C| ≤ Fl.βs m)
    (hiβ : (i : ℝ) + 1 ≤ Real.sqrt (Fl.βs m)) (hdef : Fl.Def (m + (i + 1)))
    (hinv2 : (Fl.βs m)⁻¹ ≤ c / (1 + ((i + 1 : ℕ) : ℝ))) (hCiβ : 4 * |C| * (1 + (i : ℝ)) ≤ Fl.βs m) :
    |Fl.βs (m + i) ^ (-(1 / 2 : ℝ)) - sTilde a m n i (Fl.βs m ^ (-(1 / 2 : ℝ)))| ≤
        24 * |C| * (1 + (i : ℝ)) * Fl.βs m ^ (-((n : ℝ) + 1)) ∧
      |Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1))) - rhoTilde a m n i (Fl.βs m ^ (-(1 / 2 : ℝ)))| ≤
        24 * |C| * (1 + (i : ℝ)) * Fl.βs m ^ (-((n : ℝ) + 1)) := by
  set β := Fl.βs m with hβ
  have hβ0 : 0 < β := by linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hsm : |C| * (1 + (i : ℝ)) * β ^ (-((n : ℝ) + 2)) ≤ β⁻¹ / 4 := by
    have h1 : β ^ (-((n : ℝ) + 2)) ≤ β ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h2 : β ^ (-(2 : ℝ)) = β⁻¹ * β⁻¹ := by
      rw [Real.rpow_neg hβ0.le, Real.rpow_two, sq, mul_inv]
    calc _ ≤ |C| * (1 + (i : ℝ)) * (β⁻¹ * β⁻¹) := by rw [← h2]; gcongr
      _ ≤ β / 4 * (β⁻¹ * β⁻¹) := by gcongr; linarith
      _ = _ := by field_simp
  obtain ⟨hs, hr⟩ := beta_close n a (C := |C|) hI
    (fun F m i h1 h2 h3 => (hII F m i ((le_abs_self _).trans h1) h2 h3).trans (by
      have h0 : 0 ≤ F.βs m := (abs_nonneg C).trans h1
      gcongr; exact le_abs_self C))
    Fl m i hCβ (by push_cast; linarith)
    hdef hinv2 hsm
  set s := β ^ (-(1 / 2 : ℝ)) with hsdef
  set δ : ℝ := 24 * |C| * (1 + (i : ℝ)) * β ^ (-((n : ℝ) + 1)) with hδ
  have hs' : |Fl.βs (m + i) ^ (-(1 / 2 : ℝ)) - sTilde a m n i s| ≤ δ := hs.trans (by
    have : β ^ (-((n : ℝ) + 3 / 2)) ≤ β ^ (-((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    rw [hδ]
    have hC0 : 0 ≤ |C| * (1 + (i : ℝ)) := by positivity
    have : |C| * (1 + (i : ℝ)) * β ^ (-((n : ℝ) + 3 / 2)) ≤ |C| * (1 + (i : ℝ)) * β ^ (-((n : ℝ) + 1)) := by
      gcongr
    have h0 : 0 ≤ |C| * (1 + (i : ℝ)) * β ^ (-((n : ℝ) + 1)) := by positivity
    linarith)
  have hr' : |Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1))) - rhoTilde a m n i s| ≤ δ := hr.trans (by
    rw [hδ, show 8 * |C| * (3 + 2 * (i : ℝ)) = 24 * |C| * (1 + 2 / 3 * (i : ℝ)) by ring]
    gcongr; linarith)
  exact ⟨hs', hr'⟩

/-- The two errors of a factor: the replacement of `(x, y)` by `(x', y')` and the Taylor remainder. -/
theorem factor_le {x x' y y' δ s S Z : ℝ} {n p d : ℕ} (l : ℕ) (hx : |x| ≤ 2) (hx' : |x'| ≤ 2)
    (hy : |y| ≤ 2) (hy' : |y'| ≤ 2) (h : |x - x'| ≤ δ) (h' : |y - y'| ≤ δ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hpd : p + d ≤ 3 * n) (hZ : 0 ≤ Z) (hr : s ^ l * |x' ^ p * y' ^ d - S| ≤ 2 * 2 ^ (p + d) * Z) :
    |s ^ l * (x ^ p * y ^ d - S)| ≤ 3 * n * 2 ^ (3 * n) * δ + 2 * 2 ^ (3 * n) * Z := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h
  have h1 := prod_sub_le hx hx' hy hy' h h' p d
  have hpd' : ((p : ℝ) + d) ≤ 3 * n := by exact_mod_cast hpd
  have h2pd : (2 : ℝ) ^ (p + d) ≤ 2 ^ (3 * n) := pow_le_pow_right₀ (by norm_num) hpd
  rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 l)]
  calc _ ≤ s ^ l * (((p : ℝ) + d) * 2 ^ (p + d) * δ + |x' ^ p * y' ^ d - S|) := by
        gcongr
        exact (abs_sub_le _ _ _).trans (add_le_add h1 le_rfl)
    _ = s ^ l * (((p : ℝ) + d) * 2 ^ (p + d) * δ) + s ^ l * |x' ^ p * y' ^ d - S| := by ring
    _ ≤ 1 * (3 * n * 2 ^ (3 * n) * δ) + 2 * 2 ^ (3 * n) * Z := by
        refine add_le_add ?_ (hr.trans (by gcongr))
        have := pow_le_one₀ (n := l) hs0 hs1
        gcongr
    _ = _ := by ring

/-- **The factors of one step** (12:350-354). -/
theorem gfac_bound {K : Construction N ε} (hBE : BetaExp.Stmt N ε K) (q n : ℕ)
    (hn : n = 2 * q + 3) (Fd : PertFlow K n) : ∃ Cg B : ℝ, 0 ≤ Cg ∧ 1 ≤ B ∧ ∀ (Fl : Flow K) (m i : ℕ),
      B * (2 + (i : ℝ)) ^ 2 ≤ Fl.βs m → Fl.Def (m + (i + 1)) →
      Fl.βs (m + i) ≤ 2 * Fl.βs (m + (i + 1)) →
      ∀ l ≤ n, ∀ p ≤ n, ∀ d ≤ 2 * n,
        |gfac Fd.a m n i (Fl.βs m ^ (-(1 / 2 : ℝ))) (Fl.βs (m + i) ^ (-(1 / 2 : ℝ)))
          (Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1)))) l p d| ≤
          Cg * (1 + (i : ℝ)) ^ (q + 2) * Fl.βs m ^ (-((q : ℝ) + 2)) := by
  obtain ⟨c, C, hc, hI, hII⟩ := hBE n (by omega) Fd
  set c' := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  refine ⟨3 * n * 2 ^ (3 * n) * (24 * |C|) + 2 * 2 ^ (3 * n) * (2 / c') ^ (q + 2),
    max 1 (max (4 * |C|) (4 / c')), by positivity, le_max_left _ _, ?_⟩
  intro Fl m i hβB hdef hratio l hl p hp d hd
  obtain ⟨hβ1, hCβ, hiβ, hcβ, hCiβ⟩ := thresholds (c := c') (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    (Nat.cast_nonneg i) hβB
  set β := Fl.βs m with hβ
  have hβ0 : 0 < β := by linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hinv : β⁻¹ ≤ c' / (4 * (2 + (i : ℝ))) := by
    rw [inv_le_comm₀ hβ0 (by positivity), inv_div]; exact hcβ
  have hinv2 : β⁻¹ ≤ c / (1 + ((i + 1 : ℕ) : ℝ)) := by
    refine hinv.trans ?_
    push_cast
    exact div_le_div₀ hc.le (min_le_left _ _) (by positivity) (by linarith)
  obtain ⟨hs', hr'⟩ := betas_le n Fd.a (fun m i => (hI m i).2.2) hII Fl m i hβ1
    (by linarith [abs_nonneg C, mul_nonneg (abs_nonneg C) hi0]) hiβ hdef hinv2 hCiβ
  set s := β ^ (-(1 / 2 : ℝ)) with hsdef
  set δ : ℝ := 24 * |C| * (1 + (i : ℝ)) * β ^ (-((n : ℝ) + 1)) with hδ
  -- the radius
  set R := Real.sqrt (c' / (2 + (i : ℝ))) with hRdef
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRsq : R ^ 2 = c' / (2 + (i : ℝ)) := Real.sq_sqrt (by positivity)
  have hR1 : R ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    rw [div_le_one (by positivity)]
    linarith [min_le_right c 1]
  have hs0 : 0 < s := Real.rpow_pos_of_pos hβ0 _
  have hssq : s ^ 2 = β⁻¹ := by
    rw [hsdef, rpow_neg_half hβ0.le, Real.sq_sqrt (inv_nonneg.2 hβ0.le)]
  have hsR : s ≤ R / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hssq, div_pow, hRsq]
    refine hinv.trans (le_of_eq ?_)
    field_simp
    norm_num
  obtain ⟨t1, t2, t3⟩ := sr_remainder Fd.a m n i hc (hI m (i + 1)).1 (hI m i).2.2 (hI m (i + 1)).2.2
    hR0 hR1 (by rw [hRsq]; gcongr; exact min_le_left _ _) hs0.le hsR hl p d
  have hs1 : s ≤ 1 := by linarith
  have hβi : 1 ≤ Fl.βs (m + i) := by linarith [three_halves_le K Fl _ (def_mono Fl hdef (by omega : m + i ≤ _))]
  have hβi1 : 1 ≤ Fl.βs (m + (i + 1)) := by linarith [three_halves_le K Fl _ hdef]
  have b1 : |Fl.βs (m + i) ^ (-(1 / 2 : ℝ))| ≤ 2 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hβi (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)]
  have b2 : |Real.sqrt (Fl.βs (m + i) / Fl.βs (m + (i + 1)))| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]
    linarith
  have hi1 : 1 + (i : ℝ) ≤ (1 + (i : ℝ)) ^ (q + 2) := le_self_pow₀ (by linarith) (by omega)
  have hβn : β ^ (-((n : ℝ) + 1)) ≤ β ^ (-((q : ℝ) + 2)) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by rw [hn]; push_cast; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
  have hδle : δ ≤ 24 * |C| * ((1 + (i : ℝ)) ^ (q + 2) * β ^ (-((q : ℝ) + 2))) := by
    rw [hδ, mul_assoc (24 * |C|)]; gcongr
  have hpow : (s / R) ^ (n + 1) ≤
      (2 / c') ^ (q + 2) * ((1 + (i : ℝ)) ^ (q + 2) * β ^ (-((q : ℝ) + 2))) := by
    have e : β ^ (-((q : ℝ) + 2)) = β⁻¹ ^ (q + 2) := by
      rw [Real.rpow_neg hβ0.le, inv_pow, ← Real.rpow_natCast]; push_cast; rfl
    rw [show n + 1 = 2 * (q + 2) by omega, pow_mul, div_pow, hssq, hRsq, e, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_div_eq_mul_div, show 2 / c' * ((1 + (i : ℝ)) * β⁻¹) = β⁻¹ * (2 * (1 + (i : ℝ))) / c' by ring]
    gcongr; linarith
  set E := (1 + (i : ℝ)) ^ (q + 2) * β ^ (-((q : ℝ) + 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hf := factor_le (n := n) (Z := (s / R) ^ (n + 1)) l b1 t1 b2 t2 hs' hr' hs0.le hs1 (by omega)
    (by positivity) t3
  calc _ ≤ 3 * n * 2 ^ (3 * n) * δ + 2 * 2 ^ (3 * n) * (s / R) ^ (n + 1) := hf
    _ ≤ 3 * n * 2 ^ (3 * n) * (24 * |C| * E) + 2 * 2 ^ (3 * n) * ((2 / c') ^ (q + 2) * E) := by gcongr
    _ = _ := by rw [hE]; ring

end YMFlow.M2.Proofs.LocalExp
