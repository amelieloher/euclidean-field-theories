module

public import YMFlow.M3.Proofs.Compositions.Smooth
public import YMFlow.Lib.Resolvent.PK3

/-!
# l.compositions, helper: series of the terms of the product formula

For a family `T_i(w) = c_i ℓ_{u_i}(w)^m g_i(w - u_i)` (`m ≤ 2`) with `|c_i| ≤ K₀ exp(-c₀‖u_i‖)`, `g_i` smooth with
`‖D^p g_i(v)‖ ≤ K_p W(v)^{e-p} L_R(v)^C`, and summable weighted counts: the series `Σ_i T_i` is smooth, differentiates
termwise, and `‖D^q Σ_i T_i(w)‖ ≤ K'_q W(w)^{e+m-q} L_R(w)^C`, with `K'_q` given by the constants.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

theorem DBound.nonneg {e C R : ℝ} {Kp : ℕ → ℝ} {g : (Dir → ℝ) → ℝ} (h : Lib.Resolvent.DBound e C R Kp g) (hR : 2 ≤ R)
    (p : ℕ) : 0 ≤ Kp p := by
  have := (norm_nonneg _).trans (h.2 p 0)
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR 0) C))
    (Lib.Series.Wt_rpow_pos _ 0)

/-- Peetre along a segment. -/
theorem Wt_rpow_seg (E : ℝ) (w u : Dir → ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Lib.Series.Wt (w - θ • u) ^ E ≤ Lib.Series.Wt w ^ E * Lib.Series.Wt u ^ |E| := by
  refine (Lib.Series.Wt_rpow_sub_le E w (θ • u)).trans (mul_le_mul_of_nonneg_left ?_ (Lib.Series.Wt_rpow_pos _ _).le)
  refine Real.rpow_le_rpow (Lib.Series.Wt_pos _).le ?_ (abs_nonneg E)
  simp only [Lib.Series.Wt, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  nlinarith [norm_nonneg u, hθ.2]

theorem LRw_rpow_seg {R : ℝ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 ≤ C) (w u : Dir → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : Lib.Series.LRw R (w - θ • u) ^ C ≤ Lib.Series.LRw R w ^ C * Lib.Series.Wt u ^ C := by
  refine (Lib.Series.LRw_rpow_sub_le hR hC w (θ • u)).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos
    (Lib.Series.LRw_pos hR w) C).le)
  refine Real.rpow_le_rpow (Lib.Series.Wt_pos _).le ?_ hC
  simp only [Lib.Series.Wt, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  nlinarith [norm_nonneg u, hθ.2]

theorem norm_le_Wt (u : Dir → ℝ) : ‖u‖ ≤ Lib.Series.Wt u := by simp only [Lib.Series.Wt]; linarith

/-- The function `w ↦ c ℓ_u(w)^m g(w - u)`. -/
def termFn (c : ℝ) (u : Dir → ℝ) (m : ℕ) (g : (Dir → ℝ) → ℝ) (w : Dir → ℝ) : ℝ :=
  c * (lin u w ^ m * g (w - u))

theorem termFn_eq (c : ℝ) (u : Dir → ℝ) (m : ℕ) (g : (Dir → ℝ) → ℝ) :
    termFn c u m g = fun w => (c : ℝ) • ((fun v => lin u v ^ m * g v) (w - u) : ℝ) := by
  funext w
  simp only [termFn, lin_sub_self, smul_eq_mul]

theorem contDiff_termFn (c : ℝ) (u : Dir → ℝ) (m : ℕ) {g : (Dir → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (termFn c u m g) :=
  contDiff_const.mul (((contDiff_lin u).pow m).mul (hg.comp (contDiff_id.sub contDiff_const)))

/-- The constant of the derivatives of `ℓ_u^m g`. -/
def tA (Kp : ℕ → ℝ) (q : ℕ) : ℝ := ∑ k ∈ Finset.range (q + 1), (q.choose k : ℝ) * 2 ^ k * Kp (q - k)

/-- **The pointwise bound of a term.** -/
theorem norm_iteratedFDeriv_termFn {e C R : ℝ} {Kp : ℕ → ℝ} {g : (Dir → ℝ) → ℝ} (hg : Lib.Resolvent.DBound e C R Kp g)
    (hR : 2 ≤ R) (hC : 0 ≤ C) (c : ℝ) (u : Dir → ℝ) {m : ℕ} (hm : m ≤ 2) (q : ℕ) (w : Dir → ℝ) :
    ‖iteratedFDeriv ℝ q (termFn c u m g) w‖ ≤
      |c| * tA Kp q * Lib.Series.Wt u ^ ((2 : ℝ) + |m + e - q| + C) * Lib.Series.Wt w ^ (m + e - q) * Lib.Series.LRw R w ^ C := by
  rw [termFn_eq]
  have hP := ((contDiff_lin u).pow m).mul hg.1
  have hP' : ContDiff ℝ ∞ (fun w => (fun v => lin u v ^ m * g v) (w - u)) :=
    hP.comp (contDiff_id.sub contDiff_const)
  have hsub := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun v => lin u v ^ m * g v) q u w
  rw [iteratedFDeriv_const_smul_apply' (hP'.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs]
  beta_reduce
  rw [hsub]
  have hL := Lib.Taylor.leibniz_weight (P := fun v => lin u v ^ m) (g := g) ((contDiff_lin u).pow m) hg.1 (m := m)
    (e := e) (A := fun i => 2 ^ i * ‖u‖ ^ m) (B := Kp) (L := Lib.Series.LRw R (w - u) ^ C) (w - u)
    (fun i => norm_iteratedFDeriv_linPow u (w - u) m hm i) (fun i => hg.2 i (w - u)) q
  have hA : (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (2 ^ i * ‖u‖ ^ m) * Kp (q - i)) =
      tA Kp q * ‖u‖ ^ m := by
    simp only [tA, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hA] at hL
  have hKp : ∀ p, 0 ≤ Kp p := (DBound.nonneg hg) hR
  have htA : 0 ≤ tA Kp q := Finset.sum_nonneg fun i _ => by have := hKp (q - i); positivity
  have hu1 : ‖u‖ ^ m ≤ Lib.Series.Wt u ^ (2 : ℝ) := by
    calc ‖u‖ ^ m ≤ Lib.Series.Wt u ^ m := pow_le_pow_left₀ (norm_nonneg u) (norm_le_Wt u) m
      _ = Lib.Series.Wt u ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ Lib.Series.Wt u ^ (2 : ℝ) := Wt_rpow_mono (by exact_mod_cast hm) u
  have h2 := Lib.Series.Wt_rpow_sub_le ((m : ℝ) + e - q) w u
  have h3 := Lib.Series.LRw_rpow_sub_le hR hC w u
  have hW1 := Lib.Series.Wt_rpow_pos ((m : ℝ) + e - q) (w - u)
  have e2 : Lib.Series.Wt u ^ ((2 : ℝ) + |m + e - q| + C) = Lib.Series.Wt u ^ (2 : ℝ) * Lib.Series.Wt u ^ |(m : ℝ) + e - q| * Lib.Series.Wt u ^ C := by
    rw [← Real.rpow_add (Lib.Series.Wt_pos u), ← Real.rpow_add (Lib.Series.Wt_pos u)]
  rw [e2]
  have hLp : 0 ≤ Lib.Series.LRw R (w - u) ^ C := (Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR _) C).le
  calc |c| * ‖iteratedFDeriv ℝ q (fun v => lin u v ^ m * g v) (w - u)‖
      ≤ |c| * (tA Kp q * ‖u‖ ^ m * Lib.Series.Wt (w - u) ^ ((m : ℝ) + e - q) * Lib.Series.LRw R (w - u) ^ C) :=
        mul_le_mul_of_nonneg_left hL (abs_nonneg c)
    _ ≤ |c| * (tA Kp q * Lib.Series.Wt u ^ (2 : ℝ) * (Lib.Series.Wt w ^ ((m : ℝ) + e - q) * Lib.Series.Wt u ^ |(m : ℝ) + e - q|) *
          (Lib.Series.LRw R w ^ C * Lib.Series.Wt u ^ C)) := by
        have h0 : 0 ≤ tA Kp q * Lib.Series.Wt u ^ (2 : ℝ) := mul_nonneg htA (Lib.Series.Wt_rpow_pos _ _).le
        gcongr
        exact mul_nonneg h0 (mul_nonneg (Lib.Series.Wt_rpow_pos _ _).le (Lib.Series.Wt_rpow_pos _ _).le)
    _ = _ := by ring

theorem Wt_rpow_near (E : ℝ) {w w₀ : Dir → ℝ} (h : ‖w - w₀‖ < 1) : Lib.Series.Wt w ^ E ≤ Lib.Series.Wt w₀ ^ E * 2 ^ |E| := by
  have h1 := Lib.Series.Wt_rpow_sub_le E w₀ (w₀ - w)
  rw [sub_sub_cancel] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Lib.Series.Wt_pos _).le ?_ (abs_nonneg E))
    (Lib.Series.Wt_rpow_pos _ _).le)
  simp only [Lib.Series.Wt, norm_sub_rev]
  linarith

theorem LRw_rpow_near {R : ℝ} (hR : 2 ≤ R) {C : ℝ} (hC : 0 ≤ C) {w w₀ : Dir → ℝ} (h : ‖w - w₀‖ < 1) :
    Lib.Series.LRw R w ^ C ≤ Lib.Series.LRw R w₀ ^ C * 2 ^ C := by
  have h1 := Lib.Series.LRw_rpow_sub_le hR hC w₀ (w₀ - w)
  rw [sub_sub_cancel] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Lib.Series.Wt_pos _).le ?_ hC)
    (Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR _) C).le)
  simp only [Lib.Series.Wt, norm_sub_rev]
  linarith

/-- **Series of terms.** -/
theorem tsum_termFn {ι : Type} {e C R : ℝ} {Kp : ℕ → ℝ} (hR : 2 ≤ R) (hC : 0 ≤ C) {m : ℕ} (hm : m ≤ 2)
    (c : ι → ℝ) (u : ι → Dir → ℝ) (g : ι → (Dir → ℝ) → ℝ) (hg : ∀ i, Lib.Resolvent.DBound e C R Kp (g i))
    (hKp : ∀ p, 0 ≤ Kp p) {K₀ c₀ : ℝ} (hK₀ : 0 ≤ K₀) (hc : ∀ i, |c i| ≤ K₀ * Real.exp (-(c₀ * ‖u i‖)))
    (Kc : ℝ → ℝ) (hcount : ∀ M : ℝ, Summable (fun i => Lib.Series.Wt (u i) ^ M * Real.exp (-(c₀ * ‖u i‖))) ∧
      ∑' i, Lib.Series.Wt (u i) ^ M * Real.exp (-(c₀ * ‖u i‖)) ≤ Kc M) :
    ContDiff ℝ ∞ (fun w => ∑' i, termFn (c i) (u i) m (g i) w) ∧
    (∀ q w, Summable fun i => ‖iteratedFDeriv ℝ q (termFn (c i) (u i) m (g i)) w‖) ∧
    (∀ q w, iteratedFDeriv ℝ q (fun w => ∑' i, termFn (c i) (u i) m (g i) w) w =
      ∑' i, iteratedFDeriv ℝ q (termFn (c i) (u i) m (g i)) w) ∧
    ∀ q w, ‖iteratedFDeriv ℝ q (fun w => ∑' i, termFn (c i) (u i) m (g i) w) w‖ ≤
      K₀ * tA Kp q * Kc ((2 : ℝ) + |m + e - q| + C) * Lib.Series.Wt w ^ (m + e - q) * Lib.Series.LRw R w ^ C := by
  have htA : ∀ q, 0 ≤ tA Kp q := fun q => Finset.sum_nonneg fun i _ => by have := hKp (q - i); positivity
  set M : ℕ → ℝ := fun q => (2 : ℝ) + |m + e - q| + C
  set E : ℕ → ℝ := fun q => (m : ℝ) + e - q
  have hpt : ∀ q w i, ‖iteratedFDeriv ℝ q (termFn (c i) (u i) m (g i)) w‖ ≤
      (K₀ * tA Kp q * Lib.Series.Wt w ^ E q * Lib.Series.LRw R w ^ C) * (Lib.Series.Wt (u i) ^ M q * Real.exp (-(c₀ * ‖u i‖))) := by
    intro q w i
    refine (norm_iteratedFDeriv_termFn (hg i) hR hC (c i) (u i) hm q w).trans ?_
    have := mul_le_mul_of_nonneg_right (hc i) (mul_nonneg (mul_nonneg (mul_nonneg (htA q)
      (Lib.Series.Wt_rpow_pos (M q) (u i)).le) (Lib.Series.Wt_rpow_pos (E q) w).le) (Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR w) C).le)
    calc |c i| * tA Kp q * Lib.Series.Wt (u i) ^ M q * Lib.Series.Wt w ^ E q * Lib.Series.LRw R w ^ C
        = |c i| * (tA Kp q * Lib.Series.Wt (u i) ^ M q * Lib.Series.Wt w ^ E q * Lib.Series.LRw R w ^ C) := by ring
      _ ≤ K₀ * Real.exp (-(c₀ * ‖u i‖)) * (tA Kp q * Lib.Series.Wt (u i) ^ M q * Lib.Series.Wt w ^ E q * Lib.Series.LRw R w ^ C) := by
        simpa only [mul_assoc] using this
      _ = _ := by ring
  have hsum : ∀ q w, Summable fun i => ‖iteratedFDeriv ℝ q (termFn (c i) (u i) m (g i)) w‖ := fun q w =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hpt q w) ((hcount (M q)).1.mul_left _)
  have hT := Lib.Taylor.tsum_contDiff (f := fun i => termFn (c i) (u i) m (g i)) (fun i => contDiff_termFn _ _ _ (hg i).1)
    fun q w₀ => ⟨fun i => (K₀ * tA Kp q * (Lib.Series.Wt w₀ ^ E q * 2 ^ |E q|) * (Lib.Series.LRw R w₀ ^ C * 2 ^ C)) *
      (Lib.Series.Wt (u i) ^ M q * Real.exp (-(c₀ * ‖u i‖))), (hcount (M q)).1.mul_left _, fun i w hw => by
        refine (hpt q w i).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Lib.Series.Wt_rpow_pos _ _).le
          (Real.exp_nonneg _)))
        have h1 := Wt_rpow_near (E q) hw
        have h2 := LRw_rpow_near hR hC hw
        have : 0 ≤ K₀ * tA Kp q := mul_nonneg hK₀ (htA q)
        calc K₀ * tA Kp q * Lib.Series.Wt w ^ E q * Lib.Series.LRw R w ^ C = (K₀ * tA Kp q) * Lib.Series.Wt w ^ E q * Lib.Series.LRw R w ^ C := rfl
          _ ≤ (K₀ * tA Kp q) * (Lib.Series.Wt w₀ ^ E q * 2 ^ |E q|) * (Lib.Series.LRw R w₀ ^ C * 2 ^ C) := by
            gcongr
            · exact (Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR w) C).le
            · exact mul_nonneg this (mul_nonneg (Lib.Series.Wt_rpow_pos _ _).le (by positivity))⟩
  refine ⟨hT.1, hsum, hT.2, fun q w => ?_⟩
  rw [hT.2 q w]
  refine (norm_tsum_le_tsum_norm (hsum q w)).trans ?_
  refine (Summable.tsum_le_tsum (hpt q w) (hsum q w) ((hcount (M q)).1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have := mul_le_mul_of_nonneg_left (hcount (M q)).2 (mul_nonneg (mul_nonneg (mul_nonneg hK₀ (htA q))
    (Lib.Series.Wt_rpow_pos (E q) w).le) (Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR w) C).le)
  calc K₀ * tA Kp q * Lib.Series.Wt w ^ E q * Lib.Series.LRw R w ^ C * ∑' i, Lib.Series.Wt (u i) ^ M q * Real.exp (-(c₀ * ‖u i‖))
      ≤ K₀ * tA Kp q * Lib.Series.Wt w ^ E q * Lib.Series.LRw R w ^ C * Kc (M q) := this
    _ = _ := by ring

end YMFlow.M3.Proofs.Compositions
