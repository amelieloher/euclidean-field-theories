module

public import YMFlow.M3.Proofs.Compositions.Closure

/-!
# l.compositions, helper: cancellations

For `T(w) = Σ_γ Σ_p c_γ(p) g_γ(p)(w - u_p)` (the terms of the product formula without the factor `ℓ`): if
`Σ_γ Σ_p c_γ(p) D^q g_γ(p)(w) = 0` for all `q, w` (`J` annihilates the constants), then
`‖D^qT(w)‖ ≤ K W(w)^{E-1-q} L_R(w)^C` (first order Taylor along `w - θu_p`); if
`Σ_γ Σ_p c_γ(p) (D^q g_γ(p)(w) - D(D^q g_γ(p))(w) u_p) = D^q h(w)` (`J` maps the affine fields to `h`), then
`‖D^q(T - h)(w)‖ ≤ K W(w)^{E-2-q} L_R(w)^C` (second order). The identities are taken applied to vectors `v⃗`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

section Cancel

variable {ι P : Type} [Fintype ι]

/-- The series of the terms without `ℓ`. -/
def tser (c : ι → P → ℝ) (u : P → Dir → ℝ) (g : ι → P → (Dir → ℝ) → ℝ) (w : Dir → ℝ) : ℝ :=
  ∑ γ, ∑' p, termFn (c γ p) (u p) 0 (g γ p) w

theorem iteratedFDeriv_termFn_zero (c : ℝ) (u : Dir → ℝ) {g : (Dir → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (q : ℕ)
    (w : Dir → ℝ) : iteratedFDeriv ℝ q (termFn c u 0 g) w = c • iteratedFDeriv ℝ q g (w - u) := by
  have e : termFn c u 0 g = fun w => c • (fun v => g v) (w - u) := by
    funext w; simp [termFn]
  have hP : ContDiff ℝ ∞ (fun w => (fun v => g v) (w - u)) := hg.comp (contDiff_id.sub contDiff_const)
  rw [e, iteratedFDeriv_const_smul_apply' (hP.contDiffAt.of_le (by exact_mod_cast le_top))]
  have hsub := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun v => g v) q u w
  beta_reduce
  rw [hsub]

variable {E C R K₀ c₀ : ℝ} {Kp : ℕ → ℝ} {c : ι → P → ℝ} {u : P → Dir → ℝ} {g : ι → P → (Dir → ℝ) → ℝ}
  {Kc : ℝ → ℝ}

/-- The hypotheses of the series. -/
structure SerHyp (E C R K₀ c₀ : ℝ) (Kp : ℕ → ℝ) (c : ι → P → ℝ) (u : P → Dir → ℝ) (g : ι → P → (Dir → ℝ) → ℝ)
    (Kc : ℝ → ℝ) : Prop where
  hR : 2 ≤ R
  hC : 0 ≤ C
  hg : ∀ γ p, Lib.Resolvent.DBound E C R Kp (g γ p)
  hKp : ∀ q, 0 ≤ Kp q
  hK₀ : 0 ≤ K₀
  hc : ∀ γ p, |c γ p| ≤ K₀ * Real.exp (-(c₀ * ‖u p‖))
  hcount : ∀ M : ℝ, Summable (fun p => Lib.Series.Wt (u p) ^ M * Real.exp (-(c₀ * ‖u p‖))) ∧
    ∑' p, Lib.Series.Wt (u p) ^ M * Real.exp (-(c₀ * ‖u p‖)) ≤ Kc M

theorem SerHyp.spec (H : SerHyp E C R K₀ c₀ Kp c u g Kc) :
    ContDiff ℝ ∞ (tser c u g) ∧ ∀ (q : ℕ) w (v : Fin q → Dir → ℝ), iteratedFDeriv ℝ q (tser c u g) w v =
      ∑ γ, ∑' p, c γ p * iteratedFDeriv ℝ q (g γ p) (w - u p) v := by
  have hT := fun γ => tsum_termFn H.hR H.hC (m := 0) (by norm_num) (c γ) u (g γ) (H.hg γ) H.hKp H.hK₀ (H.hc γ)
    Kc H.hcount
  refine ⟨ContDiff.sum fun γ _ => (hT γ).1, fun q w v => ?_⟩
  have e : tser c u g = fun w => ∑ γ, ∑' p, termFn (c γ p) (u p) 0 (g γ p) w := rfl
  rw [e, iteratedFDeriv_fun_sum_apply fun γ _ => (hT γ).1.contDiffAt.of_le (by exact_mod_cast le_top),
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [(hT γ).2.2.1 q w, ContinuousMultilinearMap.tsum_eval ((hT γ).2.1 q w).of_norm]
  refine tsum_congr fun p => ?_
  rw [iteratedFDeriv_termFn_zero _ _ (H.hg γ p).1, _root_.smul_apply, smul_eq_mul]

omit [Fintype ι] in
theorem SerHyp.summable (H : SerHyp E C R K₀ c₀ Kp c u g Kc) {f : P → ℝ} {A M : ℝ}
    (hf : ∀ p, |f p| ≤ A * (Lib.Series.Wt (u p) ^ M * Real.exp (-(c₀ * ‖u p‖)))) : Summable f :=
  Summable.of_norm_bounded ((H.hcount M).1.mul_left A) fun p => by rw [Real.norm_eq_abs]; exact hf p

omit [Fintype ι] in
theorem SerHyp.tsum_le (H : SerHyp E C R K₀ c₀ Kp c u g Kc) {f : P → ℝ} {A M : ℝ} (hA : 0 ≤ A)
    (hf : ∀ p, |f p| ≤ A * (Lib.Series.Wt (u p) ^ M * Real.exp (-(c₀ * ‖u p‖)))) : |∑' p, f p| ≤ A * Kc M := by
  have hs := (H.hcount M).1.mul_left A
  refine (norm_tsum_le_tsum_norm (H.summable hf).norm).trans ?_
  refine (Summable.tsum_le_tsum (fun p => hf p) (H.summable hf).norm hs).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (H.hcount M).2 hA

theorem abs_apply_le {q : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => Dir → ℝ) ℝ)
    (v : Fin q → Dir → ℝ) : |A v| ≤ ‖A‖ * ∏ i, ‖v i‖ := by
  rw [← Real.norm_eq_abs]; exact A.le_opNorm v

omit [Fintype ι] in
/-- The values `c D^q g(w)` are summable. -/
theorem SerHyp.summable_at (H : SerHyp E C R K₀ c₀ Kp c u g Kc) (γ : ι) (q : ℕ) (w : Dir → ℝ)
    (v : Fin q → Dir → ℝ) : Summable fun p => c γ p * iteratedFDeriv ℝ q (g γ p) w v := by
  refine H.summable (A := K₀ * (Kp q * Lib.Series.Wt w ^ (E - q) * Lib.Series.LRw R w ^ C * ∏ i, ‖v i‖)) (M := 0) fun p => ?_
  rw [abs_mul, Real.rpow_zero, one_mul]
  have h1 := (abs_apply_le (iteratedFDeriv ℝ q (g γ p) w) v).trans (mul_le_mul_of_nonneg_right
    ((H.hg γ p).2 q w) (Finset.prod_nonneg fun i _ => norm_nonneg _))
  calc |c γ p| * |iteratedFDeriv ℝ q (g γ p) w v| ≤ K₀ * Real.exp (-(c₀ * ‖u p‖)) *
        (Kp q * Lib.Series.Wt w ^ (E - q) * Lib.Series.LRw R w ^ C * ∏ i, ‖v i‖) :=
        mul_le_mul (H.hc γ p) h1 (abs_nonneg _) (mul_nonneg H.hK₀ (Real.exp_nonneg _))
    _ = _ := by ring

omit [Fintype ι] in
/-- The values `c D(D^q g)(w) u` are summable. -/
theorem SerHyp.summable_at' (H : SerHyp E C R K₀ c₀ Kp c u g Kc) (γ : ι) (q : ℕ) (w : Dir → ℝ)
    (v : Fin q → Dir → ℝ) :
    Summable fun p => c γ p * fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p) v := by
  refine H.summable (A := K₀ * (Kp (q + 1) * Lib.Series.Wt w ^ (E - (q + 1 : ℕ)) * Lib.Series.LRw R w ^ C * ∏ i, ‖v i‖)) (M := 1)
    fun p => ?_
  rw [abs_mul, Real.rpow_one]
  have h0 : ‖fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p)‖ ≤ ‖iteratedFDeriv ℝ (q + 1) (g γ p) w‖ * ‖u p‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_fderiv_iteratedFDeriv]
  have h1 := (abs_apply_le (fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p)) v).trans
    (mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul ((H.hg γ p).2 (q + 1) w) (norm_le_Wt (u p))
      (norm_nonneg _) ((norm_nonneg _).trans ((H.hg γ p).2 (q + 1) w))))
      (Finset.prod_nonneg fun i _ => norm_nonneg _))
  calc |c γ p| * |fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p) v| ≤ K₀ * Real.exp (-(c₀ * ‖u p‖)) *
        (Kp (q + 1) * Lib.Series.Wt w ^ (E - (q + 1 : ℕ)) * Lib.Series.LRw R w ^ C * Lib.Series.Wt (u p) * ∏ i, ‖v i‖) :=
        mul_le_mul (H.hc γ p) h1 (abs_nonneg _) (mul_nonneg H.hK₀ (Real.exp_nonneg _))
    _ = _ := by ring

omit [Fintype ι] in
/-- The derivatives of `g` along the segments. -/
theorem SerHyp.seg_bound (H : SerHyp E C R K₀ c₀ Kp c u g Kc) (γ : ι) (p : P) (k : ℕ) (w : Dir → ℝ) :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (g γ p) (w - θ • u p)‖ ≤
      Kp k * (Lib.Series.Wt w ^ (E - k) * Lib.Series.Wt (u p) ^ |E - k|) * (Lib.Series.LRw R w ^ C * Lib.Series.Wt (u p) ^ C) := fun θ hθ => by
  refine ((H.hg γ p).2 k _).trans ?_
  have := H.hKp k
  have h1 := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR (w - θ • u p)) C
  have := Lib.Series.Wt_rpow_pos (E - k) w
  have := Lib.Series.Wt_rpow_pos |E - k| (u p)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Wt_rpow_seg _ w (u p) hθ) (H.hKp k))
    (LRw_rpow_seg H.hR H.hC w (u p) hθ) h1.le (by positivity)

omit [Fintype ι] in
theorem SerHyp.summable_shift (H : SerHyp E C R K₀ c₀ Kp c u g Kc) (γ : ι) (q : ℕ) (w : Dir → ℝ)
    (v : Fin q → Dir → ℝ) : Summable fun p => c γ p * iteratedFDeriv ℝ q (g γ p) (w - u p) v := by
  have hv : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  refine H.summable (A := K₀ * (Kp q * Lib.Series.Wt w ^ (E - q) * Lib.Series.LRw R w ^ C * ∏ i, ‖v i‖))
    (M := |E - q| + C) fun p => ?_
  have hsb := H.seg_bound γ p q w 1 ⟨zero_le_one, le_refl _⟩
  rw [one_smul] at hsb
  have h1 := (abs_apply_le (iteratedFDeriv ℝ q (g γ p) (w - u p)) v).trans (mul_le_mul_of_nonneg_right hsb hv)
  rw [abs_mul, Real.rpow_add (Lib.Series.Wt_pos _)]
  calc |c γ p| * |iteratedFDeriv ℝ q (g γ p) (w - u p) v| ≤ K₀ * Real.exp (-(c₀ * ‖u p‖)) *
        (Kp q * (Lib.Series.Wt w ^ (E - q) * Lib.Series.Wt (u p) ^ |E - q|) * (Lib.Series.LRw R w ^ C * Lib.Series.Wt (u p) ^ C) * ∏ i, ‖v i‖) :=
        mul_le_mul (H.hc γ p) h1 (abs_nonneg _) (mul_nonneg H.hK₀ (Real.exp_nonneg _))
    _ = _ := by ring

/-- **First order cancellation.** -/
theorem SerHyp.cancel1 (H : SerHyp E C R K₀ c₀ Kp c u g Kc)
    (hk : ∀ (q : ℕ) w (v : Fin q → Dir → ℝ), ∑ γ, ∑' p, c γ p * iteratedFDeriv ℝ q (g γ p) w v = 0) (q : ℕ)
    (w : Dir → ℝ) : ‖iteratedFDeriv ℝ q (tser c u g) w‖ ≤
      (Fintype.card ι * (K₀ * Kp (q + 1) * Kc (1 + |E - (q + 1 : ℕ)| + C))) * Lib.Series.Wt w ^ (E - (q + 1 : ℕ)) *
        Lib.Series.LRw R w ^ C := by
  set A := K₀ * Kp (q + 1) * Lib.Series.Wt w ^ (E - (q + 1 : ℕ)) * Lib.Series.LRw R w ^ C
  have hA : 0 ≤ A := by
    have := H.hKp (q + 1); have := H.hK₀
    have := Lib.Series.Wt_rpow_pos (E - (q + 1 : ℕ)) w; have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
    positivity
  have hKc : 0 ≤ Kc (1 + |E - (q + 1 : ℕ)| + C) := by
    have := (H.hcount (1 + |E - (q + 1 : ℕ)| + C)).2
    exact (tsum_nonneg fun p => mul_nonneg (Lib.Series.Wt_rpow_pos _ _).le (Real.exp_nonneg _)).trans this
  have := H.hKp (q + 1)
  have := H.hK₀
  have := Lib.Series.Wt_rpow_pos (E - (q + 1 : ℕ)) w
  have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [Real.norm_eq_abs, H.spec.2 q w v]
  have hv : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  have e : ∑ γ, ∑' p, c γ p * iteratedFDeriv ℝ q (g γ p) (w - u p) v =
      ∑ γ, ∑' p, c γ p * (iteratedFDeriv ℝ q (g γ p) (w - u p) - iteratedFDeriv ℝ q (g γ p) w) v := by
    rw [← sub_zero (∑ γ, ∑' p, c γ p * iteratedFDeriv ℝ q (g γ p) (w - u p) v), ← hk q w v,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hs1 : Summable fun p => c γ p * iteratedFDeriv ℝ q (g γ p) (w - u p) v := by
      have := H.spec.2 q w v
      refine H.summable (A := K₀ * (Kp q * Lib.Series.Wt w ^ (E - q) * Lib.Series.LRw R w ^ C * ∏ i, ‖v i‖))
        (M := |E - q| + C) fun p => ?_
      have hsb := H.seg_bound γ p q w 1 ⟨zero_le_one, le_refl _⟩
      rw [one_smul] at hsb
      have h1 := (abs_apply_le (iteratedFDeriv ℝ q (g γ p) (w - u p)) v).trans (mul_le_mul_of_nonneg_right
        hsb hv)
      rw [abs_mul, Real.rpow_add (Lib.Series.Wt_pos _)]
      calc |c γ p| * |iteratedFDeriv ℝ q (g γ p) (w - u p) v| ≤ K₀ * Real.exp (-(c₀ * ‖u p‖)) *
            (Kp q * (Lib.Series.Wt w ^ (E - q) * Lib.Series.Wt (u p) ^ |E - q|) * (Lib.Series.LRw R w ^ C * Lib.Series.Wt (u p) ^ C) * ∏ i, ‖v i‖) :=
            mul_le_mul (H.hc γ p) h1 (abs_nonneg _) (mul_nonneg H.hK₀ (Real.exp_nonneg _))
        _ = _ := by ring
    rw [← Summable.tsum_sub hs1 (H.summable_at γ q w v)]
    refine tsum_congr fun p => ?_
    rw [_root_.sub_apply]
    ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ γ, |∑' p, c γ p * (iteratedFDeriv ℝ q (g γ p) (w - u p) - iteratedFDeriv ℝ q (g γ p) w) v| ≤
      (A * ∏ i, ‖v i‖) * Kc (1 + |E - (q + 1 : ℕ)| + C) := by
    intro γ
    refine H.tsum_le (by positivity) fun p => ?_
    have ht := Lib.Taylor.taylor1 (H.hg γ p).1 q w (u p) (H.seg_bound γ p (q + 1) w)
    have h1 := (abs_apply_le _ v).trans (mul_le_mul_of_nonneg_right ht hv)
    rw [abs_mul, Real.rpow_add (Lib.Series.Wt_pos _), Real.rpow_add (Lib.Series.Wt_pos _), Real.rpow_one]
    have := H.hKp (q + 1)
    have := Lib.Series.Wt_rpow_pos (E - (q + 1 : ℕ)) w
    have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
    have := Lib.Series.Wt_rpow_pos |E - (q + 1 : ℕ)| (u p)
    have := Lib.Series.Wt_rpow_pos C (u p)
    calc |c γ p| * |(iteratedFDeriv ℝ q (g γ p) (w - u p) - iteratedFDeriv ℝ q (g γ p) w) v|
        ≤ K₀ * Real.exp (-(c₀ * ‖u p‖)) * (Kp (q + 1) * (Lib.Series.Wt w ^ (E - (q + 1 : ℕ)) *
          Lib.Series.Wt (u p) ^ |E - (q + 1 : ℕ)|) * (Lib.Series.LRw R w ^ C * Lib.Series.Wt (u p) ^ C) * Lib.Series.Wt (u p) * ∏ i, ‖v i‖) := by
          refine mul_le_mul (H.hc γ p) (h1.trans ?_) (abs_nonneg _) (mul_nonneg H.hK₀ (Real.exp_nonneg _))
          gcongr
          exact norm_le_Wt _
      _ = _ := by simp only [A]; ring
  calc ∑ γ, |∑' p, c γ p * (iteratedFDeriv ℝ q (g γ p) (w - u p) - iteratedFDeriv ℝ q (g γ p) w) v|
      ≤ ∑ _γ : ι, (A * ∏ i, ‖v i‖) * Kc (1 + |E - (q + 1 : ℕ)| + C) := Finset.sum_le_sum fun γ _ => hterm γ
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A]; ring

/-- **Second order cancellation.** -/
theorem SerHyp.cancel2 (H : SerHyp E C R K₀ c₀ Kp c u g Kc) {h : (Dir → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hk : ∀ (q : ℕ) w (v : Fin q → Dir → ℝ), ∑ γ, ∑' p, c γ p * (iteratedFDeriv ℝ q (g γ p) w v -
      fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p) v) = iteratedFDeriv ℝ q h w v) (q : ℕ)
    (w : Dir → ℝ) : ‖iteratedFDeriv ℝ q (fun w => tser c u g w - h w) w‖ ≤
      (Fintype.card ι * (K₀ * Kp (q + 2) * Kc (2 + |E - (q + 2 : ℕ)| + C))) * Lib.Series.Wt w ^ (E - (q + 2 : ℕ)) *
        Lib.Series.LRw R w ^ C := by
  set A := K₀ * Kp (q + 2) * Lib.Series.Wt w ^ (E - (q + 2 : ℕ)) * Lib.Series.LRw R w ^ C
  have hA : 0 ≤ A := by
    have := H.hKp (q + 2); have := H.hK₀
    have := Lib.Series.Wt_rpow_pos (E - (q + 2 : ℕ)) w; have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
    positivity
  have hKc : 0 ≤ Kc (2 + |E - (q + 2 : ℕ)| + C) := by
    have := (H.hcount (2 + |E - (q + 2 : ℕ)| + C)).2
    exact (tsum_nonneg fun p => mul_nonneg (Lib.Series.Wt_rpow_pos _ _).le (Real.exp_nonneg _)).trans this
  have := H.hKp (q + 2)
  have := H.hK₀
  have := Lib.Series.Wt_rpow_pos (E - (q + 2 : ℕ)) w
  have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos H.hR w) C
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  rw [show (fun w => tser c u g w - h w) = tser c u g - h from rfl,
    iteratedFDeriv_sub_apply (H.spec.1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hh.contDiffAt.of_le (by exact_mod_cast le_top)), _root_.sub_apply, H.spec.2 q w v, ← hk q w v,
    ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  have e : ∀ γ, ∑' p, c γ p * iteratedFDeriv ℝ q (g γ p) (w - u p) v - ∑' p, c γ p *
      (iteratedFDeriv ℝ q (g γ p) w v - fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p) v) =
      ∑' p, c γ p * (iteratedFDeriv ℝ q (g γ p) (w - u p) - iteratedFDeriv ℝ q (g γ p) w +
        fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p)) v := by
    intro γ
    have h2 : Summable fun p => c γ p *
        (iteratedFDeriv ℝ q (g γ p) w v - fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p) v) := by
      simp only [mul_sub]
      exact (H.summable_at γ q w v).sub (H.summable_at' γ q w v)
    rw [← Summable.tsum_sub (H.summable_shift γ q w v) h2]
    refine tsum_congr fun p => ?_
    rw [_root_.add_apply, _root_.sub_apply]
    ring
  simp only [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ γ, |∑' p, c γ p * (iteratedFDeriv ℝ q (g γ p) (w - u p) - iteratedFDeriv ℝ q (g γ p) w +
      fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p)) v| ≤ (A * ∏ i, ‖v i‖) * Kc (2 + |E - (q + 2 : ℕ)| + C) := by
    intro γ
    refine H.tsum_le (by positivity) fun p => ?_
    have ht := Lib.Taylor.taylor2 (H.hg γ p).1 q w (u p) (H.seg_bound γ p (q + 2) w)
    have h1 := (abs_apply_le _ v).trans (mul_le_mul_of_nonneg_right ht hv)
    rw [abs_mul, Real.rpow_add (Lib.Series.Wt_pos _), Real.rpow_add (Lib.Series.Wt_pos _)]
    have := Lib.Series.Wt_rpow_pos |E - (q + 2 : ℕ)| (u p)
    have := Lib.Series.Wt_rpow_pos C (u p)
    have hu2 : ‖u p‖ ^ 2 ≤ Lib.Series.Wt (u p) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_Wt _) 2
    calc |c γ p| * |(iteratedFDeriv ℝ q (g γ p) (w - u p) - iteratedFDeriv ℝ q (g γ p) w +
          fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p)) v|
        ≤ K₀ * Real.exp (-(c₀ * ‖u p‖)) * (Kp (q + 2) * (Lib.Series.Wt w ^ (E - (q + 2 : ℕ)) *
          Lib.Series.Wt (u p) ^ |E - (q + 2 : ℕ)|) * (Lib.Series.LRw R w ^ C * Lib.Series.Wt (u p) ^ C) * Lib.Series.Wt (u p) ^ (2 : ℝ) * ∏ i, ‖v i‖) := by
          refine mul_le_mul (H.hc γ p) (h1.trans ?_) (abs_nonneg _) (mul_nonneg H.hK₀ (Real.exp_nonneg _))
          gcongr
      _ = _ := by simp only [A]; ring
  calc ∑ γ, |∑' p, c γ p * (iteratedFDeriv ℝ q (g γ p) (w - u p) - iteratedFDeriv ℝ q (g γ p) w +
        fderiv ℝ (iteratedFDeriv ℝ q (g γ p)) w (u p)) v|
      ≤ ∑ _γ : ι, (A * ∏ i, ‖v i‖) * Kc (2 + |E - (q + 2 : ℕ)| + C) := Finset.sum_le_sum fun γ _ => hterm γ
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A]; ring

end Cancel

end YMFlow.M3.Proofs.Compositions
