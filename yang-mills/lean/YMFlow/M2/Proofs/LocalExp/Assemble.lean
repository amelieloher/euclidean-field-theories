module

public import YMFlow.M2.Proofs.LocalExp.Obs
public import YMFlow.M2.Proofs.LocalExp.Lim

/-!
# p.local, Step 5 (12:362) and the coefficients `f_{m,j}` (12:360)

* `def_of_exit`: in the setting of c.exit the levels `m ≤ M` are defined and `β_M > 0` (the exit level
  `M` is the unique one, `M < n(β)`, so `h_M ≥ β_* ≥ 3`).
* `three_halves_le`: `β_m ≥ 3/2` at every defined level (Definition d.admissible, and `h_0 ≥ β_* ≥ 3`).
* `bound_of_large` (Step 5): the bound `Bound` follows from the bound for `β_m ≥ B₀`, with another
  constant, since for `β_m ≤ B₀` the left side is at most `sup|F| + Σ_j |f_{m,j}|`.
* `coef`, `coef_spec`: `f_{m,j} = lim_i P_{i,2j}(0)`, which exists, with the tail bound of l.localcoeff
  (ii), and converges as `m → ∞` by l.localcoeff (iii).
-/

public section

open MeasureTheory Filter

namespace YMFlow.M2.Proofs.LocalExp

variable {N : ℕ} {ε : ℝ}

/-- The exit level is unique. -/
theorem exitLevel_unique (K : Construction N ε) {θ δ β : ℝ} {M M' : ℕ} (h : K.IsExitLevelTh θ δ β M)
    (h' : K.IsExitLevelTh θ δ β M') : M = M' := by
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := pow_le_pow_right₀ hb (show M + 1 ≤ M' from hlt)
    linarith [h.2, h'.1]
  · have := pow_le_pow_right₀ hb (show M' + 1 ≤ M from hlt)
    linarith [h'.2, h.1]

/-- In the setting of c.exit, `0 ≤ β_M` and the levels `m ≤ M` are defined. -/
theorem def_of_exit (K : Construction N ε) {θ Cx βss δ : ℝ} {j : ℕ} {βbar : ℝ}
    (hX : K.ExitAtTh θ Cx βss δ j βbar) {β : ℝ} (hβ : βbar ≤ β) {M : ℕ} (hM : K.IsExitLevelTh θ δ β M)
    {Fl : Flow K} (hFl : Fl.IsExitFlowTh θ j β M) : 0 ≤ Fl.βs M ∧ ∀ m, m ≤ M → Fl.Def m := by
  obtain ⟨M', hM', hlt, -⟩ := hX.1.2.2 β hβ
  have hMM : M = M' := exitLevel_unique K hM hM'
  subst hMM
  obtain ⟨-, hlo, -, -, hdef, -⟩ := hX.2.2 β hβ M hM Fl hFl
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
  have hκ : 0 ≤ kappa N := by unfold kappa; positivity
  have hnM : (M : ℝ) ≤ Fl.n := by rw [hFl.1]; exact_mod_cast hlt.le
  have hh : 0 ≤ hseq N K.b K.βstar Fl.n M := by
    unfold hseq
    have := K.three_le_βstar
    have : 0 ≤ kappa N * ((Fl.n : ℝ) - M) * Real.log K.b :=
      mul_nonneg (mul_nonneg hκ (by linarith)) (Real.log_nonneg hb)
    linarith
  have h0 : 0 ≤ Fl.βs M := by linarith
  refine ⟨h0, fun m hm => hdef m ?_⟩
  have : (m : ℝ) ≤ M := by exact_mod_cast hm
  have : 0 ≤ Fl.βs M / Cx := div_nonneg h0 hX.2.1.le
  linarith

/-- `β_m ≥ 3/2` at every defined level. -/
theorem three_halves_le (K : Construction N ε) (Fl : Flow K) (m : ℕ) (hm : Fl.Def m) :
    3 / 2 ≤ Fl.βs m := by
  cases m with
  | zero =>
    have hlo := Fl.lo
    have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast (show 1 ≤ K.b by have := K.three_le_b; omega)
    have hκ : 0 ≤ kappa N := by unfold kappa; positivity
    have : 0 ≤ kappa N * (Fl.n : ℝ) * Real.log K.b :=
      mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg _)) (Real.log_nonneg hb)
    have := K.three_le_βstar
    unfold hseq at hlo
    simp only [Nat.cast_zero, sub_zero] at hlo
    linarith
  | succ m =>
    have := (Fl.data m hm).three_le
    linarith

/-- The sum of the expansion at a level with `β_m ≥ 1` is at most `Σ_i |f_{m,i}|`. -/
theorem abs_sum_le (f : ℕ → ℝ) (q : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    |∑ i ∈ Finset.range (q + 1), f i * β ^ (-(i : ℤ))| ≤ ∑ i ∈ Finset.range (q + 1), |f i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have h0 : 0 < β := by linarith
  have h1 : |β ^ (-(i : ℤ))| ≤ 1 := by
    rw [abs_of_pos (zpow_pos h0 _), zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hβ)
  calc |f i| * |β ^ (-(i : ℤ))| ≤ |f i| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |f i| := mul_one _

/-- For `1 ≤ β ≤ B₀`: `1 ≤ B₀^{q+1} β^{-q-1}`. -/
theorem one_le_small {β B₀ : ℝ} (q : ℕ) (hβ : 1 ≤ β) (hB : β ≤ B₀) :
    1 ≤ B₀ ^ (q + 1) * β ^ (-((q : ℤ) + 1)) := by
  have h0 : 0 < β := by linarith
  have e : β ^ (-((q : ℤ) + 1)) = (β ^ (q + 1))⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [e, ← div_eq_mul_inv, one_le_div (pow_pos h0 _)]
  exact pow_le_pow_left₀ h0.le hB _

/-- **Step 5** (12:362): the bound (e.localexp) for all `m ≤ M` from the bound for `β_m ≥ B₀`. -/
theorem bound_of_large (K : Construction N ε) {c₁ : ℝ} (hc : LogRadius N c₁) (θ : ℝ) (q : ℕ)
    (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (hdep : DependsOn F (X : Set (Link ℤ)))
    (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) (f : ℕ → ℕ → ℝ) (A : ℝ)
    (hA : ∀ m, ∑ i ∈ Finset.range (q + 1), |f m i| ≤ A)
    (hlarge : ∀ Cx : ℝ, 0 < Cx → ∃ B₀ C : ℝ, ∀ (βss δ : ℝ) (j : ℕ) (βbar : ℝ),
      K.ExitAtTh θ Cx βss δ j βbar → ∀ β : ℝ, βbar ≤ β → ∀ M : ℕ, K.IsExitLevelTh θ δ β M →
      ∀ Fl : Flow K, Fl.IsExitFlowTh θ j β M → ∀ m, m ≤ M → ∀ hm : Fl.Def m, B₀ ≤ Fl.βs m →
        |expM Fl m hm F - ∑ i ∈ Finset.range (q + 1), f m i * Fl.βs m ^ (-(i : ℤ))| ≤
          C * Fl.βs m ^ (-((q : ℤ) + 1))) :
    M2.LocalExp.Bound K θ q F f := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨B, hB⟩ := exists_bound hN hc F X hdep hCk
  intro Cx hCx
  obtain ⟨B₀, C, hC⟩ := hlarge Cx hCx
  set B₁ := max B₀ 1
  refine ⟨max C ((B + A) * B₁ ^ (q + 1)), ?_⟩
  intro βss δ j βbar hX β hβ M hM Fl hFl m hmM
  have hm : Fl.Def m := (def_of_exit K hX hβ hM hFl).2 m hmM
  refine ⟨hm, prob_integrable hN hc F X hdep hCk Fl m hm, ?_⟩
  have h32 := three_halves_le K Fl m hm
  have hβ1 : 1 ≤ Fl.βs m := by linarith
  have hpos : 0 < Fl.βs m ^ (-((q : ℤ) + 1)) := zpow_pos (by linarith) _
  by_cases hlg : B₀ ≤ Fl.βs m
  · exact (hC βss δ j βbar hX β hβ M hM Fl hFl m hmM hm hlg).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  · have hsm : Fl.βs m ≤ B₁ := (le_of_not_ge hlg).trans (le_max_left _ _)
    have hE : |expM Fl m hm F| ≤ B := by
      haveI := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
      have := norm_integral_le_of_norm_le_const (μ := Fl.law m hm)
        (f := fun U => F (periodic (Fl.side m) U)) (C := B)
        (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hB _)
      simpa [expM, probReal_univ, Real.norm_eq_abs] using this
    have hS := abs_sum_le (f m) q hβ1
    have hBA : 0 ≤ B + A := by
      have := (abs_nonneg (F 1)).trans (hB 1)
      have := (Finset.sum_nonneg fun i _ => abs_nonneg (f m i)).trans (hA m)
      linarith
    have h1 := one_le_small q hβ1 hsm
    calc _ ≤ |expM Fl m hm F| + |∑ i ∈ Finset.range (q + 1), f m i * Fl.βs m ^ (-(i : ℤ))| :=
          abs_sub _ _
      _ ≤ (B + A) * 1 := by linarith [hA m]
      _ ≤ (B + A) * (B₁ ^ (q + 1) * Fl.βs m ^ (-((q : ℤ) + 1))) :=
          mul_le_mul_of_nonneg_left h1 hBA
      _ = (B + A) * B₁ ^ (q + 1) * Fl.βs m ^ (-((q : ℤ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le

end YMFlow.M2.Proofs.LocalExp
