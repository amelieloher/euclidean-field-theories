module

public import SigmaModel.Statements.Bg.Gauss.FlatCutoff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

/-!
# Flat cutoff bounds

`FlatExpDeriv` and `SelectorFlatDeriv` give the relative derivative bounds at L765–L775.
`RescaledCutoff` controls the profiles used at L1226, L1317, L1435 and L1576.
`SampledBumpDifferences` gives the absolute sum bound used at L853.
-/

public section

namespace SigmaModel.Bg

open Polynomial

/-- The model selector written as a quotient of globally smooth functions. -/
theorem selector_eq_glued_ratio :
    selector = fun s => expNegInvGlue (s - 1 / 2) /
      (expNegInvGlue (s - 1 / 2) + expNegInvGlue (3 / 4 - s)) := by
  funext s
  by_cases hl : s ≤ 1 / 2
  · rw [selector, ite_eq_left hl, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hl), zero_div]
  by_cases hr : 3 / 4 ≤ s
  · have ha := expNegInvGlue.pos_of_pos (show 0 < s - 1 / 2 by linarith)
    rw [selector, ite_eq_right hl, ite_eq_left hr, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hr),
      add_zero, div_self ha.ne']
  have ha : ¬ s - 1 / 2 ≤ 0 := by linarith [lt_of_not_ge hl]
  have hb : ¬ 3 / 4 - s ≤ 0 := by linarith [lt_of_not_ge hr]
  rw [selector, ite_eq_right hl, ite_eq_right hr]
  simp only [expNegInvGlue, neg_div, one_div] at ha hb ⊢
  rw [ite_eq_right ha, ite_eq_right hb]

private theorem glue_deriv_polynomial (j : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * j ∧
      iteratedDeriv j expNegInvGlue = fun x => p.eval x⁻¹ * expNegInvGlue x := by
  induction j with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨p, hp, heq⟩ := ih
    refine ⟨X ^ 2 * (p - p.derivative), ?_, ?_⟩
    · calc
        _ ≤ (X ^ 2 : ℝ[X]).natDegree + (p - p.derivative).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 2 + 2 * j := by
          rw [natDegree_pow, natDegree_X, mul_one]
          exact Nat.add_le_add_left ((natDegree_sub_le _ _).trans
            (max_le hp ((natDegree_derivative_le p).trans (Nat.sub_le ..) |>.trans hp))) _
        _ = 2 * (j + 1) := by omega
    · rw [iteratedDeriv_succ, heq]
      exact funext fun x => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).deriv

private theorem polynomial_abs_bound (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → |p.eval t| ≤ C * (1 + t) ^ n := by
  let K := ∑ k ∈ Finset.range (n + 1), |p.coeff k|
  refine ⟨1 + K, by dsimp [K]; positivity, ?_⟩
  intro t ht
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), |p.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs ..
    _ ≤ K * (1 + t) ^ n := by
      unfold K
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (pow_le_pow_left₀ ht (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith) (by simpa using hk))
    _ ≤ (1 + K) * (1 + t) ^ n :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem FlatExpDeriv.proof : FlatExpDeriv.Stmt := by
  intro j
  obtain ⟨p, hp, heq⟩ := glue_deriv_polynomial j
  obtain ⟨C, hC, hbound⟩ := polynomial_abs_bound p (2 * j) hp
  refine ⟨C, hC, fun s hs => ?_⟩
  have hinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  have hlog : |Real.log (expNegInvGlue s)| = s⁻¹ := by
    rw [expNegInvGlue, ite_eq_right hs.not_ge, Real.log_exp, abs_neg, abs_of_nonneg hinv]
  rw [heq, abs_mul, abs_of_nonneg (expNegInvGlue.nonneg s), hlog]
  calc
    _ ≤ (C * (1 + s⁻¹) ^ (2 * j)) * expNegInvGlue s :=
      mul_le_mul_of_nonneg_right (hbound s⁻¹ hinv) (expNegInvGlue.nonneg s)
    _ = _ := by ring

open Filter Set
open scoped Topology

private theorem iteratedDeriv_bound_of_plateaus {f : ℝ → ℝ} (j : ℕ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b l r : ℝ}
    (hl : ∀ x < a, f x = l) (hr : ∀ x > b, f x = r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |iteratedDeriv j f x| ≤ C := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv j (by simp)).continuousOn
  refine ⟨1 + |K| + |l| + |r|, by positivity, fun x => ?_⟩
  by_cases hxa : x < a
  · have heq : f =ᶠ[𝓝 x] fun _ => l := by
      filter_upwards [gt_mem_nhds hxa] with y hy using hl y hy
    rw [heq.iteratedDeriv_eq j, iteratedDeriv_const]
    split <;> (try simp only [abs_zero]) <;>
       linarith [abs_nonneg K, abs_nonneg l, abs_nonneg r]
  by_cases hxb : b < x
  · have heq : f =ᶠ[𝓝 x] fun _ => r := by
      filter_upwards [lt_mem_nhds hxb] with y hy using hr y hy
    rw [heq.iteratedDeriv_eq j, iteratedDeriv_const]
    split <;> (try simp only [abs_zero]) <;>
       linarith [abs_nonneg K, abs_nonneg l, abs_nonneg r]
  have hbnd := hK x ⟨le_of_not_gt hxa, le_of_not_gt hxb⟩
  rw [Real.norm_eq_abs] at hbnd
  linarith [le_abs_self K, abs_nonneg l, abs_nonneg r]

private theorem iteratedDeriv_affine (j : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ j f) (a c s : ℝ) :
    iteratedDeriv j (fun x => f (c * (x - a))) s =
      c ^ j * iteratedDeriv j f (c * (s - a)) := by
  rw [iteratedDeriv_comp_sub_const j (fun x => f (c * x)) a,
    iteratedDeriv_comp_const_mul hf]

theorem RescaledCutoff.proof : RescaledCutoff.Stmt := by
  intro j
  let g : ℝ → ℝ := fun x => 1 - Real.smoothTransition x
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.sub Real.smoothTransition.contDiff
  obtain ⟨C, hC, hbound⟩ := iteratedDeriv_bound_of_plateaus j hg
    (a := 0) (b := 1) (l := 1) (r := 0)
    (fun x hx => by simp [g, Real.smoothTransition.zero_of_nonpos hx.le])
    (fun x hx => by simp [g, Real.smoothTransition.one_of_one_le hx.le])
  refine ⟨C, hC, fun a b hab => ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  change ContDiff ℝ (⊤ : ℕ∞) (fun s => g ((s - a) / (b - a))) ∧ _
  refine ⟨hg.comp ((contDiff_id.sub contDiff_const).div_const _), ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · intro s hs
    simp [descendingCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hba.le)]
  · intro s hs
    have harg : 1 ≤ (s - a) / (b - a) := (le_div_iff₀ hba).2 (by linarith)
    simp [descendingCutoff, Real.smoothTransition.one_of_one_le harg]
  · intro s
    change |iteratedDeriv j (fun x => g ((x - a) / (b - a))) s| ≤ _
    simp only [div_eq_inv_mul] at *
    rw [iteratedDeriv_affine j (hg.of_le (by simp)), abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hba.le) _), inv_pow]
    exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)

private noncomputable def selectorDenom (s : ℝ) : ℝ :=
  expNegInvGlue (s - 1 / 2) + expNegInvGlue (3 / 4 - s)

private theorem glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  by_cases hx : x ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos hx]
  rw [expNegInvGlue, ite_eq_right hx, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge hx)))

private theorem selectorDenom_bounds (s : ℝ) :
    Real.exp (-8) ≤ selectorDenom s ∧ selectorDenom s ≤ 2 := by
  refine ⟨?_, add_le_add (glue_le_one _) (glue_le_one _) |>.trans (by norm_num)⟩
  have he : expNegInvGlue (1 / 8) = Real.exp (-8) := by
    rw [expNegInvGlue, ite_eq_right (by norm_num : ¬ (1 / 8 : ℝ) ≤ 0)]
    congr 1
    norm_num
  rw [← he]
  unfold selectorDenom
  by_cases hs : s ≤ 5 / 8
  · exact (expNegInvGlue.monotone (by linarith : 1 / 8 ≤ 3 / 4 - s)).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))
  · exact (expNegInvGlue.monotone (by linarith : 1 / 8 ≤ s - 1 / 2)).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))

private theorem selectorDenom_pos (s : ℝ) : 0 < selectorDenom s :=
  (Real.exp_pos _).trans_le (selectorDenom_bounds s).1

private theorem selectorDenom_inv_smooth :
    ContDiff ℝ (⊤ : ℕ∞) fun s => (selectorDenom s)⁻¹ := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) selectorDenom := by
    exact (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  exact hd.inv fun s => (selectorDenom_pos s).ne'

private theorem selector_eq_product :
    selector = fun s => expNegInvGlue (s - 1 / 2) * (selectorDenom s)⁻¹ := by
  rw [selector_eq_glued_ratio]
  rfl

private theorem selector_reflect (s : ℝ) : 1 - selector s = selector (5 / 4 - s) := by
  rw [selector_eq_glued_ratio]
  dsimp only
  rw [show (5 / 4 - s) - 1 / 2 = 3 / 4 - s by ring,
    show 3 / 4 - (5 / 4 - s) = s - 1 / 2 by ring,
    add_comm (expNegInvGlue (3 / 4 - s))]
  have hd := (selectorDenom_pos s).ne'
  unfold selectorDenom at hd
  apply (sub_eq_iff_eq_add).2
  rw [← add_div, add_comm (expNegInvGlue (3 / 4 - s)), div_self hd]

private theorem selector_numerator_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < selector s →
      |iteratedDeriv k (fun x => expNegInvGlue (x - 1 / 2)) s| ≤
        C * selector s * (1 + |Real.log (selector s)|) ^ (2 * k) := by
  obtain ⟨C, hC, hbound⟩ := FlatExpDeriv.proof k
  refine ⟨C * 2 * 9 ^ (2 * k), by positivity, fun s hs => ?_⟩
  have hd := selectorDenom_pos s
  have heq : expNegInvGlue (s - 1 / 2) = selector s * selectorDenom s := by
    rw [selector_eq_glued_ratio]
    exact (div_mul_cancel₀ _ hd.ne').symm
  have ht : 0 < s - 1 / 2 :=
    lt_of_not_ge fun h => by
      rw [expNegInvGlue.zero_of_nonpos h] at heq
      exact (mul_pos hs hd).ne' heq.symm
  have hlogd : -8 ≤ Real.log (selectorDenom s) := by
    rw [← Real.log_exp (-8)]
    exact Real.log_le_log (Real.exp_pos _) (selectorDenom_bounds s).1
  have hlog : |Real.log (expNegInvGlue (s - 1 / 2))| ≤
      8 + |Real.log (selector s)| := by
    have hnonpos := Real.log_nonpos (expNegInvGlue.nonneg (s - 1 / 2)) (glue_le_one _)
    rw [abs_of_nonpos hnonpos, heq, Real.log_mul hs.ne' hd.ne']
    linarith [neg_le_abs (Real.log (selector s))]
  rw [iteratedDeriv_comp_sub_const]
  calc
    _ ≤ C * expNegInvGlue (s - 1 / 2) *
        (1 + |Real.log (expNegInvGlue (s - 1 / 2))|) ^ (2 * k) := hbound _ ht
    _ ≤ C * (selector s * 2) * (9 * (1 + |Real.log (selector s)|)) ^ (2 * k) := by
      gcongr
      · rw [heq]
        exact mul_le_mul_of_nonneg_left (selectorDenom_bounds s).2 hs.le
      · linarith [abs_nonneg (Real.log (selector s))]
    _ = _ := by rw [mul_pow]; ring

private theorem selector_deriv_on_interval (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 4), 0 < selector s →
      |iteratedDeriv j selector s| ≤ C * selector s * (1 + |Real.log (selector s)|) ^ (2 * j) := by
  choose A hA hnum using selector_numerator_bound
  have hinv (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 4),
      |iteratedDeriv k (fun x => (selectorDenom x)⁻¹) s| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (selectorDenom_inv_smooth.continuous_iteratedDeriv k (by simp)).continuousOn
    exact ⟨1 + |B|, by positivity, fun s hs => by
      have h := hB s hs
      rw [Real.norm_eq_abs] at h
      linarith [le_abs_self B]⟩
  choose B hB hden using hinv
  let weight (k : ℕ) : ℝ := (j.choose k : ℝ) * A k * B (j - k)
  have hweight (k : ℕ) : 0 ≤ weight k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k).le) (hB _).le
  let S := ∑ k ∈ Finset.range (j + 1), weight k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => hweight k
  refine ⟨1 + S, by positivity, fun s hs hpos => ?_⟩
  let T := 1 + |Real.log (selector s)|
  have hT : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have hn : ContDiff ℝ j (fun x => expNegInvGlue (x - 1 / 2)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hd : ContDiffAt ℝ j (fun x => (selectorDenom x)⁻¹) s :=
    (selectorDenom_inv_smooth.of_le (by simp)).contDiffAt
  conv_lhs => rw [selector_eq_product, iteratedDeriv_fun_mul hn.contDiffAt hd]
  calc
    _ ≤ ∑ k ∈ Finset.range (j + 1), |(j.choose k : ℝ) *
          iteratedDeriv k (fun x => expNegInvGlue (x - 1 / 2)) s *
          iteratedDeriv (j - k) (fun x => (selectorDenom x)⁻¹) s| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k ∈ Finset.range (j + 1), weight k * (selector s * T ^ (2 * j)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (j.choose k : ℝ) * (A k * selector s * T ^ (2 * j)) * B (j - k) := by
          have hkbound := (hnum k s hpos).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hT (Nat.mul_le_mul_left _ hkj)) (mul_nonneg (hA k).le hpos.le))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hkbound (Nat.cast_nonneg _))
            (hden _ s hs) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (hA k).le hpos.le) (pow_nonneg (by linarith) _)))
        _ = _ := by dsimp [weight]; ring
    _ ≤ (1 + S) * selector s * T ^ (2 * j) := by
      rw [← Finset.sum_mul, mul_assoc (1 + S)]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hpos.le (by positivity))

private theorem selector_zero_of_le (s : ℝ) (hs : s ≤ 1 / 2) : selector s = 0 := by
  rw [selector, ite_eq_left hs]

private theorem selector_one_of_ge (s : ℝ) (hs : 3 / 4 ≤ s) : selector s = 1 := by
  rw [selector, ite_eq_right (show ¬ s ≤ 1 / 2 by linarith), ite_eq_left hs]

private theorem selector_deriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < selector s →
      |iteratedDeriv j selector s| ≤ C * selector s * (1 + |Real.log (selector s)|) ^ (2 * j) := by
  obtain ⟨C, hC, hbound⟩ := selector_deriv_on_interval j
  refine ⟨1 + C, by positivity, fun s hs => ?_⟩
  have hleft : 1 / 2 ≤ s := le_of_not_gt fun h => by
    rw [selector_zero_of_le s h.le] at hs
    exact (lt_irrefl 0) hs
  by_cases hright : s ≤ 3 / 4
  · exact (hbound s ⟨hleft, hright⟩ hs).trans (by gcongr; linarith)
  have heq : selector =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds (lt_of_not_ge hright)] with x hx
    exact selector_one_of_ge x hx.le
  rw [heq.iteratedDeriv_eq j, iteratedDeriv_const, selector_one_of_ge s (le_of_not_ge hright)]
  simp only [Real.log_one, abs_zero, add_zero, one_pow, mul_one]
  split <;> norm_num <;> linarith

theorem SelectorFlatDeriv.proof : SelectorFlatDeriv.Stmt := by
  refine ⟨?_, ?_, selector_zero_of_le, selector_one_of_ge, ?_⟩
  · rw [selector_eq_product]
    exact (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      selectorDenom_inv_smooth
  · intro s
    rw [selector_eq_glued_ratio]
    exact ⟨div_nonneg (expNegInvGlue.nonneg _) (selectorDenom_pos s).le,
      (div_le_one (selectorDenom_pos s)).mpr
        (le_add_of_nonneg_right (expNegInvGlue.nonneg _))⟩
  · intro j
    obtain ⟨C, hC, hbound⟩ := selector_deriv_bound j
    refine ⟨C, 2 * j, hC, fun w hw s hs => ?_⟩
    rcases hw with rfl | rfl
    · exact hbound s hs
    · have href : (fun x => 1 - selector x) = fun x => selector (5 / 4 - x) :=
        funext selector_reflect
      rw [href] at hs ⊢
      simp only [iteratedDeriv_comp_const_sub, smul_eq_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      exact hbound _ hs

private theorem forwardDiff_succ_input {V : Type*} [Add V] (h : V) (j : ℕ)
    (f : V → ℝ) :
    forwardDiff h (j + 1) f = forwardDiff h j (fun x => f (x + h) - f x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    change forwardDiff h (j + 1) f (x + h) - forwardDiff h (j + 1) f x = _
    rw [ih]
    rfl

private theorem forwardDiff_one_bound (j : ℕ) (f : ℝ → ℝ) (M : ℝ)
    (hf : ContDiff ℝ j f) (hM : ∀ x, |iteratedDeriv j f x| ≤ M) (x : ℝ) :
    |forwardDiff 1 j f x| ≤ M := by
  induction j generalizing f x with
  | zero => exact hM x
  | succ j ih =>
    rw [forwardDiff_succ_input]
    have hj : ContDiff ℝ j f := hf.of_le (by exact_mod_cast Nat.le_succ j)
    have hshift : ContDiff ℝ j (fun x => f (x + 1)) :=
      hj.comp (contDiff_id.add contDiff_const)
    apply ih _ (hshift.sub hj)
    intro t
    rw [iteratedDeriv_fun_sub hshift.contDiffAt hj.contDiffAt,
      iteratedDeriv_comp_add_const]
    have hdiff := hf.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j)
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y (_ : y ∈ (univ : Set ℝ)) => hdiff y)
      (fun y _ => by rw [← iteratedDeriv_succ, Real.norm_eq_abs]; exact hM y)
      convex_univ (x := t) (y := t + 1) (mem_univ _) (mem_univ _)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_one, mul_one] using h

private theorem forwardDiff_affine_map {V W : Type*} [Add V] [Add W]
    (h : V) (u : W) (j : ℕ) (f : W → ℝ) (A : V → W) (c : ℝ)
    (hA : ∀ x, A (x + h) = A x + u) (x : V) :
    forwardDiff h j (fun y => c * f (A y)) x = c * forwardDiff u j f (A x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [forwardDiff, ih, hA, mul_sub]

private theorem forwardDiff_norm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : ℕ) (f : V → ℝ) (M : ℝ) (hf : ContDiff ℝ j f)
    (hM : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) (x u : V) :
    |forwardDiff u j f x| ≤ M * ‖u‖ ^ j := by
  let F : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let g : ℝ → ℝ := (fun v => f (x + v)) ∘ F
  have hshift : ContDiff ℝ j (fun v => f (x + v)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have hg : ContDiff ℝ j g := hshift.comp F.contDiff
  have hderiv (t : ℝ) : |iteratedDeriv j g t| ≤ M * ‖u‖ ^ j := by
    rw [← Real.norm_eq_abs, iteratedDeriv, show g = (fun v => f (x + v)) ∘ F from rfl,
      F.iteratedFDeriv_comp_right hshift t le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
    have hnorm : ‖iteratedFDeriv ℝ j f (x + F t) (fun _ => u)‖ ≤
        ‖iteratedFDeriv ℝ j f (x + F t)‖ * ‖u‖ ^ j := by
      simpa using (iteratedFDeriv ℝ j f (x + F t)).le_opNorm (fun _ => u)
    simpa [F] using hnorm.trans
      (mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (norm_nonneg _) _))
  have hmap (t : ℝ) : x + F (t + 1) = (x + F t) + u := by
    rw [map_add, add_assoc]
    simp [F]
  have h := forwardDiff_affine_map 1 u j f (fun t : ℝ => x + F t) 1 hmap 0
  simp only [one_mul, map_zero, add_zero] at h
  exact h ▸ forwardDiff_one_bound j g _ hg hderiv 0

private theorem forwardDiff_support {V : Type*} [AddCommMonoid V]
    (h : V) (j : ℕ) (f : V → ℝ) (x : V) (hne : forwardDiff h j f x ≠ 0) :
    ∃ m ≤ j, f (x + m • h) ≠ 0 := by
  induction j generalizing x with
  | zero => exact ⟨0, le_rfl, by simpa [forwardDiff] using hne⟩
  | succ j ih =>
    by_cases hx : forwardDiff h j f x = 0
    · have hh : forwardDiff h j f (x + h) ≠ 0 := by simpa [forwardDiff, hx] using hne
      obtain ⟨m, hm, hval⟩ := ih _ hh
      exact ⟨m + 1, Nat.succ_le_succ hm, by simpa [succ_nsmul, add_left_comm,
        add_comm, add_assoc] using hval⟩
    · obtain ⟨m, hm, hval⟩ := ih _ hx
      exact ⟨m, hm.trans (Nat.le_succ _), hval⟩

private noncomputable def latticeBox (θ : Fin 2 → ℝ) (D : ℝ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun k => Finset.Icc ⌊θ k - D⌋ ⌈θ k + D⌉

private theorem mem_latticeBox {θ : Fin 2 → ℝ} {D : ℝ} {x : Fin 2 → ℤ}
    (hx : ∀ k, |(x k : ℝ) - θ k| ≤ D) : x ∈ latticeBox θ D := by
  apply Fintype.mem_piFinset.mpr
  intro k
  obtain ⟨hl, hu⟩ := abs_le.mp (hx k)
  exact Finset.mem_Icc.mpr
    ⟨Int.cast_le.mp ((Int.floor_le _).trans (by linarith)),
      Int.cast_le.mp ((show (x k : ℝ) ≤ θ k + D by linarith).trans (Int.le_ceil _))⟩

private theorem latticeBox_card (θ : Fin 2 → ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ((latticeBox θ D).card : ℝ) ≤ (2 * D + 3) ^ 2 := by
  have hcard (k : Fin 2) : ((Finset.Icc ⌊θ k - D⌋ ⌈θ k + D⌉).card : ℝ) ≤
      2 * D + 3 := by
    have hle : ⌊θ k - D⌋ ≤ ⌈θ k + D⌉ + 1 := by
      apply (Int.cast_le (R := ℝ)).mp
      push_cast
      linarith [Int.floor_le (θ k - D), Int.le_ceil (θ k + D)]
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Icc_of_le _ _ hle)
    push_cast at hh
    rw [hh]
    linarith [Int.ceil_lt_add_one (θ k + D), Int.lt_floor_add_one (θ k - D)]
  unfold latticeBox
  rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_two, pow_two]
  exact mul_le_mul (hcard 0) (hcard 1) (Nat.cast_nonneg _) (by positivity)

private def latticeStep (i : Fin 2) (k : Fin 2) : ℤ :=
  if k = i then 1 else 0

private noncomputable def samplePoint (L : ℝ) (θ : Fin 2 → ℝ) (x : Fin 2 → ℤ) :
    Fin 2 → ℝ :=
  L⁻¹ • (fun k => (x k : ℝ) - θ k)

private theorem samplePoint_shift (L : ℝ) (θ : Fin 2 → ℝ) (i : Fin 2)
    (x : Fin 2 → ℤ) :
    samplePoint L θ (x + latticeStep i) =
      samplePoint L θ x + L⁻¹ • (fun k => if k = i then (1 : ℝ) else 0) := by
  funext k
  simp only [samplePoint, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Int.cast_add]
  by_cases hk : k = i
  · simp [latticeStep, hk]; ring
  · simp [latticeStep, hk]

private theorem sampled_pointwise_bound (j : ℕ) (f : (Fin 2 → ℝ) → ℝ)
    (M L : ℝ) (θ : Fin 2 → ℝ) (i : Fin 2) (hL : 0 < L) (hM : 0 ≤ M)
    (hf : ContDiff ℝ j f) (hderiv : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M)
    (x : Fin 2 → ℤ) :
    |forwardDiff (latticeStep i) j (fun y => L⁻¹ ^ 2 * f (samplePoint L θ y)) x| ≤
      L⁻¹ ^ 2 * (M / L ^ j) := by
  let u := L⁻¹ • (fun k => if k = i then (1 : ℝ) else 0)
  have hu : ‖u‖ ≤ L⁻¹ := by
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hL.le)).mpr
    intro k
    by_cases hk : k = i
    · simp [u, hk, abs_of_pos hL]
    · simp [u, hk, hL.le]
  rw [forwardDiff_affine_map (latticeStep i) u j f (samplePoint L θ) _
    (samplePoint_shift L θ i), abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ M * ‖u‖ ^ j := forwardDiff_norm_bound j f M hf hderiv _ _
    _ ≤ M * (L⁻¹) ^ j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hu _) hM
    _ = _ := by rw [div_eq_mul_inv, inv_pow]

private theorem sampled_support (j : ℕ) (f : (Fin 2 → ℝ) → ℝ)
    (R L : ℝ) (θ : Fin 2 → ℝ) (i : Fin 2) (hL : 0 < L)
    (hf : Function.support f ⊆ Metric.closedBall 0 R) (x : Fin 2 → ℤ)
    (hx : x ∉ latticeBox θ (R * L + j)) :
    forwardDiff (latticeStep i) j (fun y => L⁻¹ ^ 2 * f (samplePoint L θ y)) x = 0 := by
  by_contra hn
  obtain ⟨m, hm, ha⟩ := forwardDiff_support _ _ _ _ hn
  let y := x + m • latticeStep i
  have hy : f (samplePoint L θ y) ≠ 0 := by
    intro hz
    exact ha (show L⁻¹ ^ 2 * f (samplePoint L θ y) = 0 by rw [hz, mul_zero])
  have hnorm := Metric.mem_closedBall.mp (hf hy)
  rw [dist_zero_right] at hnorm
  apply hx
  apply mem_latticeBox
  intro k
  have hk := (norm_le_pi_norm (samplePoint L θ y) k).trans hnorm
  change ‖L⁻¹ * ((y k : ℝ) - θ k)‖ ≤ R at hk
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)] at hk
  have hz : |(y k : ℝ) - θ k| ≤ R * L :=
    (div_le_iff₀ hL).mp (by simpa only [div_eq_inv_mul] using hk)
  have hm' : (m : ℝ) ≤ j := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hyk : (y k : ℝ) = (x k : ℝ) + m * (latticeStep i k : ℝ) := by
    simp [y, Pi.add_apply, nsmul_eq_mul]
  rw [hyk] at hz
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  apply abs_le.mpr
  by_cases hki : k = i
  · subst k
    simp [latticeStep] at hl hu
    exact ⟨by linarith, by linarith⟩
  · simp [latticeStep, hki] at hl hu
    exact ⟨by linarith, by linarith⟩

theorem SampledBumpDifferences.proof : SampledBumpDifferences.Stmt := by
  intro j R hR
  let K := 2 * R + 2 * (j : ℝ) + 3
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ 2, by positivity, fun f M L θ i hM hL hf hs hd => ?_⟩
  let d := fun x => |forwardDiff (latticeStep i) j
    (fun y => L⁻¹ ^ 2 * f (samplePoint L θ y)) x|
  let D := R * L + (j : ℝ)
  let S := latticeBox θ D
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hzero : ∀ x ∉ S, d x = 0 := fun x hx => by
    dsimp [d]
    rw [sampled_support j f R L θ i hLpos hs x hx, abs_zero]
  change Summable d ∧ (∑' x, d x) ≤ K ^ 2 * M / L ^ j
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcount : (S.card : ℝ) ≤ (K * L) ^ 2 := by
    apply (latticeBox_card θ hD).trans
    apply pow_le_pow_left₀ (by positivity)
    have hj : (j : ℝ) ≤ (j : ℝ) * L := by
      simpa using mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    dsimp [D, K]
    nlinarith
  rw [tsum_eq_sum hzero]
  calc
    _ ≤ ∑ _x ∈ S, L⁻¹ ^ 2 * (M / L ^ j) := Finset.sum_le_sum fun x _ =>
      sampled_pointwise_bound j f M L θ i hLpos hM hf hd x
    _ = (S.card : ℝ) * (L⁻¹ ^ 2 * (M / L ^ j)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * L) ^ 2 * (L⁻¹ ^ 2 * (M / L ^ j)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp

end SigmaModel.Bg
