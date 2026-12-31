module

public import YMFlow.M3.Proofs.Kernels.ExplD

/-!
# l.kernels, helper: smooth functions on `ℝ⁴` with symbol bounds, and their differences

`GCl s f`: `f` smooth on `ℝ⁴`, `‖D^q f(x)‖ ≤ C_q(1+‖x‖)^{s-q}log(2+‖x‖)`. Differences lower the exponent: `f(x+u) - f(x)`
by one, the second difference by two, `f(x+u) - f(x-u) - 2Df(x)u` by three.
-/

@[expose] public section

noncomputable section

open Set

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- The weight. -/
def wG (s : ℝ) (x : Dir → ℝ) : ℝ := (1 + ‖x‖) ^ s * Real.log (2 + ‖x‖)

lemma log_pos' (x : Dir → ℝ) : 0 < Real.log (2 + ‖x‖) := Real.log_pos (by linarith [norm_nonneg x])

lemma wG_pos (s : ℝ) (x : Dir → ℝ) : 0 < wG s x :=
  mul_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg x]) s) (log_pos' x)

/-- `a^s ≤ c^{|s|}b^s` for comparable numbers. -/
lemma rpow_comp {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≤ c * b) (h2 : b ≤ c * a) (s : ℝ) :
    a ^ s ≤ c ^ |s| * b ^ s := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← Real.mul_rpow hc.le hb.le]
    exact Real.rpow_le_rpow ha.le h1 hs
  · rw [abs_of_nonpos hs]
    have h3 : (c * a) ^ s ≤ b ^ s := Real.rpow_le_rpow_of_nonpos hb h2 hs
    rw [Real.mul_rpow hc.le ha.le] at h3
    have h4 : c ^ (-s) * c ^ s = 1 := by rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc a ^ s = c ^ (-s) * (c ^ s * a ^ s) := by rw [← mul_assoc, h4, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma wG_shift (s : ℝ) {x v : Dir → ℝ} (hv : ‖v‖ ≤ 1) : wG s (x + v) ≤ 2 ^ |s| * 2 * wG s x := by
  have h1 : ‖x + v‖ ≤ ‖x‖ + 1 := (norm_add_le _ _).trans (by linarith)
  have h2 : ‖x‖ ≤ ‖x + v‖ + 1 := by
    have := norm_sub_le (x + v) v
    rw [add_sub_cancel_right] at this; linarith
  have hx := norm_nonneg x
  have hx' := norm_nonneg (x + v)
  have h3 := rpow_comp (a := 1 + ‖x + v‖) (b := 1 + ‖x‖) (c := 2) (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) s
  have h4 : Real.log (2 + ‖x + v‖) ≤ 2 * Real.log (2 + ‖x‖) := by
    have : 2 * Real.log (2 + ‖x‖) = Real.log ((2 + ‖x‖) ^ 2) := by rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log (by linarith) (by nlinarith)
  calc wG s (x + v) ≤ (2 ^ |s| * (1 + ‖x‖) ^ s) * (2 * Real.log (2 + ‖x‖)) :=
        mul_le_mul h3 h4 (log_pos' _).le (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
    _ = _ := by unfold wG; ring

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Symbol bounds on `ℝ⁴`. -/
def GCl (s : ℝ) (f : (Dir → ℝ) → F) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ q f x‖ ≤ C * wG (s - q) x

lemma GCl.bound0 {s : ℝ} {f : (Dir → ℝ) → F} (h : GCl s f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * wG s x := by
  obtain ⟨C, hC, hb⟩ := h.2 0
  refine ⟨C, hC, fun x => ?_⟩
  have := hb x
  rwa [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at this

lemma GCl.fder {s : ℝ} {f : (Dir → ℝ) → F} (h : GCl s f) : GCl (s - 1) (fderiv ℝ f) := by
  refine ⟨h.1.fderiv_right (by simp), fun q => ?_⟩
  obtain ⟨C, hC, hb⟩ := h.2 (q + 1)
  refine ⟨C, hC, fun x => ?_⟩
  have := hb x
  rw [← norm_iteratedFDeriv_fderiv] at this
  rwa [show s - 1 - (q : ℝ) = s - ((q + 1 : ℕ) : ℝ) by push_cast; ring]

lemma GCl.add {s : ℝ} {f g : (Dir → ℝ) → F} (hf : GCl s f) (hg : GCl s g) : GCl s fun x => f x + g x := by
  refine ⟨hf.1.add hg.1, fun q => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 q
  obtain ⟨C', hC', hb'⟩ := hg.2 q
  refine ⟨C + C', add_nonneg hC hC', fun x => ?_⟩
  have e : iteratedFDeriv ℝ q (fun x => f x + g x) x = iteratedFDeriv ℝ q f x + iteratedFDeriv ℝ q g x :=
    iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by exact_mod_cast le_top)) (hg.1.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb x) (hb' x))

lemma GCl.neg {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) : GCl s fun x => -f x := by
  refine ⟨hf.1.neg, fun q => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 q
  refine ⟨C, hC, fun x => ?_⟩
  have e : iteratedFDeriv ℝ q (fun x => -f x) x = -iteratedFDeriv ℝ q f x := iteratedFDeriv_neg_apply
  rw [e, norm_neg]; exact hb x

lemma GCl.shift {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) {u : Dir → ℝ} (hu : ‖u‖ ≤ 1) : GCl s fun x => f (x + u) := by
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const), fun q => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 q
  refine ⟨C * (2 ^ |s - q| * 2), by positivity, fun x => ?_⟩
  rw [iteratedFDeriv_comp_add_right, mul_assoc]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (wG_shift _ hu) hC)

/-- The mean value bound. -/
lemma mv_bound {f : (Dir → ℝ) → F} (hf : ContDiff ℝ 1 f) {A s : ℝ} (hA : 0 ≤ A) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ A * wG s x)
    {u : Dir → ℝ} (hu : ‖u‖ ≤ 1) (x : Dir → ℝ) : ‖f (x + u) - f x‖ ≤ A * (2 ^ |s| * 2) * wG s x := by
  have h := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := A * (2 ^ |s| * 2) * wG s x)
    (fun y _ => (hf.differentiable (by norm_num)) y) (fun y hy => by
      refine (hb y).trans ?_
      have hy' : ‖y - x‖ ≤ 1 := by rw [← dist_eq_norm]; exact hy
      have := wG_shift s (x := x) hy'
      rw [add_sub_cancel] at this
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this hA)
    (Metric.mem_closedBall_self zero_le_one) (y := x + u) (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hu)
  rw [add_sub_cancel_left] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg (by positivity) (wG_pos s x).le) hu)

lemma GCl.diff_bound {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Dir → ℝ, ‖u‖ ≤ 1 → ∀ x,
    ‖f (x + u) - f x‖ ≤ C * wG (s - 1) x := by
  obtain ⟨C, hC, hb⟩ := hf.fder.bound0
  exact ⟨C * (2 ^ |s - 1| * 2), by positivity, fun u hu x => mv_bound (hf.1.of_le (by exact_mod_cast le_top)) hC hb hu x⟩

/-- **Differences.** -/
lemma GCl.diff {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) {u : Dir → ℝ} (hu : ‖u‖ ≤ 1) :
    GCl (s - 1) fun x => f (x + u) - f x := by
  refine ⟨(hf.1.comp (contDiff_id.add contDiff_const)).sub hf.1, fun q => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 (q + 1)
  refine ⟨C * (2 ^ |s - ((q + 1 : ℕ) : ℝ)| * 2), by positivity, fun x => ?_⟩
  have h1 : ContDiff ℝ ∞ fun x => f (x + u) := hf.1.comp (contDiff_id.add contDiff_const)
  have e : iteratedFDeriv ℝ q (fun x => f (x + u) - f x) x = iteratedFDeriv ℝ q f (x + u) - iteratedFDeriv ℝ q f x := by
    rw [← iteratedFDeriv_comp_add_right (f := f) q u x]
    exact iteratedFDeriv_sub_apply (h1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [e, show s - 1 - (q : ℝ) = s - ((q + 1 : ℕ) : ℝ) by push_cast; ring]
  refine mv_bound (hf.1.iteratedFDeriv_right (m := 1) (i := q) (by
    rw [add_comm]; exact_mod_cast le_top)) hC (fun y => ?_) hu x
  rw [norm_fderiv_iteratedFDeriv]; exact hb y

/-- **The second difference.** -/
lemma GCl.diff2 {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) {u : Dir → ℝ} (hu : ‖u‖ ≤ 1) :
    GCl (s - 2) fun x => f (x + u) + f (x - u) - (2 : ℝ) • f x := by
  have h := ((hf.diff hu).diff (u := -u) (by rwa [norm_neg])).neg
  rw [show s - 1 - 1 = s - 2 by ring] at h
  convert h using 2 with x
  rw [neg_add_cancel_right, two_smul, ← sub_eq_add_neg x u]; abel

lemma hasFDerivAt_shift {f : (Dir → ℝ) → F} (hd : Differentiable ℝ f) (u x : Dir → ℝ) :
    HasFDerivAt (fun x => f (x + u)) (fderiv ℝ f (x + u)) x := by
  have := (hd (x + u)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const u)
  rwa [ContinuousLinearMap.comp_id] at this

/-- The uniform bound of the second difference. -/
lemma GCl.diff2_bound {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Dir → ℝ, ‖u‖ ≤ 1 → ∀ x,
    ‖f (x + u) + f (x - u) - (2 : ℝ) • f x‖ ≤ C * wG (s - 2) x := by
  obtain ⟨C, hC, hb⟩ := hf.fder.diff_bound
  rw [show s - 1 - 1 = s - 2 by ring] at hb
  refine ⟨C * (2 ^ |s - 2| * 2), by positivity, fun u hu x => ?_⟩
  have h1 : ContDiff ℝ ∞ fun y => f (y + u) - f y := (hf.1.comp (contDiff_id.add contDiff_const)).sub hf.1
  have h := mv_bound (f := fun y => f (y + u) - f y) (h1.of_le (by exact_mod_cast le_top)) hC (s := s - 2) (fun y => by
    have e : fderiv ℝ (fun y => f (y + u) - f y) y = fderiv ℝ f (y + u) - fderiv ℝ f y := by
      have hd := hf.1.differentiable (by simp)
      exact ((hasFDerivAt_shift hd u y).sub (hd y).hasFDerivAt).fderiv
    rw [e]; exact hb u hu y) (u := -u) (by rwa [norm_neg]) x
  rw [← norm_neg] at h
  have e : f (x + u) + f (x - u) - (2 : ℝ) • f x = -(f (x + -u + u) - f (x + -u) - (f (x + u) - f x)) := by
    rw [neg_add_cancel_right, two_smul, ← sub_eq_add_neg x u]; abel
  rw [e]; exact h

/-- The remainder of the central difference. -/
def cdR (f : (Dir → ℝ) → F) (u x : Dir → ℝ) : F := f (x + u) - f (x - u) - (2 : ℝ) • fderiv ℝ f x u

lemma GCl.cdR_bound {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) {u : Dir → ℝ} (hu : ‖u‖ ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    ‖cdR f u x‖ ≤ C * wG (s - 3) x := by
  obtain ⟨C, hC, hb⟩ := hf.fder.diff2_bound
  rw [show s - 1 - 2 = s - 3 by ring] at hb
  refine ⟨C, hC, fun x => ?_⟩
  have hd := hf.1.differentiable (by simp)
  let ψ : ℝ → F := fun r => f (x + r • u) - f (x - r • u) - (2 * r) • fderiv ℝ f x u
  let ψ' : ℝ → F := fun r => fderiv ℝ f (x + r • u) u - -(fderiv ℝ f (x - r • u) u) - (2 : ℝ) • fderiv ℝ f x u
  have hψ : ∀ r, HasDerivAt ψ (ψ' r) r := fun r => by
    have a1 : HasDerivAt (fun r : ℝ => x + r • u) u r := by
      simpa using ((hasDerivAt_id r).smul_const u).const_add x
    have a2 : HasDerivAt (fun r : ℝ => x - r • u) (-u) r := by
      simpa using ((hasDerivAt_id r).smul_const u).const_sub x
    have b1 := (hd (x + r • u)).hasFDerivAt.comp_hasDerivAt r a1
    have b2 := (hd (x - r • u)).hasFDerivAt.comp_hasDerivAt r a2
    rw [map_neg] at b2
    have b3 : HasDerivAt (fun r : ℝ => (2 * r) • fderiv ℝ f x u) ((2 : ℝ) • fderiv ℝ f x u) r := by
      simpa using ((hasDerivAt_id r).const_mul 2).smul_const (fderiv ℝ f x u)
    exact (b1.sub b2).sub b3
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ) (f' := ψ') (a := 0) (b := 1) (C := C * wG (s - 3) x)
    (fun r _ => (hψ r).hasDerivWithinAt) (fun r hr => by
      have hr' : ‖r • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
        exact mul_le_one₀ hr.2.le (norm_nonneg _) hu
      have h1 := (fderiv ℝ f (x + r • u) + fderiv ℝ f (x - r • u) - (2 : ℝ) • fderiv ℝ f x).le_opNorm u
      have e : (fderiv ℝ f (x + r • u) + fderiv ℝ f (x - r • u) - (2 : ℝ) • fderiv ℝ f x) u = ψ' r := by
        show fderiv ℝ f (x + r • u) u + fderiv ℝ f (x - r • u) u - (2 : ℝ) • fderiv ℝ f x u = _
        simp only [ψ', sub_neg_eq_add]
      rw [e] at h1
      refine h1.trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans (hb _ hr' x))) 1 (by simp)
  have e0 : ψ 0 = 0 := by simp [ψ]
  have e1 : ψ 1 = cdR f u x := by simp [ψ, cdR]
  rw [e0, e1, sub_zero, sub_zero, mul_one] at h
  exact h

lemma contDiff_cdR {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (u : Dir → ℝ) : ContDiff ℝ ∞ (cdR f u) :=
  ((hf.comp (contDiff_id.add contDiff_const)).sub (hf.comp (contDiff_id.sub contDiff_const))).sub
    (contDiff_const.smul ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))

lemma fderiv_cdR {f : (Dir → ℝ) → F} (hf : ContDiff ℝ ∞ f) (u : Dir → ℝ) : fderiv ℝ (cdR f u) = cdR (fderiv ℝ f) u := by
  funext x
  have hd := hf.differentiable (by simp)
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd' := hf'.differentiable (by simp)
  have h1 : HasFDerivAt (fun x => f (x + u)) (fderiv ℝ f (x + u)) x := hasFDerivAt_shift hd u x
  have h2 : HasFDerivAt (fun x => f (x - u)) (fderiv ℝ f (x - u)) x := by
    have := (hd (x - u)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const u)
    rwa [ContinuousLinearMap.comp_id] at this
  have h3 : HasFDerivAt (fun x => fderiv ℝ f x u) (fderiv ℝ (fderiv ℝ f) x u) x := by
    have := (hd' x).hasFDerivAt.clm_apply (hasFDerivAt_const u x)
    refine this.congr_fderiv ?_
    ext v
    have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; exact le_infty' 2)
    simpa using hsym v u
  exact ((h1.sub h2).sub (h3.const_smul (2 : ℝ))).fderiv

/-- **The central difference.** -/
lemma GCl.cd {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) {u : Dir → ℝ} (hu : ‖u‖ ≤ 1) : GCl (s - 3) (cdR f u) := by
  refine ⟨contDiff_cdR hf.1 u, fun q => ?_⟩
  induction q generalizing F s with
  | zero =>
    obtain ⟨C, hC, hb⟩ := hf.cdR_bound hu
    exact ⟨C, hC, fun x => by rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero]; exact hb x⟩
  | succ q ih =>
    obtain ⟨C, hC, hb⟩ := ih hf.fder
    refine ⟨C, hC, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_cdR hf.1, show s - 3 - ((q + 1 : ℕ) : ℝ) = s - 1 - 3 - (q : ℝ) by
      push_cast; ring]
    exact hb x

end YMFlow.M3.Proofs.Kernels
