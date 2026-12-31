module

public import YMFlow.M3.Proofs.Kernels.GCl

/-!
# l.kernels, helper: from the classes at infinity to global functions and to `IsFundSolBound`

`bmp` is smooth, zero for `|x|² ≤ 1/12`, one for `|x|² ≥ 1/4`; `bmp·f` has symbol bounds on `ℝ⁴` when `f` is in a class
at infinity.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- The cutoff at the origin. -/
def bmp (x : Dir → ℝ) : ℝ := Real.smoothTransition ((esq x - 1 / 12) * 6)

lemma contDiff_esq' : ContDiff ℝ ∞ fun x : Dir → ℝ => esq x := by
  unfold esq; exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

lemma contDiff_bmp : ContDiff ℝ ∞ bmp :=
  Real.smoothTransition.contDiff.comp ((contDiff_esq'.sub contDiff_const).mul contDiff_const)

lemma bmp_one {x : Dir → ℝ} (hx : 1 / 4 ≤ esq x) : bmp x = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma bmp_zero {x : Dir → ℝ} (hx : esq x ≤ 1 / 12) : bmp x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma bmp_enorm {x : Dir → ℝ} (hx : 1 / 2 ≤ enorm4 x) : bmp x = 1 := by
  refine bmp_one ?_
  have h := Real.sq_sqrt (Lib.Misc.esq_nonneg x)
  have h2 : (1 / 2 : ℝ) ^ 2 ≤ enorm4 x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  unfold enorm4 at h2
  linarith

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma contDiff_bmp_smul {f : (Dir → ℝ) → F} (hf : ContDiffOn ℝ ∞ f Uo) : ContDiff ℝ ∞ fun x => bmp x • f x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : esq x < 1 / 12
  · have h1 : (fun x => bmp x • f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [contDiff_esq'.continuous.continuousAt.eventually_lt_const hx] with y hy
      rw [bmp_zero hy.le, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · have hU : x ∈ Uo := by
      have h1 := Lib.Poly.esq_le x
      show 1 / 8 < ‖x‖
      rw [not_lt] at hx
      by_contra hc
      rw [not_lt] at hc
      have := pow_le_pow_left₀ (norm_nonneg x) hc 2
      norm_num at this
      linarith
    exact contDiff_bmp.contDiffAt.smul (hf.contDiffAt (isOpen_Uo.mem_nhds hU))

lemma continuous_wG (s : ℝ) : Continuous (wG s) := by
  have h1 : Continuous fun x : Dir → ℝ => 1 + ‖x‖ := continuous_const.add continuous_norm
  have h2 : Continuous fun x : Dir → ℝ => 2 + ‖x‖ := continuous_const.add continuous_norm
  exact (h1.rpow_const fun x => Or.inl (ne_of_gt (by linarith [norm_nonneg x]))).mul
    (h2.log fun x => ne_of_gt (by linarith [norm_nonneg x]))

/-- **Cutoff of a class at infinity.** -/
theorem gcl_bump {s : ℝ} {f : (Dir → ℝ) → F} (hf : IsCl s 1 f) : GCl s fun x => bmp x • f x := by
  have hc := contDiff_bmp_smul hf.1
  refine ⟨hc, fun q => ?_⟩
  have hq : Continuous fun x => iteratedFDeriv ℝ q (fun x => bmp x • f x) x :=
    hc.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Dir → ℝ) 1).exists_bound_of_continuousOn
    (f := fun x => ‖iteratedFDeriv ℝ q (fun x => bmp x • f x) x‖ / wG (s - q) x)
    (hq.norm.div (continuous_wG _) fun x => (wG_pos _ x).ne').continuousOn
  obtain ⟨C, hC, hb⟩ := (hf.2 q).nonneg
  refine ⟨|M| + C * 2 ^ |s - q|, by positivity, fun x => ?_⟩
  have hw := wG_pos (s - q) x
  rcases le_total ‖x‖ 1 with hx | hx
  · have h1 := hM x (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
    rw [Real.norm_eq_abs] at h1
    have h2 := (le_abs_self _).trans (h1.trans (le_abs_self M))
    rw [div_le_iff₀ hw] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hw.le)
    have : 0 ≤ C * 2 ^ |s - q| := by positivity
    linarith
  · have h1 : (fun x => bmp x • f x) =ᶠ[𝓝 x] f := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt (show 1 / 2 < ‖x‖ by linarith)] with y hy
      rw [bmp_one, one_smul]
      have := Lib.Resolvent.sq_norm_le_esq y
      have h3 := pow_le_pow_left₀ (by norm_num) hy.le 2
      linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
    rw [(h1.iteratedFDeriv ℝ q).eq_of_nhds, ← iteratedFDerivWithin_Uo q (mem_Uo (by linarith))]
    refine (hb x (by linarith)).trans ?_
    have h2 := rpow_comp (a := ‖x‖) (b := 1 + ‖x‖) (c := 2) (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith) (s - q)
    have h3 : wt (s - q) 1 x ≤ 2 ^ |s - q| * wG (s - q) x := by
      unfold wt wG Lg
      rw [pow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (log_pos' x).le
    calc C * wt (s - q) 1 x ≤ C * (2 ^ |s - q| * wG (s - q) x) := mul_le_mul_of_nonneg_left h3 hC
      _ ≤ _ := by rw [← mul_assoc, add_mul]; exact le_add_of_nonneg_left (by positivity)

/-- Symbol bounds on `ℝ⁴` give the class at infinity. -/
theorem GCl.isCl {s : ℝ} {f : (Dir → ℝ) → F} (hf : GCl s f) : IsCl s 1 f := by
  refine ⟨hf.1.contDiffOn, fun q => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 q
  refine ⟨C * 5 ^ |s - q|, fun x hx => ?_⟩
  rw [iteratedFDerivWithin_Uo q (mem_Uo hx)]
  refine (hb x).trans ?_
  have h2 := rpow_comp (a := 1 + ‖x‖) (b := ‖x‖) (c := 5) (by linarith) (by linarith) (by norm_num) (by linarith)
    (by linarith) (s - q)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (log_pos' x).le) hC
  unfold wt wG Lg
  rw [pow_one]
  exact h3.trans (le_of_eq (by ring))

lemma GCl.re {s : ℝ} {f : (Dir → ℝ) → ℂ} (hf : GCl s f) : GCl s fun x => (f x).re := by
  refine ⟨Complex.reCLM.contDiff.comp hf.1, fun q => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 q
  refine ⟨‖Complex.reCLM‖ * C, by positivity, fun x => ?_⟩
  have e : iteratedFDeriv ℝ q (fun x => (f x).re) x =
      Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ q f x) :=
    Complex.reCLM.iteratedFDeriv_comp_left (hf.1.contDiffAt (x := x)) (by exact_mod_cast le_top)
  rw [e, mul_assoc]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))

/-- **The bounds of `IsFundSolBound`.** -/
theorem GCl.fsb {a : ℤ} {j : ℕ} {f : (Dir → ℝ) → ℂ} (hf : GCl ((a : ℝ) + 2 * j) f) :
    IsFundSolBound a j fun x => (f x).re := by
  refine ⟨hf.re.1, fun q => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.re.2 q
  refine ⟨C * 2 ^ |(a : ℝ) + 2 * j - q|, fun x hx => (hb x).trans ?_⟩
  have h1 := Lib.Poly.norm_le_enorm4 x
  have h3 := Lib.Poly.enorm4_le x
  have h2 := rpow_comp (a := 1 + ‖x‖) (b := enorm4 x) (c := 2) (by positivity) (by linarith) (by norm_num) (by linarith)
    (by linarith) ((a : ℝ) + 2 * j - q)
  unfold wG
  rw [mul_assoc C, mul_assoc C]
  refine mul_le_mul_of_nonneg_left (mul_le_mul h2 (Real.log_le_log (by positivity) (by linarith)) (log_pos' x).le
    ?_) hC
  have : 0 ≤ enorm4 x := by linarith
  positivity

/-- From a class at infinity to a function with the bounds. -/
theorem exists_fsb {a : ℤ} {j : ℕ} {f : (Dir → ℝ) → ℂ} (hf : IsCl ((a : ℝ) + 2 * j) 1 f) :
    ∃ G : (Dir → ℝ) → ℝ, IsFundSolBound a j G ∧ ∀ x, 1 ≤ enorm4 x → G x = (f x).re :=
  ⟨_, (gcl_bump hf).fsb, fun x hx => by rw [bmp_enorm (by linarith), one_smul]⟩

end YMFlow.M3.Proofs.Kernels
