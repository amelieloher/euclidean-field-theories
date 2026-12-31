module

public import YMFlow.Paper.Defs.AppB
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# l.annulus, helper: a lattice sum is its integral up to the third derivatives (B:986)

For `f` of class `C³` on `ℝ⁴` vanishing outside the sup-norm ball of radius `ρ ≥ 0`, with the third derivatives along
the coordinate axes bounded by `B`, and every shift `a`:
`|Σ_{x∈ℤ⁴} f(x + a) - ∫f| ≤ 4(2ρ+3)⁴B` (`latSum_le`). The paper uses Poisson summation; here the periodic function
`P(c) = Σ_x f(x + c)` is compared with its mean `∫f` over the unit cube: along each axis, `P`, `P'`, `P''` are
periodic, `P'` and `P''` have zeros (Rolle), so the oscillation of `P` is at most `sup|P'''|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

/-! ## One variable -/

private lemma per_iter {h : ℝ → ℝ} (hp : Function.Periodic h 1) (k : ℕ) :
    Function.Periodic (iteratedDeriv k h) 1 := by
  intro s
  have e : (fun z => h (z + 1)) = h := funext hp
  have := congrFun (iteratedDeriv_comp_add_const (f := h) (n := k) (s := (1 : ℝ))) s
  rw [e] at this
  exact this.symm

/-- A periodic function with derivative at most `M` oscillates by at most `M`. -/
private lemma osc_of_deriv {k : ℝ → ℝ} (hd : Differentiable ℝ k) (hp : Function.Periodic k 1) {M : ℝ}
    (hM : ∀ s, |deriv k s| ≤ M) (s s' : ℝ) : |k s - k s'| ≤ M := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set n : ℤ := ⌊s' - s⌋
  set s'' : ℝ := s + Int.fract (s' - s)
  have e : k s' = k s'' := by
    have h1 : s' = s'' + (n : ℝ) * 1 := by
      simp only [s'', n, Int.fract, mul_one]; ring
    rw [h1]; exact (hp.int_mul n) s''
  rw [e]
  have mv := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) (fun x _ => (Real.norm_eq_abs _).le.trans (hM x)) (mem_univ s'') (mem_univ s)
  simp only [Real.norm_eq_abs] at mv
  have : |s - s''| ≤ 1 := by
    simp only [s'']
    rw [show s - (s + Int.fract (s' - s)) = -Int.fract (s' - s) by ring, abs_neg,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  calc |k s - k s''| ≤ M * |s - s''| := mv
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left this M0
    _ = M := mul_one M

private lemma abs_le_of_zero {k : ℝ → ℝ} (hd : Differentiable ℝ k) (hp : Function.Periodic k 1) {M : ℝ}
    (hM : ∀ s, |deriv k s| ≤ M) {c : ℝ} (hc : k c = 0) (s : ℝ) : |k s| ≤ M := by
  simpa [hc] using osc_of_deriv hd hp hM s c

private lemma exists_deriv_zero {h : ℝ → ℝ} (hd : Differentiable ℝ h) (hp : Function.Periodic h 1) :
    ∃ c, deriv h c = 0 := by
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero (show (0 : ℝ) < 1 by norm_num) hd.continuous.continuousOn
    (by simpa using (hp 0).symm)
  exact ⟨c, hc⟩

/-- **One variable**: a `1`-periodic `C³` function oscillates by at most `sup|h'''|`. -/
theorem osc_three {h : ℝ → ℝ} (hc : ContDiff ℝ 3 h) (hp : Function.Periodic h 1) {B : ℝ}
    (hB : ∀ s, |iteratedDeriv 3 h s| ≤ B) (s s' : ℝ) : |h s - h s'| ≤ B := by
  have d0 : Differentiable ℝ (iteratedDeriv 0 h) := hc.differentiable_iteratedDeriv 0 (by norm_num)
  have d1 : Differentiable ℝ (iteratedDeriv 1 h) := hc.differentiable_iteratedDeriv 1 (by norm_num)
  have d2 : Differentiable ℝ (iteratedDeriv 2 h) := hc.differentiable_iteratedDeriv 2 (by norm_num)
  have D1 : deriv (iteratedDeriv 0 h) = iteratedDeriv 1 h := (iteratedDeriv_succ).symm
  have D2 : deriv (iteratedDeriv 1 h) = iteratedDeriv 2 h := (iteratedDeriv_succ).symm
  have D3 : deriv (iteratedDeriv 2 h) = iteratedDeriv 3 h := (iteratedDeriv_succ).symm
  obtain ⟨c1, hc1⟩ := exists_deriv_zero d0 (per_iter hp 0)
  obtain ⟨c2, hc2⟩ := exists_deriv_zero d1 (per_iter hp 1)
  rw [D1] at hc1
  rw [D2] at hc2
  have b2 : ∀ s, |iteratedDeriv 2 h s| ≤ B :=
    abs_le_of_zero d2 (per_iter hp 2) (fun s => by rw [D3]; exact hB s) hc2
  have b1 : ∀ s, |iteratedDeriv 1 h s| ≤ B :=
    abs_le_of_zero d1 (per_iter hp 1) (fun s => by rw [D2]; exact b2 s) hc1
  have := osc_of_deriv d0 (per_iter hp 0) (fun s => by rw [D1]; exact b1 s) s s'
  simpa using this

/-! ## Boxes of lattice points -/

/-- The unit vector `e_i` of `ℝ⁴`. -/
def eR (i : Dir) : Dir → ℝ := Pi.single i 1

/-- The lattice points `x` with `|x_k + c_k| ≤ r` for every `k`. -/
def box (r : ℝ) (c : Dir → ℝ) : Finset (Pt ℤ) :=
  Fintype.piFinset fun k => Finset.Icc ⌈-r - c k⌉ ⌊r - c k⌋

lemma mem_box {r : ℝ} {c : Dir → ℝ} {x : Pt ℤ} : x ∈ box r c ↔ ∀ k, |(x k : ℝ) + c k| ≤ r := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  refine forall_congr' fun k => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma card_box {r : ℝ} (hr : 0 ≤ r) (c : Dir → ℝ) : ((box r c).card : ℝ) ≤ (2 * r + 1) ^ 4 := by
  rw [box, Fintype.card_piFinset, Nat.cast_prod]
  have : ∀ k : Dir, (((Finset.Icc ⌈-r - c k⌉ ⌊r - c k⌋).card : ℕ) : ℝ) ≤ 2 * r + 1 := by
    intro k
    rw [Int.card_Icc]
    have h1 := Int.floor_le (r - c k)
    have h2 := Int.le_ceil (-r - c k)
    rcases le_or_gt 0 (⌊r - c k⌋ + 1 - ⌈-r - c k⌉) with h | h
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]; push_cast; linarith
    · rw [Int.toNat_of_nonpos h.le]; simp; linarith
  calc ∏ k : Dir, (((Finset.Icc ⌈-r - c k⌉ ⌊r - c k⌋).card : ℕ) : ℝ) ≤ ∏ _k : Dir, (2 * r + 1) :=
        Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun k _ => this k
    _ = (2 * r + 1) ^ 4 := by simp

private lemma ptR_add_single (x : Pt ℤ) (i : Dir) : ptR (x + Pi.single i 1) = ptR x + eR i := by
  funext k
  simp only [ptR, eR, Pi.add_apply, Int.cast_add]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

/-! ## The periodisation -/

variable {f : (Dir → ℝ) → ℝ} {ρ : ℝ}

/-- `P(c) = Σ_{x∈ℤ⁴} f(x + c)`. -/
def latP (f : (Dir → ℝ) → ℝ) (c : Dir → ℝ) : ℝ := ∑' x : Pt ℤ, f (ptR x + c)

private lemma vanish_far (hs : ∀ y, ρ < ‖y‖ → f y = 0) {c c' : Dir → ℝ} (hcc : ‖c - c'‖ ≤ 1) {x : Pt ℤ}
    (hx : x ∉ box (ρ + 1) c') : f (ptR x + c) = 0 := by
  rw [mem_box] at hx
  simp only [not_forall, not_le] at hx
  obtain ⟨k, hk⟩ := hx
  apply hs
  have h1 : |c k - c' k| ≤ 1 := by
    have := norm_le_pi_norm (c - c') k
    simpa [Real.norm_eq_abs] using this.trans hcc
  have h2 : ρ < |(ptR x + c) k| := by
    simp only [Pi.add_apply, ptR]
    have := abs_sub_abs_le_abs_sub ((x k : ℝ) + c' k) ((x k : ℝ) + c k)
    rw [show (x k : ℝ) + c' k - ((x k : ℝ) + c k) = -(c k - c' k) by ring, abs_neg] at this
    linarith
  exact h2.trans_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ptR x + c) k)

private lemma latP_eq_sum (hs : ∀ y, ρ < ‖y‖ → f y = 0) {c c' : Dir → ℝ} (hcc : ‖c - c'‖ ≤ 1) :
    latP f c = ∑ x ∈ box (ρ + 1) c', f (ptR x + c) :=
  tsum_eq_sum fun _ hx => vanish_far hs hcc hx

private lemma norm_smul_eR (s : ℝ) (i : Dir) : ‖s • eR i‖ = |s| := by
  rw [norm_smul, Real.norm_eq_abs]
  have : ‖eR i‖ = 1 := by
    rw [eR, Pi.norm_single, norm_one]
  rw [this, mul_one]

private lemma latP_add_eR (c : Dir → ℝ) (i : Dir) : latP f (c + eR i) = latP f c := by
  unfold latP
  have := (Equiv.addRight (Pi.single i (1 : ℤ) : Pt ℤ)).tsum_eq (fun x => f (ptR x + c))
  rw [← this]
  refine tsum_congr fun x => ?_
  simp only [Equiv.coe_addRight, ptR_add_single]
  congr 1; abel

private lemma lin_cd (x : Pt ℤ) (c : Dir → ℝ) (i : Dir) :
    ContDiff ℝ 3 (fun s : ℝ => ptR x + (c + s • eR i)) := by fun_prop

section Axis

variable (hf : ContDiff ℝ 3 f) (hs : ∀ y, ρ < ‖y‖ → f y = 0)
include hf hs

omit hf in
private lemma line_eq (c : Dir → ℝ) (i : Dir) (s0 : ℝ) :
    (fun s : ℝ => latP f (c + s • eR i)) =ᶠ[𝓝 s0]
      fun s => ∑ x ∈ box (ρ + 1) (c + s0 • eR i), f (ptR x + (c + s • eR i)) := by
  have : ∀ᶠ s in 𝓝 s0, |s - s0| < 1 := by
    have := Metric.ball_mem_nhds s0 (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [this] with s hs'
    simpa [Real.dist_eq] using hs'
  filter_upwards [this] with s hs'
  refine latP_eq_sum hs ?_
  rw [show c + s • eR i - (c + s0 • eR i) = (s - s0) • eR i by rw [sub_smul]; abel, norm_smul_eR]
  exact hs'.le

private lemma line_contDiff (c : Dir → ℝ) (i : Dir) : ContDiff ℝ 3 (fun s : ℝ => latP f (c + s • eR i)) := by
  refine contDiff_iff_contDiffAt.2 fun s0 => ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ (line_eq hs c i s0)
  exact (ContDiff.sum fun x _ => hf.comp (lin_cd x c i)).contDiffAt

private lemma line_deriv3 (hρ : 0 ≤ ρ) {B : ℝ}
    (hB : ∀ (y : Dir → ℝ) (j : Dir) (s : ℝ), |iteratedDeriv 3 (fun s => f (y + s • eR j)) s| ≤ B)
    (c : Dir → ℝ) (i : Dir) (s0 : ℝ) :
    |iteratedDeriv 3 (fun s : ℝ => latP f (c + s • eR i)) s0| ≤ (2 * ρ + 3) ^ 4 * B := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 i 0)
  rw [(line_eq hs c i s0).iteratedDeriv_eq 3]
  rw [iteratedDeriv_fun_sum (f := fun x s => f (ptR x + (c + s • eR i)))
    (fun x _ => (hf.comp (lin_cd x c i)).contDiffAt)]
  have hterm : ∀ x : Pt ℤ, |iteratedDeriv 3 (fun s => f (ptR x + (c + s • eR i))) s0| ≤ B := by
    intro x
    have := hB (ptR x + c) i s0
    simpa only [add_assoc] using this
  calc |∑ x ∈ box (ρ + 1) (c + s0 • eR i), iteratedDeriv 3 (fun s => f (ptR x + (c + s • eR i))) s0|
      ≤ ∑ x ∈ box (ρ + 1) (c + s0 • eR i), |iteratedDeriv 3 (fun s => f (ptR x + (c + s • eR i))) s0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ box (ρ + 1) (c + s0 • eR i), B := Finset.sum_le_sum fun x _ => hterm x
    _ = ((box (ρ + 1) (c + s0 • eR i)).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ρ + 3) ^ 4 * B := by
        refine mul_le_mul_of_nonneg_right ?_ B0
        have := card_box (show 0 ≤ ρ + 1 by linarith) (c + s0 • eR i)
        exact this.trans_eq (by ring)

private lemma axis_osc (hρ : 0 ≤ ρ) {B : ℝ}
    (hB : ∀ (y : Dir → ℝ) (j : Dir) (s : ℝ), |iteratedDeriv 3 (fun s => f (y + s • eR j)) s| ≤ B)
    (c : Dir → ℝ) (i : Dir) (s : ℝ) :
    |latP f c - latP f (c + s • eR i)| ≤ (2 * ρ + 3) ^ 4 * B := by
  have hp : Function.Periodic (fun s : ℝ => latP f (c + s • eR i)) 1 := by
    intro s
    simp only
    rw [add_smul, one_smul, ← add_assoc]
    exact latP_add_eR _ i
  have := osc_three (line_contDiff hf hs c i) hp (line_deriv3 hf hs hρ hB c i) 0 s
  simpa using this

/-- The oscillation of the periodisation: `|P(a) - P(b)| ≤ 4(2ρ+3)⁴B`, one axis at a time. -/
theorem latP_osc (hρ : 0 ≤ ρ) {B : ℝ}
    (hB : ∀ (y : Dir → ℝ) (j : Dir) (s : ℝ), |iteratedDeriv 3 (fun s => f (y + s • eR j)) s| ≤ B)
    (a b : Dir → ℝ) : |latP f a - latP f b| ≤ 4 * ((2 * ρ + 3) ^ 4 * B) := by
  set d1 := a + (b 0 - a 0) • eR 0
  set d2 := d1 + (b 1 - a 1) • eR 1
  set d3 := d2 + (b 2 - a 2) • eR 2
  have hb : b = d3 + (b 3 - a 3) • eR 3 := by
    funext k; fin_cases k <;> simp [d1, d2, d3, eR]
  have h1 := axis_osc hf hs hρ hB a 0 (b 0 - a 0)
  have h2 := axis_osc hf hs hρ hB d1 1 (b 1 - a 1)
  have h3 := axis_osc hf hs hρ hB d2 2 (b 2 - a 2)
  have h4 := axis_osc hf hs hρ hB d3 3 (b 3 - a 3)
  rw [← hb] at h4
  have t1 := abs_sub_le (latP f a) (latP f d1) (latP f b)
  have t2 := abs_sub_le (latP f d1) (latP f d2) (latP f b)
  have t3 := abs_sub_le (latP f d2) (latP f d3) (latP f b)
  linarith

end Axis

/-! ## The unit cube -/

/-- The unit cube `[0,1)⁴`, a fundamental domain of `ℤ⁴`. -/
def cube : Set (Dir → ℝ) := Set.pi univ fun _ => Ico 0 1

lemma volume_cube : volume cube = 1 := by
  simp [cube, Real.volume_pi_Ico]

private lemma norm_le_one_of_cube {y : Dir → ℝ} (hy : y ∈ cube) : ‖y - 0‖ ≤ 1 := by
  rw [sub_zero]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  have := hy k (mem_univ k)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [this.1], this.2.le⟩

private lemma lat_mem (x : Pt ℤ) : ptR x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ Dir)) := by
  rw [Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ Dir)]
  intro i
  exact ⟨x i, by simp [ptR]⟩

/-- The lattice `ℤ⁴` as the `ℤ`-span of the standard basis. -/
private def latEquiv : Pt ℤ ≃ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ Dir))).toAddSubgroup :=
  Equiv.ofBijective (fun x => ⟨ptR x, lat_mem x⟩) <| by
    constructor
    · intro x y hxy
      funext k
      have := congrFun (congrArg Subtype.val hxy) k
      simpa [ptR] using this
    · rintro ⟨g, hg⟩
      have hg' := (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ Dir) g).1 hg
      choose n hn using hg'
      refine ⟨n, Subtype.ext ?_⟩
      funext k
      simpa [ptR] using hn k

/-- `∫f = Σ_{x∈ℤ⁴} ∫_{[0,1)⁴} f(x + y) dy`. -/
theorem integral_eq_tsum_cube (hfi : Integrable f) :
    ∫ y, f y = ∑' x : Pt ℤ, ∫ y in cube, f (ptR x + y) := by
  have hF := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ Dir) (volume : Measure (Dir → ℝ))
  rw [ZSpan.fundamentalDomain_pi_basisFun] at hF
  haveI : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ Dir))).toAddSubgroup :=
    Countable.of_equiv _ latEquiv
  rw [hF.integral_eq_tsum'' f hfi, ← latEquiv.tsum_eq]
  rfl

/-- **The lattice sum and the integral** (B:986, with three derivatives along the axes in place of six). -/
theorem latSum_le (hf : ContDiff ℝ 3 f) (hs : ∀ y, ρ < ‖y‖ → f y = 0) (hρ : 0 ≤ ρ) {B : ℝ}
    (hB : ∀ (y : Dir → ℝ) (j : Dir) (s : ℝ), |iteratedDeriv 3 (fun s => f (y + s • eR j)) s| ≤ B)
    (a : Dir → ℝ) : |∑' x : Pt ℤ, f (ptR x + a) - ∫ y, f y| ≤ 4 * ((2 * ρ + 3) ^ 4 * B) := by
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Dir → ℝ) ρ) fun y hy => hs y ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcs
  have hint : ∀ x : Pt ℤ, IntegrableOn (fun y => f (ptR x + y)) cube :=
    fun x => (hfi.comp_add_left (ptR x)).integrableOn
  set F := box (ρ + 1) 0
  have e1 : ∫ y, f y = ∫ y in cube, ∑ x ∈ F, f (ptR x + y) := by
    rw [integral_eq_tsum_cube hfi, integral_finsetSum _ fun x _ => hint x]
    refine tsum_eq_sum fun x hx => setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    exact vanish_far hs (norm_le_one_of_cube hy) hx
  have hcube : volume cube < ⊤ := by rw [volume_cube]; exact ENNReal.one_lt_top
  have e2 : latP f a = ∫ _y in cube, latP f a := by
    rw [setIntegral_const, Measure.real, volume_cube]; simp
  have e3 : latP f a - ∫ y, f y = ∫ y in cube, (latP f a - ∑ x ∈ F, f (ptR x + y)) := by
    rw [e1, integral_sub (integrableOn_const (C := latP f a) hcube.ne enorm_ne_top) (integrable_finsetSum _ fun x _ => hint x), ← e2]
  unfold latP at e3
  rw [e3, ← Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const (f := fun y => latP f a - ∑ x ∈ F, f (ptR x + y)) hcube
    (C := 4 * ((2 * ρ + 3) ^ 4 * B)) fun y hy => by
      rw [← latP_eq_sum hs (norm_le_one_of_cube hy), Real.norm_eq_abs]
      exact latP_osc hf hs hρ hB a y
  rw [Measure.real, volume_cube] at this
  simpa [latP] using this

end YMFlow.M3.Proofs.Annulus
