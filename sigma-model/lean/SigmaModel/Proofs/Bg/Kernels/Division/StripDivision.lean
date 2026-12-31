module

public import SigmaModel.Statements.Bg.Kernels.StripDivision
public import Mathlib.Analysis.SpecificLimits.Normed
public import SigmaModel.Proofs.Bg.Kernels.Division.CauchyBounds
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Division of strip symbols and kernels

Division on strips and boxes is used at L869, L970, L990, L6720–L6725 and L6793–L6812.


-/

public section

namespace SigmaModel.Bg

theorem KernelLineDivision.proof : KernelLineDivision.Stmt := by
  intro R _ _ a S ha hS μ c r size hr h0
  have hexp1 : Real.exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hgeo : HasSum (fun n : ℕ => Real.exp (-a) ^ n) (1 - Real.exp (-a))⁻¹ :=
    hasSum_geometric_of_lt_one (Real.exp_pos _).le hexp1
  have hsz : ∀ (x : Lattice) (n : ℤ), size (x + (Pi.single μ n : Lattice)) =
      size x - |(x μ : ℝ) - c μ| + |(x μ : ℝ) + n - c μ| := by
    intro x n
    simp only [size, ← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
    have h1 : ∀ ν ∈ Finset.univ.erase μ,
        |(((x + (Pi.single μ n : Lattice)) ν : ℤ) : ℝ) - c ν| = |(x ν : ℝ) - c ν| := by
      intro ν hν
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hν), add_zero]
    rw [Finset.sum_congr rfl h1, Pi.add_apply, Pi.single_eq_same]
    push_cast; ring
  have hexp : ∀ (s : ℝ) (n : ℕ), S * Real.exp (-a * (s + n)) =
      S * Real.exp (-a * s) * Real.exp (-a) ^ n := by
    intro s n
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hN : ∀ s : ℝ, HasSum (fun n : ℕ => S * Real.exp (-a * (s + n)))
      (S * (1 - Real.exp (-a))⁻¹ * Real.exp (-a * s)) := by
    intro s
    simp_rw [hexp]
    convert hgeo.mul_left (S * Real.exp (-a * s)) using 1; ring
  -- one of the two half lines leaves the centre at once, and both sums converge
  have hhalf : ∀ x : Lattice,
      Summable (fun n : ℕ => r (x + (Pi.single μ (n : ℤ) : Lattice))) ∧
      Summable (fun n : ℕ => r (x + (Pi.single μ (-((n : ℤ) + 1)) : Lattice))) := by
    intro x
    have hb : ∀ n : ℕ,
        size x - 2 * |(x μ : ℝ) - c μ| + n ≤ size (x + (Pi.single μ (n : ℤ) : Lattice)) ∧
        size x - 2 * |(x μ : ℝ) - c μ| + n ≤
          size (x + (Pi.single μ (-((n : ℤ) + 1)) : Lattice)) := by
      intro n
      rw [hsz, hsz]; push_cast
      constructor <;>
      · rcases abs_cases ((x μ : ℝ) - c μ) with h | h <;>
          [rcases abs_cases ((x μ : ℝ) + n - c μ) with h' | h';
           rcases abs_cases ((x μ : ℝ) + n - c μ) with h' | h'] <;>
          rcases abs_cases ((x μ : ℝ) + -(↑n + 1) - c μ) with h'' | h'' <;> linarith
    constructor <;> refine Summable.of_norm_bounded
      (hN (size x - 2 * |(x μ : ℝ) - c μ|)).summable fun n => (hr _).trans ?_
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [(hb n).1])) hS
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [(hb n).2])) hS
  let A : Lattice → R := fun x => ∑' n : ℕ, r (x + (Pi.single μ (n : ℤ) : Lattice))
  let B : Lattice → R := fun x => ∑' n : ℕ, r (x + (Pi.single μ (-((n : ℤ) + 1)) : Lattice))
  have hAB : ∀ x, A x + B x = 0 := by
    intro x
    rw [← h0 x]
    exact (tsum_of_nat_of_neg_add_one (f := fun n : ℤ => r (x + (Pi.single μ n : Lattice)))
      (hhalf x).1 (hhalf x).2).symm
  refine ⟨fun x => -A x, fun x => ?_, fun x => ?_⟩
  · have h1 : A x = r x + A (x + (Pi.single μ 1 : Lattice)) := by
      simp only [A]
      rw [(hhalf x).1.tsum_eq_zero_add]
      congr 1
      · simp
      · refine tsum_congr fun n => ?_
        rw [add_assoc, ← Pi.single_add]; push_cast; rw [add_comm (1 : ℤ)]
    change -A (x + (Pi.single μ 1 : Lattice)) - -A x = r x
    rw [h1]; abel
  · rcases le_total (c μ) (x μ : ℝ) with h | h
    · rw [norm_neg]
      refine tsum_of_norm_bounded (hN (size x)) fun n => (hr _).trans (le_of_eq ?_)
      rw [hsz, abs_of_nonneg (by linarith : 0 ≤ (x μ : ℝ) - c μ), abs_of_nonneg (by
        push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
      push_cast; congr 2; ring
    · change ‖-A x‖ ≤ _
      rw [show -A x = B x from neg_eq_of_add_eq_zero_right (hAB x)]
      refine tsum_of_norm_bounded (hN (size x)) fun n => (hr _).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hS
      rw [hsz, abs_of_nonpos (by linarith : (x μ : ℝ) - c μ ≤ 0), abs_of_nonpos (by
        push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
      push_cast; nlinarith


open Set Metric Filter
open scoped Topology Interval

private abbrev Momentum := Fin 2 → ℂ

private noncomputable def coordinateSlope (f : Momentum → ℂ) (μ : Fin 2) (p : Momentum) : ℂ :=
  dslope (fun z => f (Function.update p μ z)) 0 (p μ)

private lemma differentiable_update (μ : Fin 2) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {p : E → Momentum} {w : E → ℂ}
    (hp : Differentiable ℂ p) (hw : Differentiable ℂ w) :
    Differentiable ℂ (fun x => Function.update (p x) μ (w x)) := by
  apply differentiable_pi.mpr
  intro j
  by_cases hj : j = μ
  · subst j
    simpa using hw
  · simpa [Function.update_of_ne hj] using (differentiable_pi.mp hp j)

private lemma coordinateSlope_mul (f : Momentum → ℂ) (μ : Fin 2) (p : Momentum) :
    p μ * coordinateSlope f μ p = f p - f (Function.update p μ 0) := by
  simpa [coordinateSlope, smul_eq_mul] using
    sub_smul_dslope (fun z => f (Function.update p μ z)) 0 (p μ)

private lemma coordinateSlope_at_zero {f : Momentum → ℂ} {μ : Fin 2} {p : Momentum}
    (hp : p μ = 0) (hf : DifferentiableAt ℂ f p) :
    coordinateSlope f μ p = fderiv ℂ f p (Pi.single μ 1) := by
  rw [coordinateSlope, hp, dslope_same]
  have h₀ : Function.update p μ 0 = p := hp ▸ Function.update_eq_self μ p
  have hu : HasDerivAt (Function.update p μ) (Pi.single μ 1) 0 := by
    have hfun : Function.update p μ =
        (fun z => p + ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) μ z) := by
      ext z j
      by_cases hj : j = μ
      · subst j
        simp [hp]
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [hfun]
    let L := ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) μ
    have hL := L.hasFDerivAt (x := (0 : ℂ))
    exact (hL.comp_hasDerivAt (0 : ℂ) (hasDerivAt_id (0 : ℂ))).const_add p
  rw [← h₀] at hf
  simpa [h₀, Function.comp_def] using (hf.hasFDerivAt.comp_hasDerivAt 0 hu).deriv

private lemma coordinateSlope_differentiableAt_zero {U : Set Momentum}
    (hU : IsOpen U) {f : Momentum → ℂ} (hf : DifferentiableOn ℂ f U)
    (μ : Fin 2) {x : Momentum} (hx : x ∈ U) (hx0 : x μ = 0) :
    DifferentiableAt ℂ (coordinateSlope f μ) x := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r := d / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hmem (p : Momentum) (hp : p ∈ ball x r) (w : ℂ) (hw : w ∈ closedBall 0 r) :
      Function.update p μ w ∈ U := by
    apply hball
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.le).2 fun j => ?_) (by dsimp [r]; linarith)
    by_cases hj : j = μ
    · subst j
      simpa [hx0] using mem_closedBall_zero_iff.mp hw
    · simp only [Pi.sub_apply, Function.update_of_ne hj]
      exact (norm_le_pi_norm (p - x) j).trans (by simpa [dist_eq_norm] using (mem_ball.mp hp).le)
  have hcoord (p : Momentum) (hp : p ∈ ball x r) : ‖p μ‖ < r := by
    have hn := norm_le_pi_norm (p - x) μ
    simp only [Pi.sub_apply, hx0, sub_zero] at hn
    exact hn.trans_lt (by simpa [dist_eq_norm] using hp)
  let F : Momentum → ℝ → ℂ := fun p t =>
    let w := circleMap 0 r t
    (w * Complex.I) * ((w - p μ)⁻¹ *
      ((f (Function.update p μ w) - f (Function.update p μ 0)) / w))
  have hw (t : ℝ) : ‖circleMap 0 r t‖ = r := by
    rw [norm_circleMap_zero, abs_of_pos hr]
  have hwne (p : Momentum) (hp : p ∈ ball x r) (t : ℝ) : circleMap 0 r t - p μ ≠ 0 := by
    intro heq
    have he := congrArg norm (sub_eq_zero.mp heq)
    rw [hw] at he
    exact (hcoord p hp).ne he.symm
  have hFcont : ContinuousOn (fun z : Momentum × ℝ => F z.1 z.2) (ball x r ×ˢ univ) := by
    have h₁ : Continuous (fun z : Momentum × ℝ => Function.update z.1 μ (circleMap 0 r z.2)) :=
      continuous_fst.update _ ((continuous_circleMap _ _).comp continuous_snd)
    have h₂ : Continuous (fun z : Momentum × ℝ => Function.update z.1 μ 0) :=
      continuous_fst.update _ continuous_const
    have hm₁ : MapsTo (fun z : Momentum × ℝ => Function.update z.1 μ (circleMap 0 r z.2))
        (ball x r ×ˢ univ) U :=
      fun z hz => hmem _ hz.1 _ (mem_closedBall_zero_iff.mpr (hw _).le)
    have hm₂ : MapsTo (fun z : Momentum × ℝ => Function.update z.1 μ 0) (ball x r ×ˢ univ) U :=
      fun z hz => hmem _ hz.1 _ (mem_closedBall_self hr.le)
    have h₃ := (continuous_circleMap 0 r).comp (continuous_snd (X := Momentum))
    have h₄ : Continuous (fun z : Momentum × ℝ => z.1 μ) :=
      (continuous_apply μ).comp continuous_fst
    exact (h₃.mul continuous_const).continuousOn.mul
      (((h₃.sub h₄).continuousOn.inv₀ (fun z hz => hwne _ hz.1 _)).mul
      (((hf.continuousOn.comp h₁.continuousOn hm₁).sub
        (hf.continuousOn.comp h₂.continuousOn hm₂)).div h₃.continuousOn
        (fun z _ => norm_ne_zero_iff.mp ((hw z.2).trans_ne hr.ne'))))
  have hFd (t : ℝ) : DifferentiableOn ℂ (fun p => F p t) (ball x r) := by
    have h₁ := hf.comp ((differentiable_update μ differentiable_id
      (differentiable_const (circleMap 0 r t))).differentiableOn)
      (fun p hp => hmem p hp _ (mem_closedBall_zero_iff.mpr (hw _).le))
    have h₂ := hf.comp ((differentiable_update μ differentiable_id
      (differentiable_const (0 : ℂ))).differentiableOn)
      (fun p hp => hmem p hp _ (mem_closedBall_self hr.le))
    have hi : DifferentiableOn ℂ (fun p : Momentum => (circleMap 0 r t - p μ)⁻¹) (ball x r) :=
      ((differentiableOn_const _).sub ((ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 2 => ℂ) μ).differentiable.differentiableOn)).inv (fun p hp => hwne p hp t)
    have hprod := (differentiableOn_const (circleMap 0 r t * Complex.I)).mul
      (hi.mul ((h₁.sub h₂).mul_const (circleMap 0 r t)⁻¹))
    convert hprod using 1
    ext p
    simp [F, div_eq_mul_inv]
  have hInt := KernelDivision.differentiableAt_intervalIntegral hr Real.two_pi_pos.le
    hFcont (fun t _ => hFd t)
  have hcauchy (p : Momentum) (hp : p ∈ ball x r) :
      (∫ t in (0 : ℝ)..2 * Real.pi, F p t) =
        (2 * (Real.pi : ℂ) * Complex.I) * coordinateSlope f μ p := by
    let u : ℂ → ℂ := fun w => f (Function.update p μ w)
    have hu : DifferentiableOn ℂ u (closedBall 0 r) :=
      hf.comp
        ((differentiable_update μ (differentiable_const p) differentiable_id).differentiableOn)
        (fun w hw' => hmem p hp w hw')
    have hds := (Complex.differentiableOn_dslope (closedBall_mem_nhds 0 hr)).2 hu
    have hc := hds.circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr (hcoord p hp))
    rw [circleIntegral] at hc
    simp only [smul_eq_mul, deriv_circleMap] at hc
    change _ = 2 * (Real.pi : ℂ) * Complex.I * dslope u 0 (p μ)
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro t _
    have hne : circleMap 0 r t ≠ 0 :=
      norm_ne_zero_iff.mp ((hw t).trans_ne hr.ne')
    simp [F, dslope_of_ne _ hne, slope_def_module, smul_eq_mul, u, div_eq_inv_mul]
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
  refine (hInt.const_mul c⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hr] with p hp
  rw [hcauchy p hp, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]


private def coordinateBox (J : Set (Fin 2)) (R a : ℝ) : Set Momentum :=
  {p | p ∈ momentumStrip a ∧ ∀ j ∈ J, |(p j).re| < R}

private lemma coordinateBox_open (J : Set (Fin 2)) (R a : ℝ) : IsOpen (coordinateBox J R a) := by
  have heq : coordinateBox J R a =
      momentumStrip a ∩ ⋂ j : J, {p : Momentum | |(p j).re| < R} := by
    ext p
    simp only [coordinateBox, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
  rw [heq]
  exact (KernelDivision.isOpen_momentumStrip a).inter (isOpen_iInter_of_finite fun j =>
    isOpen_lt ((Complex.continuous_re.comp (continuous_apply j.val)).abs) continuous_const)

private lemma coordinateBox_mono {J : Set (Fin 2)} {R a R' a' : ℝ}
    (hR : R' ≤ R) (ha : a' ≤ a) : coordinateBox J R' a' ⊆ coordinateBox J R a :=
  fun _ hp => ⟨fun j => (hp.1 j).trans_le ha, fun j hj => (hp.2 j hj).trans_le hR⟩

private lemma update_mem_coordinateBox {J : Set (Fin 2)} {R a : ℝ} {p : Momentum}
    (hp : p ∈ coordinateBox J R a) (μ : Fin 2) {w : ℂ} (hi : |w.im| < a) (hr : |w.re| < R) :
    Function.update p μ w ∈ coordinateBox J R a := by
  constructor
  · intro j
    by_cases hj : j = μ
    · subst j; simpa using hi
    · simpa [Function.update_of_ne hj] using hp.1 j
  · intro j hjJ
    by_cases hj : j = μ
    · subst j; simpa using hr
    · simpa [Function.update_of_ne hj] using hp.2 j hjJ

private lemma coordinateSlope_differentiableOn {J : Set (Fin 2)} {R a : ℝ}
    (hR : 0 < R) (ha : 0 < a) {f : Momentum → ℂ}
    (hf : DifferentiableOn ℂ f (coordinateBox J R a)) (μ : Fin 2)
    (hvan : ∀ p ∈ coordinateBox J R a, p μ = 0 → f p = 0) :
    DifferentiableOn ℂ (coordinateSlope f μ) (coordinateBox J R a) := by
  intro p hp
  by_cases hp₀ : p μ = 0
  · have hd := coordinateSlope_differentiableAt_zero (coordinateBox_open J R a) hf μ hp hp₀
    exact hd.differentiableWithinAt
  · have hd : DifferentiableAt ℂ f p :=
      hf.differentiableAt ((coordinateBox_open J R a).mem_nhds hp)
    have hproj : Differentiable ℂ (fun q : Momentum => q μ) :=
      differentiable_pi.mp differentiable_id μ
    have hquot : DifferentiableAt ℂ (fun q => f q / q μ) p :=
      by
        convert hd.mul ((hproj p).inv hp₀) using 1
        ext q
        simp [div_eq_mul_inv]
    refine (hquot.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(coordinateBox_open J R a).mem_nhds hp,
      (continuous_apply μ).continuousAt.eventually_ne hp₀] with q hq hq₀
    have hi₀ : |(0 : ℂ).im| < a := by simpa using ha
    have hr₀ : |(0 : ℂ).re| < R := by simpa using hR
    have hz := hvan _ (update_mem_coordinateBox hq μ hi₀ hr₀) (by simp)
    exact (eq_div_iff hq₀).2 (by simpa [hz, mul_comm] using coordinateSlope_mul f μ q)

private lemma norm_coordinateSlope_le {J : Set (Fin 2)} {R a B r : ℝ}
    (hr : 0 < r) (hrR : r < R) (hra : r < a) {f : Momentum → ℂ}
    (hf : DifferentiableOn ℂ f (coordinateBox J R a)) (μ : Fin 2)
    (hb : ∀ p ∈ coordinateBox J R a, ‖f p‖ ≤ B)
    (hvan : ∀ p ∈ coordinateBox J R a, p μ = 0 → f p = 0)
    {p : Momentum} (hp : p ∈ coordinateBox J R a) :
    ‖coordinateSlope f μ p‖ ≤ B / r := by
  let u : ℂ → ℂ := fun w => f (Function.update p μ w)
  have hmem (w : ℂ) (hw : w ∈ closedBall 0 r) : Function.update p μ w ∈ coordinateBox J R a :=
    update_mem_coordinateBox hp μ
      (((Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.mp hw)).trans_lt hra)
      (((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.mp hw)).trans_lt hrR)
  have hu₀ : u 0 = 0 := hvan _ (hmem _ (mem_closedBall_self hr.le)) (by simp)
  by_cases hsmall : ‖p μ‖ < r
  · have hu : DifferentiableOn ℂ u (closedBall 0 r) :=
      hf.comp
        ((differentiable_update μ (differentiable_const p) differentiable_id).differentiableOn)
        (fun _ hw => hmem _ hw)
    have huv := (Complex.differentiableOn_dslope (closedBall_mem_nhds 0 hr)).2 hu
    have hd := huv.diffContOnCl_ball (by rfl)
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd _
      (subset_closure (mem_ball_zero_iff.mpr hsmall))
    intro w hw
    rw [frontier_ball (0 : ℂ) (ne_of_gt hr)] at hw
    have hw' := mem_sphere_zero_iff_norm.mp hw
    have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp (hw'.trans_ne hr.ne')
    simp only [dslope_of_ne _ hw₀, slope_def_module, smul_eq_mul,
      sub_zero, hu₀, norm_mul, norm_inv, hw']
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hb _ (hmem _ (sphere_subset_closedBall hw))) hr.le
  · have hpos : 0 < ‖p μ‖ := hr.trans_le (le_of_not_gt hsmall)
    have hprod := congrArg norm (coordinateSlope_mul f μ p)
    simp only [norm_mul, show f (Function.update p μ 0) = 0 from hu₀, sub_zero] at hprod
    calc ‖coordinateSlope f μ p‖ ≤ ‖f p‖ / ‖p μ‖ := by
          rw [le_div_iff₀ hpos, mul_comm, hprod]
      _ ≤ B / r := div_le_div₀ ((norm_nonneg _).trans (hb p hp)) (hb p hp) hr
          (le_of_not_gt hsmall)


private noncomputable def expSlope (z : ℂ) : ℂ :=
  dslope (fun w => Complex.exp (Complex.I * w)) 0 z

private lemma expSlope_zero : expSlope 0 = Complex.I := by
  rw [expSlope, dslope_same]
  have h := (Complex.hasDerivAt_exp (Complex.I * 0)).comp (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).const_mul Complex.I)
  simpa [Function.comp_def] using h.deriv

private lemma expSlope_mul (z : ℂ) : z * expSlope z = Complex.exp (Complex.I * z) - 1 := by
  simpa [expSlope, smul_eq_mul] using
    sub_smul_dslope (fun w => Complex.exp (Complex.I * w)) 0 z

private lemma differentiable_expSlope : Differentiable ℂ expSlope := by
  have h : DifferentiableOn ℂ expSlope univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).2 (by fun_prop)
  exact differentiableOn_univ.1 h

private lemma exp_argument_eq_int {z : ℂ} (hz : Complex.exp (Complex.I * z) = 1) :
    ∃ n : ℤ, z = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz
  refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
  rw [hn]
  ring

private lemma expSlope_ne_zero {z : ℂ} (hz : |z.re| ≤ 3 * Real.pi / 2) : expSlope z ≠ 0 := by
  intro h
  have hz₁ : Complex.exp (Complex.I * z) = 1 := sub_eq_zero.mp (by
    simpa [h] using (expSlope_mul z).symm)
  obtain ⟨n, hn⟩ := exp_argument_eq_int hz₁
  have he : z.re = (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_re] using congrArg Complex.re hn
  have hn₀ : n = 0 := by
    rw [he, abs_mul, abs_of_pos Real.two_pi_pos] at hz
    have habs : |(n : ℝ)| < 1 := by
      contrapose! hz
      nlinarith [mul_le_mul_of_nonneg_right hz Real.two_pi_pos.le, Real.pi_pos]
    have h₁ : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp habs).1
    have h₂ : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
    omega
  have hz₀ : z = 0 := by simp [hn, hn₀]
  simp [hz₀, expSlope_zero, Complex.I_ne_zero] at h

private lemma expSlope_uniform_lower {T : ℝ} (hT : 0 ≤ T) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, |z.re| ≤ 3 * Real.pi / 2 → |z.im| ≤ T → m ≤ ‖expSlope z‖ := by
  let L := 3 * Real.pi / 2
  let K : Set ℂ := closedBall 0 (L + T) ∩ {z | |z.re| ≤ L ∧ |z.im| ≤ T}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right
      ((isClosed_le Complex.continuous_re.abs continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmem (z : ℂ) (h₁ : |z.re| ≤ L) (h₂ : |z.im| ≤ T) : z ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h₁ h₂)),
      h₁, h₂⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨0, hmem 0 (by simpa) (by simpa)⟩
    differentiable_expSlope.continuous.norm.continuousOn
  exact ⟨‖expSlope z‖, norm_pos_iff.mpr (expSlope_ne_zero hz.2.1),
    fun w h₁ h₂ => hmin (hmem w h₁ h₂)⟩

private noncomputable def scaledQuotient (s : ℝ) (f : Momentum → ℂ) (μ : Fin 2) (p : Momentum) :
    ℂ := coordinateSlope f μ p / ((s : ℂ) * expSlope ((s : ℂ) * p μ))

private lemma scaledQuotient_spec (J : Set (Fin 2)) {R R' a a' : ℝ}
    (hR₀ : 0 < R') (hR : R' < R) (ha₀ : 0 < a') (ha : a' < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s B : ℝ), 0 < |s| → |s| * R' ≤ 3 * Real.pi / 2 → 0 ≤ B →
      ∀ (μ : Fin 2), μ ∈ J → ∀ (f : Momentum → ℂ),
        DifferentiableOn ℂ f (coordinateBox J R a) →
        (∀ p ∈ coordinateBox J R a, ‖f p‖ ≤ B) →
        (∀ p ∈ coordinateBox J R a, p μ = 0 → f p = 0) →
        DifferentiableOn ℂ (scaledQuotient s f μ) (coordinateBox J R' a') ∧
        (∀ p ∈ coordinateBox J R' a', ‖scaledQuotient s f μ p‖ ≤ C * B / |s|) ∧
        ∀ p ∈ coordinateBox J R' a',
          (Complex.exp (Complex.I * (s : ℂ) * p μ) - 1) * scaledQuotient s f μ p = f p := by
  let T := (3 * Real.pi / 2) / R' * a'
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨m, hm, hmle⟩ := expSlope_uniform_lower hT
  let r := min R a / 2
  have hmin : 0 < min R a := lt_min (hR₀.trans hR) (ha₀.trans ha)
  have hr : 0 < r := div_pos hmin two_pos
  have hrR : r < R := (div_lt_self hmin one_lt_two).trans_le (min_le_left _ _)
  have hra : r < a := (div_lt_self hmin one_lt_two).trans_le (min_le_right _ _)
  refine ⟨(r * m)⁻¹, by positivity, ?_⟩
  intro s B hs hscale hB μ hμ f hf hbd hvan
  have hsub : coordinateBox J R' a' ⊆ coordinateBox J R a := coordinateBox_mono hR.le ha.le
  have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hs)
  have hlow (p : Momentum) (hp : p ∈ coordinateBox J R' a') :
      m ≤ ‖expSlope ((s : ℂ) * p μ)‖ := by
    apply hmle
    · rw [Complex.re_ofReal_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hp.2 μ hμ).le hs.le).trans hscale
    · rw [Complex.im_ofReal_mul, abs_mul]
      exact mul_le_mul ((le_div_iff₀ hR₀).mpr hscale) (hp.1 μ).le (abs_nonneg _) (by positivity)
  have hne (p : Momentum) (hp : p ∈ coordinateBox J R' a') :
      (s : ℂ) * expSlope ((s : ℂ) * p μ) ≠ 0 :=
    mul_ne_zero hs₀ (norm_pos_iff.mp (hm.trans_le (hlow p hp)))
  have hproj : Differentiable ℂ (fun p : Momentum => p μ) :=
    differentiable_pi.mp differentiable_id μ
  have hden : Differentiable ℂ (fun p : Momentum => (s : ℂ) * expSlope ((s : ℂ) * p μ)) :=
    ((differentiable_expSlope.comp (hproj.const_mul _)).const_mul _)
  have hd := coordinateSlope_differentiableOn (hR₀.trans hR) (ha₀.trans ha) hf μ hvan
  refine ⟨?_, ?_, ?_⟩
  · have h := (hd.mono hsub).mul (hden.differentiableOn.inv hne)
    convert h using 1
    ext p
    simp [scaledQuotient, div_eq_mul_inv]
  · intro p hp
    rw [scaledQuotient, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hquot := div_le_div₀ (show 0 ≤ B / r by positivity)
      (norm_coordinateSlope_le hr hrR hra hf μ hbd hvan (hsub hp))
      (mul_pos hs hm) (mul_le_mul_of_nonneg_left (hlow p hp) hs.le)
    have heq : (B / r) / (|s| * m) = (r * m)⁻¹ * B / |s| := by field_simp
    exact hquot.trans_eq heq
  · intro p hp
    have h₀ := hvan _ (update_mem_coordinateBox (hsub hp) μ
      (w := (0 : ℂ)) (by simpa using ha₀.trans ha) (by simpa using hR₀.trans hR)) (by simp)
    rw [mul_assoc Complex.I, ← expSlope_mul, scaledQuotient]
    let e := expSlope ((s : ℂ) * p μ)
    let u := coordinateSlope f μ p
    change (s : ℂ) * p μ * e * (u / ((s : ℂ) * e)) = f p
    calc (s : ℂ) * p μ * e * (u / ((s : ℂ) * e))
        = p μ * (((s : ℂ) * e) * (u / ((s : ℂ) * e))) := by ring
      _ = p μ * u := by rw [mul_div_cancel₀ _ (hne p hp)]
      _ = f p := by simpa [u, h₀] using coordinateSlope_mul f μ p

private lemma coordinateBox_univ_eq (R a : ℝ) :
    coordinateBox univ R a = momentumBox R a := by
  ext p
  simp only [coordinateBox, momentumBox, momentumStrip, mem_ofPred_eq, mem_univ, true_implies]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

theorem LocalStripDivision.proof : LocalStripDivision.Stmt := by
  intro R a R' a' hR₀ hR ha₀ ha
  obtain ⟨C, hC, h⟩ := scaledQuotient_spec univ hR₀ hR ha₀ ha
  simp only [coordinateBox_univ_eq] at h
  refine ⟨C, hC, fun s B hs hscale hB μ f hf hbd hvan => ?_⟩
  have hscale' : |s| * R' ≤ 3 * Real.pi / 2 := by
    have hle := mul_le_mul_of_nonneg_left hR.le hs.le
    linarith [Real.pi_pos]
  exact ⟨scaledQuotient s f μ, h s B hs hscale' hB μ (mem_univ _) f hf hbd hvan⟩


private noncomputable def momentumShift (j : Fin 2) : Momentum :=
  Pi.single j (2 * (Real.pi : ℂ))

private lemma update_eq_momentumShift (p : Momentum) (j : Fin 2) :
    Function.update p j (p j + (2 * Real.pi : ℝ)) = p + momentumShift j := by
  ext k
  by_cases hk : k = j
  · subst k; simp [momentumShift]
  · simp [Function.update_of_ne hk, momentumShift, Pi.single_eq_of_ne hk]

private lemma momentumPeriodic_iff (f : Momentum → ℂ) :
    MomentumPeriodic f ↔ ∀ j, Function.Periodic f (momentumShift j) := by
  simp only [MomentumPeriodic, update_eq_momentumShift, Function.Periodic]

private noncomputable def forwardSymbol (μ : Fin 2) (p : Momentum) : ℂ :=
  Complex.exp (Complex.I * p μ) - 1

private lemma forwardSymbol_periodic (μ j : Fin 2) :
    Function.Periodic (forwardSymbol μ) (momentumShift j) := by
  intro p
  by_cases h : μ = j
  · subst j
    simp only [forwardSymbol, momentumShift, Pi.add_apply, Pi.single_eq_same, mul_add]
    rw [mul_comm Complex.I (2 * (Real.pi : ℂ)), Complex.exp_periodic]
  · simp [forwardSymbol, momentumShift, Pi.single_eq_of_ne h]

private noncomputable def periodicQuotient (μ : Fin 2) (f : Momentum → ℂ) (p : Momentum) : ℂ :=
  if forwardSymbol μ p = 0 then fderiv ℂ f p (Pi.single μ 1) / Complex.I
  else f p / forwardSymbol μ p

private lemma periodicQuotient_periodic {f : Momentum → ℂ} (hf : MomentumPeriodic f) (μ j : Fin 2) :
    Function.Periodic (periodicQuotient μ f) (momentumShift j) := by
  have h := (momentumPeriodic_iff f).mp hf j
  have hfun : (fun p => f (p + momentumShift j)) = f := funext h
  intro p
  have hd : fderiv ℂ f (p + momentumShift j) = fderiv ℂ f p := by
    rw [← fderiv_comp_add_right, hfun]
  simp only [periodicQuotient, forwardSymbol_periodic μ j p, h p, hd]

private noncomputable def centerShift (p : Momentum) : Momentum :=
  (-⌊((p 0).re + Real.pi) / (2 * Real.pi)⌋ : ℤ) • momentumShift 0 +
  (-⌊((p 1).re + Real.pi) / (2 * Real.pi)⌋ : ℤ) • momentumShift 1

private lemma centerShift_period {f : Momentum → ℂ}
    (hf : ∀ j, Function.Periodic f (momentumShift j)) (p : Momentum) :
    Function.Periodic f (centerShift p) :=
  ((hf 0).zsmul _).add_period ((hf 1).zsmul _)

private lemma centered_re_bound (x : ℝ) :
    |x - (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
  let y := (x + Real.pi) / (2 * Real.pi)
  have he : x - (⌊y⌋ : ℝ) * (2 * Real.pi) = (2 * Real.pi) * Int.fract y - Real.pi := by
    rw [Int.fract, mul_sub, mul_comm (2 * Real.pi) y]
    have hy : y * (2 * Real.pi) = x + Real.pi := div_mul_cancel₀ _ Real.two_pi_pos.ne'
    rw [hy]
    ring
  change |x - (⌊y⌋ : ℝ) * (2 * Real.pi)| ≤ Real.pi
  rw [he, abs_le]
  have h₁ := mul_nonneg Real.two_pi_pos.le (Int.fract_nonneg y)
  have h₂ := mul_lt_mul_of_pos_left (Int.fract_lt_one y) Real.two_pi_pos
  constructor <;> linarith

private lemma centerShift_mem {a : ℝ} {p : Momentum} (hp : p ∈ momentumStrip a) :
    p + centerShift p ∈ coordinateBox univ (3 * Real.pi / 2) a := by
  have hre (j : Fin 2) : (p + centerShift p) j =
      p j - (⌊((p j).re + Real.pi) / (2 * Real.pi)⌋ : ℤ) * (2 * (Real.pi : ℂ)) := by
    fin_cases j <;> simp [centerShift, momentumShift, sub_eq_add_neg, zsmul_eq_mul]
  constructor
  · intro j
    rw [hre]
    simpa [Complex.sub_im, Complex.mul_im] using hp j
  · intro j _
    rw [hre, Complex.sub_re, Complex.mul_re]
    simp only [Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, zero_mul, sub_zero]
    exact (centered_re_bound (p j).re).trans_lt (by linarith [Real.pi_pos])

theorem StripDivision.proof : StripDivision.Stmt := by
  intro a a' ha₀ ha
  have hR₀ : 0 < 3 * Real.pi / 2 := by positivity
  have hR : 3 * Real.pi / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
  obtain ⟨C, hC, h⟩ := scaledQuotient_spec univ hR₀ hR ha₀ ha
  refine ⟨C, hC, fun B hB μ f hf hz => ?_⟩
  let inner := coordinateBox univ (3 * Real.pi / 2) a'
  have hsub : inner ⊆ momentumStrip a := fun p hp j => (hp.1 j).trans ha
  obtain ⟨hd, hb, he⟩ := h 1 B (by norm_num) (by simp) hB μ (mem_univ _) f
    (hf.2.1.mono fun _ hp => hp.1) (fun p hp => hf.2.2 p hp.1) (fun p hp => hz p hp.1)
  let g := periodicQuotient μ f
  have hgp : ∀ j, Function.Periodic g (momentumShift j) :=
    periodicQuotient_periodic hf.1 μ
  have hlocal (p : Momentum) (hp : p ∈ inner) : g p = scaledQuotient 1 f μ p := by
    have hmul : forwardSymbol μ p * scaledQuotient 1 f μ p = f p := by
      simpa [forwardSymbol] using he p hp
    by_cases hp₀ : forwardSymbol μ p = 0
    · have hp' : p μ = 0 := by
        have hn := expSlope_ne_zero (hp.2 μ (mem_univ _)).le
        exact (mul_eq_zero.mp ((expSlope_mul (p μ)).trans hp₀)).resolve_right hn
      have hdf := hf.2.1.differentiableAt
        ((KernelDivision.isOpen_momentumStrip a).mem_nhds (hsub hp))
      simp [g, periodicQuotient, hp₀, scaledQuotient, coordinateSlope_at_zero hp' hdf,
        hp', expSlope_zero]
    · change periodicQuotient μ f p = _
      simp only [periodicQuotient, ite_eq_right hp₀]
      exact (div_eq_iff hp₀).mpr (by simpa [mul_comm] using hmul.symm)
  refine ⟨g, ⟨(momentumPeriodic_iff g).2 hgp, ?_, ?_⟩, ?_⟩
  · intro p hp
    let q := p + centerShift p
    have hq : q ∈ inner := centerShift_mem hp
    have hn := (coordinateBox_open univ (3 * Real.pi / 2) a').mem_nhds hq
    have hdq : DifferentiableAt ℂ g q :=
      (hd.differentiableAt hn).congr_of_eventuallyEq
        (eventuallyEq_of_mem hn (fun y hy => hlocal y hy))
    have hp' := (differentiableAt_comp_add_right (centerShift p)).mpr hdq
    have hfun : (fun y => g (y + centerShift p)) = g := funext (centerShift_period hgp p)
    rw [hfun] at hp'
    exact hp'.differentiableWithinAt
  · intro p hp
    have hq : p + centerShift p ∈ inner := centerShift_mem hp
    rw [← centerShift_period hgp p p, hlocal _ hq]
    simpa using hb _ hq
  · intro p hp
    have hf' := centerShift_period ((momentumPeriodic_iff f).mp hf.1) p p
    have hsym := centerShift_period (forwardSymbol_periodic μ) p p
    have hq : p + centerShift p ∈ inner := centerShift_mem hp
    change forwardSymbol μ p * g p = f p
    rw [← hsym, ← centerShift_period hgp p p, hlocal _ hq, ← hf']
    simpa [forwardSymbol] using he _ hq

end SigmaModel.Bg
