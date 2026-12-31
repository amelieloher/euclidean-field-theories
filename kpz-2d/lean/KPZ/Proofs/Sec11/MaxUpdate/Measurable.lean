module

public import KPZ.Statements.Sec11.AssemblySupport
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Measurable normalisation of an attained spatial max update -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Foundations

/-- A continuous sublinear profile obeys the affine increment envelope at every slope error. -/
public theorem sublinear_affine_bound (f : Height) (hf : IsSublinear f)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x - f 0| ≤ C + ε * ‖x‖ := by
  have hsmall := (tendsto_order.1 hf).2 ε hε
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.1 hsmall
  obtain ⟨C, hC⟩ := (hK.image f.continuous.abs).bddAbove
  refine ⟨max C 0 + |f 0|, by positivity, fun x => ?_⟩
  by_cases hx₀ : x = 0
  · subst x
    simp
    positivity
  have hbound : |f x| ≤ max C 0 + ε * ‖x‖ := by
    by_cases hx : x ∈ K
    · have hfx : |f x| ≤ C := hC (mem_image_of_mem _ hx)
      linarith [le_max_left C 0, mul_nonneg hε.le (norm_nonneg x)]
    · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
      have hfx := (div_lt_iff₀ hnorm).1 (hsub hx)
      linarith [le_max_right C 0]
  have htriangle := abs_sub (f x) (f 0)
  linarith

private theorem maxUpdate_uniform_confinement
    (K : KernelSlice) (f : Height) (hf : IsSublinear f)
    (hK : ∃ C : ℝ, ∀ x y : Plane, K (x, y) ≤ C * (1 + ‖x‖ + ‖y‖) - ‖x - y‖ ^ 2 / 2)
    (y₀ : Plane) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ Metric.closedBall y₀ 1,
      ∃ x ∈ Metric.closedBall (0 : Plane) R,
        IsAttainedMax (fun w => f w + K (w, y)) (f x + K (x, y)) := by
  obtain ⟨C, hC⟩ := hK
  obtain ⟨F, hF, hfbound⟩ := sublinear_affine_bound f hf 1 zero_lt_one
  let D := ‖y₀‖ + 1
  let A := F + f 0 + max C 0 * (1 + D) + D ^ 2 / 2
  let B := max C 0 + 1
  let J := Metric.closedBall y₀ 1
  have hcJ : IsCompact J := isCompact_closedBall _ _
  have hφ : Continuous (fun z : Plane × Plane => f z.1 + K z) :=
    (f.continuous.comp continuous_fst).add K.continuous
  obtain ⟨m, hm⟩ := hcJ.bddBelow_image
    (f := fun y => f 0 + K (0, y)) (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn
  let R := max (8 * B) (max 1 (8 * (|A| + |m| + 1)))
  have hR : 0 ≤ R :=
    zero_le_one.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨R, hR, fun y hy => ?_⟩
  have hyD : ‖y‖ ≤ D := by
    have hdist : ‖y - y₀‖ ≤ 1 := hy
    calc
      ‖y‖ = ‖(y - y₀) + y₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_add_le _ _
      _ ≤ D := by linarith
  have htail (w : Plane) (hw : R < ‖w‖) : f w + K (w, y) ≤ m := by
    have hfw : f w ≤ F + f 0 + ‖w‖ := by
      have h := (le_abs_self (f w - f 0)).trans (hfbound w)
      linarith
    have hsq : ‖w‖ ^ 2 ≤ 2 * ‖w - y‖ ^ 2 + 2 * D ^ 2 := by
      have hnorm : ‖w‖ ≤ ‖w - y‖ + D := by
        calc
          ‖w‖ = ‖(w - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_right hyD _
      have h := (sq_le_sq₀ (norm_nonneg w) (by dsimp [D]; positivity)).2 hnorm
      nlinarith [sq_nonneg (‖w - y‖ - D)]
    have hk : K (w, y) ≤ max C 0 * (1 + ‖w‖ + D) - ‖w - y‖ ^ 2 / 2 := by
      refine (hC w y).trans ?_
      gcongr
      exact le_max_left _ _
    have h1 : 1 ≤ ‖w‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hw.le
    have hB : 8 * B ≤ ‖w‖ := (le_max_left _ _).trans hw.le
    have hA : 8 * (|A| + |m| + 1) ≤ ‖w‖ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hw.le
    have he : f w + K (w, y) ≤ A + B * ‖w‖ - ‖w‖ ^ 2 / 4 := by
      dsimp [A, B]
      linarith
    have hBmul := mul_nonneg (sub_nonneg.mpr hB) (norm_nonneg w)
    have h1mul := mul_nonneg (sub_nonneg.mpr h1) (norm_nonneg w)
    exact he.trans (by nlinarith [le_abs_self A, neg_le_abs m])
  have h0 : (0 : Plane) ∈ Metric.closedBall (0 : Plane) R := Metric.mem_closedBall_self hR
  obtain ⟨x, hx, hxmax⟩ := (isCompact_closedBall (0 : Plane) R).exists_isMaxOn
    ⟨0, h0⟩ (hφ.comp (continuous_id.prodMk continuous_const)).continuousOn
  refine ⟨x, hx, fun w => ?_, x, rfl⟩
  by_cases hw : w ∈ Metric.closedBall (0 : Plane) R
  · exact hxmax hw
  · have hrw : R < ‖w‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hw
    exact (htail w hrw).trans ((hm (mem_image_of_mem _ hy)).trans (hxmax h0))

private theorem exists_continuous_centered_update
    (K : KernelSlice) (f : Height) (hf : IsSublinear f)
    (hK : ∃ C : ℝ, ∀ x y : Plane, K (x, y) ≤ C * (1 + ‖x‖ + ‖y‖) - ‖x - y‖ ^ 2 / 2) :
    ∃ g : Height, IsCenteredMaxUpdate K f g := by
  let φ := fun z : Plane × Plane => f z.1 + K z
  let F := fun y : Plane => ⨆ x : Plane, φ (x, y)
  have hcφ : Continuous φ := (f.continuous.comp continuous_fst).add K.continuous
  have hm (y : Plane) : IsAttainedMax (fun x => φ (x, y)) (F y) := by
    obtain ⟨R, _, hR⟩ := maxUpdate_uniform_confinement K f hf hK y
    obtain ⟨x, _, hmax⟩ := hR y (Metric.mem_closedBall_self zero_le_one)
    have hle : BddAbove (range (fun w => φ (w, y))) := ⟨φ (x, y), by
      rintro _ ⟨w, rfl⟩
      exact hmax.1 w⟩
    have hEq : F y = φ (x, y) :=
      le_antisymm (ciSup_le hmax.1) (le_ciSup hle x)
    exact hEq.symm ▸ hmax
  have hcF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun y₀ => Metric.continuousAt_iff.2 ?_
    intro ε hε
    obtain ⟨R, _, hR⟩ := maxUpdate_uniform_confinement K f hf hK y₀
    let B := Metric.closedBall (0 : Plane) R
    let J := Metric.closedBall y₀ 1
    have hcompact : IsCompact (B ×ˢ J) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨δ, hδ, hδclose⟩ := Metric.uniformContinuousOn_iff.1
      (hcompact.uniformContinuousOn_of_continuous hcφ.continuousOn) ε hε
    refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun y hy => ?_⟩
    have hyJ : y ∈ J := (hy.trans_le (min_le_left _ _)).le
    have hy₀J : y₀ ∈ J := Metric.mem_closedBall_self zero_le_one
    have hclose (w : Plane) (hw : w ∈ B) :
        |φ (w, y) - φ (w, y₀)| < ε := by
      have hd : dist (w, y) (w, y₀) < δ := by
        rw [dist_prod_same_left]
        exact hy.trans_le (min_le_right _ _)
      simpa only [Real.dist_eq] using hδclose (w, y) ⟨hw, hyJ⟩ (w, y₀) ⟨hw, hy₀J⟩ hd
    obtain ⟨x, hx, hxmax⟩ := hR y hyJ
    obtain ⟨x₀, hx₀, hx₀max⟩ := hR y₀ hy₀J
    have hxF := (hm y).1 x
    have hxF' : F y ≤ φ (x, y) := ciSup_le hxmax.1
    have hx₀F := (hm y₀).1 x₀
    have hx₀F' : F y₀ ≤ φ (x₀, y₀) := ciSup_le hx₀max.1
    have h₁ := (abs_lt.1 (hclose x hx)).2
    have h₂ := (abs_lt.1 (hclose x₀ hx₀)).1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hm y).1 x₀, (hm y₀).1 x]
  refine ⟨⟨fun y => F y - F 0, hcF.sub continuous_const⟩, by simp, F 0, fun y => ?_⟩
  simpa only [ContinuousMap.coe_mk, sub_add_cancel] using hm y

/-- A normalized max update has a measurable version on the locus of a sublinear input
and a linear-minus-quadratic kernel upper bound. The measurable map reconstructs its
continuous profile from a dense countable set of maximisation values. -/
public theorem measurableCenteredMaxUpdate : MeasurableCenteredMaxUpdate.Stmt := by
  let seq := TopologicalSpace.denseSeq Plane
  have hd := TopologicalSpace.denseRange_denseSeq Plane
  let ev := fun (f : Height) (n : ℕ) => f (seq n)
  have hev : Measurable ev := measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _
  have hevi : Function.Injective ev := by
    intro f g h
    apply ContinuousMap.ext
    apply congrFun (f.continuous.ext_on hd g.continuous ?_)
    rintro x ⟨n, rfl⟩
    exact congrFun h n
  let em := hev.measurableEmbedding hevi
  let supValue := fun (z : KernelSlice × Height) y =>
    (⨆ i : ℕ, (((z.2 (seq i) + z.1 (seq i, y)) : ℝ) : EReal)).toReal
  let reads := fun z n => supValue z (seq n) - supValue z 0
  have hmSup (y : Plane) : Measurable (fun z => supValue z y) := by
    apply measurable_ereal_toReal.comp
    exact Measurable.iSup fun i => measurable_coe_real_ereal.comp
      (((ContinuousMap.measurable_eval (seq i)).comp measurable_snd).add
        ((ContinuousMap.measurable_eval (seq i, y)).comp measurable_fst))
  have hmReads : Measurable reads :=
    measurable_pi_iff.2 fun _ => (hmSup _).sub (hmSup 0)
  refine ⟨em.invFun ∘ reads, em.measurable_invFun.comp hmReads, ?_⟩
  intro K f hf hK
  obtain ⟨g, hg₀, a, hgmax⟩ := exists_continuous_centered_update K f hf hK
  have hvn (y : Plane) : supValue (K, f) y = g y + a := by
    let V := fun x : Plane => ((f x + K (x, y) : ℝ) : EReal)
    have hV : Continuous V :=
      continuous_coe_real_ereal.comp
        (f.continuous.add (K.continuous.comp (continuous_id.prodMk continuous_const)))
    have hmax := hgmax y
    have h₁ : (⨆ n, V (seq n)) ≤ ((g y + a : ℝ) : EReal) :=
      iSup_le fun n => EReal.coe_le_coe_iff.2 (hmax.1 (seq n))
    obtain ⟨x, hx⟩ := hmax.2
    have hc : IsClosed {w : Plane | V w ≤ ⨆ n, V (seq n)} := isClosed_le hV continuous_const
    have hs : range seq ⊆ {w : Plane | V w ≤ ⨆ n, V (seq n)} := by
      rintro _ ⟨n, rfl⟩
      exact le_iSup (fun i => V (seq i)) n
    have hh := closure_minimal hs hc (hd x)
    change V x ≤ _ at hh
    rw [show V x = ((g y + a : ℝ) : EReal) from congrArg (fun r : ℝ => (r : EReal)) hx]
      at hh
    simpa only [supValue, V, EReal.toReal_coe] using congrArg EReal.toReal (le_antisymm h₁ hh)
  have he : reads (K, f) = ev g := by
    funext n
    change supValue (K, f) (seq n) - supValue (K, f) 0 = g (seq n)
    rw [hvn, hvn 0, hg₀, zero_add, add_sub_cancel_right]
  change IsCenteredMaxUpdate K f (em.invFun (reads (K, f)))
  rw [he, em.leftInverse_invFun g]
  exact ⟨hg₀, a, hgmax⟩

end KPZ.Foundations
