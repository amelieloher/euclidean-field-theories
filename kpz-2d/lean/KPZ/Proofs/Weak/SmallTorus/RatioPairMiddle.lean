module

public import KPZ.Proofs.Sec08.RemovalRatio.PairDoubling
public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Sec08.RemovalRatio.Kernels
import KPZ.Proofs.Sec08.RemovalRatio.BridgeBounds
import KPZ.Proofs.Sec08.RemovalRatio.Midpoint
import KPZ.Proofs.Sec08.RemovalRatio.MidpointPair
import KPZ.Proofs.Sec08.RemovalRatio.Segment
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Weak.SmallTorus.RatioKernels
import KPZ.Proofs.Weak.SmallTorus.RatioPairDoubling

/-!
# The second moment at the middle interval

Copy of `lean/KPZ/Proofs/Sec08/RemovalRatio/PairMiddle.lean` (original paper)
for tori of side `1 ≤ l` in place of `8 ≤ l`, in the namespace `KPZ.Removal.SmallTorus` under the
same names, for paper 1, Lemma A.5 (`l.removal`). The
hypothesis on `l` enters only through `KPZ.Weak.TwoPaths.Stmt` (paper 1, Lemma A.4 for `1 ≤ l`,
`0 < t ≤ 1`), applied at times `r ≤ 1` (original paper: `r ≤ 4`, with `Moments.partKernel.Stmt`).

The deterministic bound in Step 4 of the proof of Lemma 8.5, before integrating the
outer positions of the two paths.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Removal.SmallTorus

private theorem midpoint_pair_variance {h : ℝ} (hh : 0 < h) (q : Option Plane) :
    2 * h / (2 + h) ≤ 2 * midpointVariance h q ∧ 2 * midpointVariance h q ≤ h := by
  have hp : 0 < 2 + h := by positivity
  cases q with
  | none =>
    simp only [midpointVariance, Option.isSome_none, Bool.false_eq_true, ite_false]
    constructor
    · apply (div_le_iff₀ hp).2
      nlinarith
    · linarith
  | some q =>
    simp only [midpointVariance, Option.isSome_some, ite_true]
    constructor
    · rw [mul_div_assoc]
    · rw [← mul_div_assoc]
      exact (div_le_iff₀ hp).2 (by nlinarith)

private theorem measurable_sub_path : Measurable (fun p : Path × Path => p.1 - p.2) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    ((ContinuousMap.measurable_eval u).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval u).comp measurable_snd)

private theorem interaction_clamp (w : Plane → ℝ) {a b : ℝ}
    (hab : a ≤ b) (X Y : Path) :
    interaction w a b (Path.clamp a b X - Path.clamp a b Y) = interaction w a b (X - Y) := by
  unfold interaction
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact congrArg w (congrArg₂ (· - ·)
    (Foundations.FeynmanKac.clamp_apply_of_mem X ht.1 ht.2)
    (Foundations.FeynmanKac.clamp_apply_of_mem Y ht.1 ht.2))

/-- The expected pair interaction over the middle half, with both endpoints
held fixed, is bounded by the two endpoint profiles. -/
public theorem ratio_middle_pair_test (hK : KPZ.Weak.TwoPaths.Stmt) (η : Mollifier)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d v : ℝ}, Window C₀ d v → ∀ {l : ℝ≥0∞},
      1 ≤ l → ENNReal.ofReal d ≤ l →
      ∀ {s h : ℝ}, 0 < h → h ≤ 1 → ∀ q : Option Plane, ∀ x x' y y' : Plane,
      (∫⁻ p : Path × Path, (midpointInsertion q (s + h) p.1 * midpointInsertion q (s + h) p.2) *
        (interaction (periodize l (pairPotential η d v)) s (s + h) (p.1 - p.2) *
         interaction (periodize l (pairPotential η d v)) (s + h) (s + 2 * h) (p.1 - p.2))
        ∂((bridge s (s + 2 * h) x y).prod (bridge s (s + 2 * h) x' y'))) ≤
      (midpointNormalizer h q x y * midpointNormalizer h q x' y') *
        ENNReal.ofReal (C * logProfile d l h (x - x') * logProfile d l h (y - y')) := by
  obtain ⟨C, hC, hKprod⟩ := ratio_kernel_product hK η C₀ hC₀
  refine ⟨12 * Real.pi * C, by positivity, ?_⟩
  intro d v hw l hl hdl s h hh hh1 q x x' y y'
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  let w := periodize l (pairPotential η d v)
  have hwM : Measurable w := (ratio_pairPotential_bounds η hw.d_pos hw.v_pos.le hl0 hdl).1.measurable
  let T (a b : ℝ) (p : Path × Path) := interaction w a b (p.1 - p.2)
  have hT (a b : ℝ) : Measurable (T a b) := (measurable_interaction hwM a b).comp measurable_sub_path
  have hleft (p : Path × Path) :
      T s (s + h) (Path.clamp s (s + h) p.1, Path.clamp s (s + h) p.2) = T s (s + h) p :=
    interaction_clamp w (by linarith) p.1 p.2
  have hright (p : Path × Path) :
      T (s + h) (s + 2 * h) (Path.clamp (s + h) (s + 2 * h) p.1,
        Path.clamp (s + h) (s + 2 * h) p.2) = T (s + h) (s + 2 * h) p :=
    interaction_clamp w (by linarith) p.1 p.2
  have he := ratio_midpoint_pair (s := s) hh q x x' y y' (hT s (s + h)) (hT (s + h) (s + 2 * h))
  let μ := (bridge s (s + 2 * h) x y).prod (bridge s (s + 2 * h) x' y')
  let W (p : Path × Path) := midpointInsertion q (s + h) p.1 * midpointInsertion q (s + h) p.2
  let E (p : Path × Path) :=
    T s (s + h) (Path.clamp s (s + h) p.1, Path.clamp s (s + h) p.2) *
    T (s + h) (s + 2 * h) (Path.clamp (s + h) (s + 2 * h) p.1, Path.clamp (s + h) (s + 2 * h) p.2)
  have heq : (∫⁻ p, W p * (T s (s + h) p * T (s + h) (s + 2 * h) p) ∂μ) =
      ∫⁻ p, W p * E p ∂μ := by
    refine lintegral_congr fun p => ?_
    exact congrArg (W p * ·) (congrArg₂ (· * ·) (hleft p).symm (hright p).symm)
  change (∫⁻ p, W p * (T s (s + h) p * T (s + h) (s + 2 * h) p) ∂μ) ≤ _
  rw [heq]
  change (∫⁻ p, W p * E p ∂μ) = _ at he
  rw [he]
  apply mul_le_mul_right
  let a := midpointMean h q x y - midpointMean h q x' y'
  let z := x - x'
  let z' := y - y'
  let α := h⁻¹ • (a - z)
  let α' := h⁻¹ • (a - z')
  let p (u : Plane) := ENNReal.ofReal (heatKernel (2 * h) (u - a))
  let k := relativeKernel η d v l α h z
  let k' := relativeKernel η d v l α' h z'
  let f (u : Plane) := (k u * k' u) / (p u ^ 2)
  have hp (u : Plane) : p u ≠ 0 ∧ p u ≠ ⊤ := by
    refine ⟨ENNReal.ofReal_ne_zero_iff.mpr ?_, ENNReal.ofReal_ne_top⟩
    unfold heatKernel
    positivity
  have hk (α z : Plane) : Measurable (relativeKernel η d v l α h z) := by
    let e (u : Plane) : Plane × Plane × Plane := (α, z, u)
    have he : Measurable e := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hh := (ratio_measurable_relativeKernel (r := h) (v := v) η hw.d_pos hl0).comp he
    simpa only [e, Function.comp_def] using hh
  have hpM : Measurable p := ENNReal.measurable_ofReal.comp
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk (measurable_id.sub_const _)))
  have hf : Measurable f := ((hk α z).mul (hk α' z')).div (hpM.pow_const 2)
  have hshift (X X' Y Y' : Plane) :
      (∫⁻ p, T s (s + h) p ∂((bridge s (s + h) X Y).prod (bridge s (s + h) X' Y'))) =
        ∫⁻ p : Path × Path, interaction w 0 h (p.1 - p.2)
          ∂((bridge 0 h X Y).prod (bridge 0 h X' Y')) := by
    have H := ratio_interaction_translate hwM s (s + h) h X X' Y Y'
      (F := 1) measurable_const
    have hs : s + h - s = h := by ring
    simpa only [Pi.one_apply, mul_one, hs, T] using H
  have hrev (X X' Y Y' : Plane) :
      (∫⁻ p, T (s + h) (s + 2 * h) p ∂((bridge (s + h) (s + 2 * h) X Y).prod
        (bridge (s + h) (s + 2 * h) X' Y'))) =
        ∫⁻ p : Path × Path, interaction w 0 h (p.1 - p.2)
          ∂((bridge 0 h Y X).prod (bridge 0 h Y' X')) := by
    have H := ratio_interaction_reverse hwM (by linarith : s + h < s + 2 * h) h X X' Y Y'
      (F := 1) measurable_const
    have hs : s + 2 * h - (s + h) = h := by ring
    have hs' : s + 2 * h - h = s + h := by ring
    simpa only [Pi.one_apply, mul_one, hs, hs', T] using H
  simp_rw [hshift, hrev]
  have hfactor (u u' : Plane) :
      (∫⁻ p : Path × Path, interaction w 0 h (p.1 - p.2) ∂((bridge 0 h x u).prod (bridge 0 h x' u'))) *
      (∫⁻ p : Path × Path, interaction w 0 h (p.1 - p.2) ∂((bridge 0 h y u).prod (bridge 0 h y' u'))) =
      f (u - u') := by
    have ha (z : Plane) : (u - u') - z - h • (h⁻¹ • (a - z)) = u - u' - a := by
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel
    have h₁ := ratio_relative_full η d v l hwM hh x x' u u' α
    have h₂ := ratio_relative_full η d v l hwM hh y y' u u' α'
    change ENNReal.ofReal (heatKernel (2 * h) (u - u' - z - h • α)) * _ = k (u - u') at h₁
    change ENNReal.ofReal (heatKernel (2 * h) (u - u' - z' - h • α')) * _ = k' (u - u') at h₂
    dsimp only [α, α'] at h₁ h₂
    rw [ha] at h₁ h₂
    change p (u - u') * _ = _ at h₁ h₂
    unfold f
    rw [← h₁, ← h₂, mul_mul_mul_comm, ← pow_two, mul_comm (p _ ^ 2),
      ENNReal.mul_div_cancel_right (pow_ne_zero _ (hp _).1) (ENNReal.pow_ne_top (hp _).2)]
  simp_rw [hfactor]
  let b := midpointVariance h q
  have hb : 0 < b := midpointVariance_pos hh q
  have hdens (a : Plane) : Measurable (fun u => ENNReal.ofReal (heatKernel b (u - a))) :=
    ENNReal.measurable_ofReal.comp (resolvent_measurable_heatKernel.comp
      (measurable_const.prodMk (measurable_id.sub_const _)))
  let _ := midpointMeasure_probability hh q x' y'
  have hM : Measurable (fun u => ∫⁻ u', f (u - u') ∂midpointMeasure h q x' y') :=
    (hf.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  rw [midpointMeasure, lintegral_withDensity_eq_lintegral_mul _ (hdens _) hM]
  have hinner (u : Plane) : (∫⁻ u', f (u - u') ∂midpointMeasure h q x' y') =
      ∫⁻ u', ENNReal.ofReal (heatKernel b (u' - midpointMean h q x' y')) * f (u - u') :=
    lintegral_withDensity_eq_lintegral_mul _ (hdens _) (hf.comp (measurable_const.sub measurable_id))
  simp_rw [hinner]
  have hfun (u : Plane) :
      Measurable (fun u' => ENNReal.ofReal (heatKernel b (u' - midpointMean h q x' y')) * f (u - u')) :=
    (hdens _).mul (hf.comp (measurable_const.sub measurable_id))
  have hmove (u : Plane) : ENNReal.ofReal (heatKernel b (u - midpointMean h q x y)) *
      (∫⁻ u', ENNReal.ofReal (heatKernel b (u' - midpointMean h q x' y')) * f (u - u')) =
      ∫⁻ u', ENNReal.ofReal (heatKernel b (u - midpointMean h q x y)) *
        ENNReal.ofReal (heatKernel b (u' - midpointMean h q x' y')) * f (u - u') := by
    rw [← lintegral_const_mul _ (hfun u)]
    exact lintegral_congr fun _ => (mul_assoc _ _ _).symm
  simp_rw [Pi.mul_apply, hmove]
  rw [ratio_midpoint_difference hb _ _ hf]
  have hs := midpoint_pair_variance hh q
  have hdom (u : Plane) : ENNReal.ofReal (heatKernel (2 * b) (u - a)) * f u ≤
      ENNReal.ofReal (12 * Real.pi * h) * (k u * k' u) := by
    have H := ENNReal.ofReal_le_ofReal (ratio_midpoint_density_le hh hh1 hs.1 hs.2 (u - a))
    have hhC : 0 ≤ 12 * Real.pi * h := by positivity
    rw [ENNReal.ofReal_mul hhC, ENNReal.ofReal_pow
      (resolvent_heatKernel_nonneg (by positivity) (u - a))] at H
    refine (mul_le_mul_left H _).trans_eq ?_
    change ENNReal.ofReal (12 * Real.pi * h) * p u ^ 2 * f u = _
    simp only [f]
    rw [mul_assoc, mul_comm (p u ^ 2), ENNReal.div_mul_cancel
      (pow_ne_zero _ (hp u).1) (ENNReal.pow_ne_top (hp u).2)]
  refine (lintegral_mono hdom).trans ?_
  rw [lintegral_const_mul _ (show Measurable (fun u => k u * k' u) from (hk α z).mul (hk α' z')),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 12 * Real.pi)]
  rw [mul_assoc]
  refine (mul_le_mul_right (hKprod hw hl hdl hh (hh1.trans (by norm_num)) α α' z z') _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 12 * Real.pi)]
  congr 1
  ring

end KPZ.Removal.SmallTorus
