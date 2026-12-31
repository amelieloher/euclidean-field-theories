module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import SigmaModel.Defs.OperatorGraph
import Mathlib.Tactic.LinearCombination

/-!
# The unit graph resolvent

`SpectrumGraphResolvent` formalizes the graph projection for the closed gradient
at L219–L224.

-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg

open Spectrum

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem inner_resolvent (G : Submodule ℂ (WithLp 2 (E × F)))
    [G.HasOrthogonalProjection] (f g : E) :
    ⟪f, graphResolvent G g⟫_ℂ = ⟪inlL2 E F f, G.starProjection (inlL2 E F g)⟫_ℂ := by
  simp [graphResolvent, inlL2, WithLp.prod_inner_apply]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem resolvent_positive (G : Submodule ℂ (WithLp 2 (E × F)))
    [G.HasOrthogonalProjection] : (graphResolvent G).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  have hf : ⟪graphResolvent G f, f⟫_ℂ =
      ⟪G.starProjection (inlL2 E F f), G.starProjection (inlL2 E F f)⟫_ℂ := by
    rw [← inner_conj_symm, inner_resolvent, inner_conj_symm,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
  rw [hf, @inner_self_eq_norm_sq_to_K ℂ]
  exact ⟨by norm_cast, by norm_cast; positivity⟩

omit [CompleteSpace E] [CompleteSpace F] in
private theorem resolvent_norm (G : Submodule ℂ (WithLp 2 (E × F)))
    [G.HasOrthogonalProjection] : ‖graphResolvent G‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  calc
    ‖graphResolvent G f‖ ≤ ‖G.starProjection (inlL2 E F f)‖ := WithLp.norm_fst_le E _
    _ ≤ ‖inlL2 E F f‖ := Submodule.norm_starProjection_apply_le _ _
    _ = ‖f‖ := by simp [inlL2]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem projection_solves (G : Submodule ℂ (WithLp 2 (E × F)))
    [G.HasOrthogonalProjection] (f : E) :
    SolvesGraphForm G 1 f (G.starProjection (inlL2 E F f)) := by
  refine ⟨Submodule.starProjection_apply_mem _ _, fun g hg => ?_⟩
  have h := Submodule.inner_left_of_mem_orthogonal hg
    (G.sub_starProjection_mem_orthogonal (inlL2 E F f))
  rw [WithLp.prod_inner_apply] at h
  simp [inlL2, inner_sub_left, inner_neg_left] at h
  change ⟪(G.starProjection (WithLp.toLp 2 (f, 0))).fst, g.fst⟫_ℂ +
    (1 : ℂ) * ⟪(G.starProjection (WithLp.toLp 2 (f, 0))).snd, g.snd⟫_ℂ = ⟪f, g.fst⟫_ℂ
  linear_combination -h

omit [CompleteSpace E] [CompleteSpace F] in
/-- Two solutions of a positive-shift weak equation coincide. -/
theorem Spectrum.solvesGraphForm_unique {G : Submodule ℂ (WithLp 2 (E × F))}
    {s : ℝ} (hs : 0 < s) {f : E} {u v : WithLp 2 (E × F)}
    (hu : SolvesGraphForm G s f u) (hv : SolvesGraphForm G s f v) : u = v := by
  let w := u - v
  have hw : w ∈ G := G.sub_mem hu.1 hv.1
  have he : ⟪w.fst, w.fst⟫_ℂ + (s : ℂ) * ⟪w.snd, w.snd⟫_ℂ = 0 := by
    have hfst : w.fst = u.fst - v.fst := WithLp.sub_fst _ _
    have hsnd : w.snd = u.snd - v.snd := WithLp.sub_snd _ _
    calc
      _ = (⟪u.fst, w.fst⟫_ℂ - ⟪v.fst, w.fst⟫_ℂ) +
          (s : ℂ) * (⟪u.snd, w.snd⟫_ℂ - ⟪v.snd, w.snd⟫_ℂ) := by
        congr 1
        · rw [← inner_sub_left]
          exact congrArg (fun z => ⟪z, w.fst⟫_ℂ) hfst
        · rw [← inner_sub_left]
          exact congrArg (fun z => (s : ℂ) * ⟪z, w.snd⟫_ℂ) hsnd
      _ = 0 := by linear_combination hu.2 w hw - hv.2 w hw
  have hr : ‖w.fst‖ ^ 2 + s * ‖w.snd‖ ^ 2 = 0 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
    have hcast : ((‖w.fst‖ ^ 2 + s * ‖w.snd‖ ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast
      exact he
    exact Complex.ofReal_eq_zero.mp hcast
  have hf : ‖w.fst‖ = 0 := by
    have : ‖w.fst‖ ^ 2 = 0 := by nlinarith [mul_nonneg hs.le (sq_nonneg ‖w.snd‖)]
    exact (sq_eq_zero_iff.mp this)
  have hg : ‖w.snd‖ = 0 := by
    rw [hf, zero_pow (by decide), zero_add, mul_eq_zero] at hr
    exact sq_eq_zero_iff.mp (hr.resolve_left hs.ne')
  apply sub_eq_zero.mp
  change w = 0
  apply WithLp.ofLp_injective
  exact Prod.ext (norm_eq_zero.mp hf) (norm_eq_zero.mp hg)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem resolvent_injective (G : Submodule ℂ (WithLp 2 (E × F)))
    [G.HasOrthogonalProjection] (hG : IsClosedGraph G) :
    Function.Injective (graphResolvent G) := by
  suffices h : ∀ f, graphResolvent G f = 0 → f = 0 by
    intro f g hfg
    exact sub_eq_zero.mp (h (f - g) (by rw [map_sub, hfg, sub_self]))
  intro f hf
  set u := G.starProjection (inlL2 E F f)
  have hu := projection_solves G f
  change u.fst = 0 at hf
  have hmem : WithLp.toLp 2 ((0 : E), u.snd) ∈ G := by
    rw [← hf]
    exact hu.1
  have hs := hG.single_valued u.snd hmem
  have hzero (g : E) (hg : g ∈ {x : E | ∃ d : F, WithLp.toLp 2 (x, d) ∈ G}) :
      ⟪f, g⟫_ℂ = 0 := by
    obtain ⟨d, hd⟩ := hg
    have he : ⟪u.fst, g⟫_ℂ + ((1 : ℝ) : ℂ) * ⟪u.snd, d⟫_ℂ = ⟪f, g⟫_ℂ :=
      hu.2 (WithLp.toLp 2 (g, d)) hd
    simpa [hf, hs] using he.symm
  have hclosed : IsClosed {g : E | ⟪f, g⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hself := closure_minimal hzero hclosed (hG.dense_domain f)
  exact inner_self_eq_zero.mp hself

/-- The positive injective contraction given by the unit form resolvent (L219–L224). -/
theorem SpectrumGraphResolvent.proof : SpectrumGraphResolvent.Stmt := by
  intro E _ _ _ F _ _ _ G hG
  let : CompleteSpace G := hG.closed.completeSpace_coe
  refine ⟨graphResolvent G, resolvent_positive G, resolvent_norm G,
    resolvent_injective G hG, fun f => ?_⟩
  refine ⟨G.starProjection (inlL2 E F f), ⟨projection_solves G f, rfl⟩, ?_⟩
  intro u hu
  exact solvesGraphForm_unique zero_lt_one hu.1 (projection_solves G f)

end SigmaModel.Bg

