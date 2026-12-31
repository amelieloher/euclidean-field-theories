module

public import SigmaModel.Statements.FormCalc.Operators
public import SigmaModel.Proofs.Bg.Oper.Wave.Graph
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# `FormCalc.WaveUnique.Stmt`

The self-adjoint block graph at L7402–L7407 determines the first-order wave group.
-/

public section

open scoped InnerProductSpace

namespace SigmaModel.FormCalc

open Bg

private theorem block_derivative
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {G : Submodule ℂ (WithLp 2 (E × F))}
    {K : Submodule ℂ (WithLp 2 (WithLp 2 (E × F) × WithLp 2 (E × F)))}
    (hK : ∀ f z : E, ∀ a d : F,
      WithLp.toLp 2 (WithLp.toLp 2 (f, a), WithLp.toLp 2 (z, d)) ∈ K ↔
        WithLp.toLp 2 (f, d) ∈ G ∧ GraphAdjoint G a z)
    {W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)} (hW : IsWaveGroup G W) :
    ∀ x y, WithLp.toLp 2 (x, y) ∈ K → ∀ t,
      HasDerivAt (fun s => W s x) (Complex.I • W t y) t := by
  intro x y hxy
  obtain ⟨hd, ha⟩ := (hK x.fst y.fst x.snd y.snd).mp hxy
  exact hW.deriv x.fst y.fst x.snd y.snd hd ha

/-- Differentiating the invariant pairing gives the adjoint relation for the evolved pair. -/
private theorem preserves_graph
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
    {K : Submodule ℂ (WithLp 2 (V × V))}
    (hself : ∀ x y, WithLp.toLp 2 (x, y) ∈ K ↔ GraphAdjoint K x y)
    {W : ℝ → V →L[ℂ] V} (hzero : W 0 = 1)
    (hadd : ∀ s t, W (s + t) = W s * W t) (hiso : ∀ t, Isometry (W t))
    (hderiv : ∀ x y, WithLp.toLp 2 (x, y) ∈ K → ∀ t,
      HasDerivAt (fun s => W s x) (Complex.I • W t y) t)
    {x y : V} (hxy : WithLp.toLp 2 (x, y) ∈ K) (t : ℝ) :
    WithLp.toLp 2 (W t x, W t y) ∈ K := by
  apply (hself _ _).mpr
  intro p hp
  have hpair : (fun s : ℝ => ⟪W (s + t) x, W s p.fst⟫_ℂ) =
      fun _ => ⟪W t x, p.fst⟫_ℂ := by
    funext s
    rw [hadd s t, mul_apply_eq_comp]
    let U : V →ₗᵢ[ℂ] V := ⟨(W s).toLinearMap, fun v => by
      change ‖W s v‖ = ‖v‖
      simpa only [map_zero, dist_zero_right] using (hiso s).dist_eq v 0⟩
    exact U.inner_map_map (W t x) p.fst
  have hshift := HasDerivAt.comp_add_const 0 t (hderiv x y hxy (0 + t))
  have h := hshift.inner ℂ (hderiv p.fst p.snd hp 0)
  rw [hpair] at h
  have he := h.unique (hasDerivAt_const 0 ⟪W t x, p.fst⟫_ℂ)
  simp only [zero_add, hzero, one_apply_eq_self, inner_smul_right, inner_smul_left,
    Complex.conj_I, neg_mul, ← sub_eq_add_neg, ← mul_sub] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)).symm

/-- A differentiable solution on the block graph with zero initial data has zero energy. -/
private theorem zero_of_graph_flow
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
    {K : Submodule ℂ (WithLp 2 (V × V))}
    (hsym : ∀ x y, WithLp.toLp 2 (x, y) ∈ K → GraphAdjoint K x y)
    {u v : ℝ → V} (hzero : u 0 = 0)
    (hderiv : ∀ t, HasDerivAt u (Complex.I • v t) t)
    (hgraph : ∀ t, WithLp.toLp 2 (u t, v t) ∈ K) (t : ℝ) : u t = 0 := by
  have henergy (s : ℝ) : HasDerivAt (fun r => ⟪u r, u r⟫_ℂ) 0 s := by
    have heq : ⟪v s, u s⟫_ℂ = ⟪u s, v s⟫_ℂ :=
      hsym _ _ (hgraph s) _ (hgraph s)
    simpa only [inner_smul_right, inner_smul_left, Complex.conj_I, neg_mul, heq, add_neg_cancel]
      using (hderiv s).inner ℂ (hderiv s)
  have he := is_const_of_deriv_eq_zero (fun s => (henergy s).differentiableAt)
    (fun s => (henergy s).deriv) t 0
  exact inner_self_eq_zero.mp (by simpa only [hzero, inner_zero_left] using he)

/-- Two wave groups for the same closed graph agree. -/
theorem WaveUnique.proof : WaveUnique.Stmt := by
  intro E _ _ _ F _ _ _ G hG W W' hW hW'
  obtain ⟨K, hK, hblock, hself⟩ := SpectrumWaveGraph.proof E F G hG
  have hd := block_derivative hblock hW
  have hd' := block_derivative hblock hW'
  funext t
  refine DFunLike.coe_injective ?_
  refine (W t).continuous.ext_on hK.dense_domain (W' t).continuous ?_
  intro x hx
  obtain ⟨y, hxy⟩ := hx
  apply sub_eq_zero.mp
  refine zero_of_graph_flow (fun a b => (hself a b).mp)
    (u := fun s => W s x - W' s x) (v := fun s => W s y - W' s y) ?_ ?_ ?_ t
  · simp only [hW.zero, hW'.zero, sub_self]
  · intro s
    rw [smul_sub]
    exact (hd x y hxy s).sub (hd' x y hxy s)
  · intro s
    exact K.sub_mem (preserves_graph hself hW.zero hW.add hW.isometry hd hxy s)
      (preserves_graph hself hW'.zero hW'.add hW'.isometry hd' hxy s)

end SigmaModel.FormCalc
