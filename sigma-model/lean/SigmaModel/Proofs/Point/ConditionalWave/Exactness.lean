module

public import SigmaModel.Statements.Point.Wave
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exactness of the first-order wave, L7417 and L7423

The time integral of the scalar component is a potential for the one-form component.
The weak derivative argument adapts the pairing in Bg/Oper/WaveCalculus/HeatWave.lean.
-/

public section

open MeasureTheory
open scoped InnerProductSpace Interval

namespace SigmaModel.ConditionalWave

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {G : Submodule ℂ (WithLp 2 (E × F))}
    {W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)}

local notation "V" => WithLp 2 (E × F)
local notation "pair" => WithLp.toLp 2

private theorem inner_group (hW : FormCalc.IsWaveGroup G W) (s : ℝ) (u v : V) :
    ⟪W (-s) u, v⟫_ℂ = ⟪u, W s v⟫_ℂ := by
  let L : V →ₗᵢ[ℂ] V := ⟨(W s).toLinearMap, fun x => by
    change ‖W s x‖ = ‖x‖
    simpa only [map_zero, dist_zero_right] using (hW.isometry s).dist_eq x 0⟩
  have hinv : W s (W (-s) u) = u := by
    change (W s * W (-s)) u = u
    rw [← hW.add, add_neg_cancel, hW.zero]
    rfl
  have h := L.inner_map_map (W (-s) u) v
  change ⟪W s (W (-s) u), W s v⟫_ℂ = ⟪W (-s) u, v⟫_ℂ at h
  rwa [hinv, eq_comm] at h

private theorem form_pairing_deriv (hW : FormCalc.IsWaveGroup G W)
    {a : F} {z : E} (ha : Bg.GraphAdjoint G a z) (f : E) (s : ℝ) :
    HasDerivAt (fun t => ⟪a, (W t (pair (f, (0 : F)))).snd⟫_ℂ)
      (Complex.I * ⟪z, (W s (pair (f, (0 : F)))).fst⟫_ℂ) s := by
  let u : V := pair (f, 0)
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id' s).fun_neg
  have h := ((hW.deriv 0 z a 0 G.zero_mem ha (-s)).scomp s hneg).inner ℂ
    (hasDerivAt_const s u)
  have he : (fun t => ⟪W (-t) (pair ((0 : E), a)), u⟫_ℂ) =
      fun t => ⟪pair ((0 : E), a), W t u⟫_ℂ :=
    funext fun t => inner_group hW t _ _
  change HasDerivAt (fun t => ⟪W (-t) (pair ((0 : E), a)), u⟫_ℂ)
    (⟪W (-s) (pair ((0 : E), a)), (0 : V)⟫_ℂ +
      ⟪(-1 : ℝ) • (Complex.I • W (-s) (pair (z, (0 : F)))), u⟫_ℂ) s at h
  rw [he] at h
  simpa only [inner_zero_right, zero_add, neg_smul, one_smul, inner_neg_left, inner_smul_left,
    Complex.conj_I, neg_mul, neg_neg, inner_group hW, WithLp.prod_inner_apply,
    inner_zero_left, add_zero, map_zero, inner_zero_right, zero_add, u,
    WithLp.fst, WithLp.snd] using h

/-- The time integral of the scalar orbit gives the exact form for every scalar input. -/
theorem exact_form [CompleteSpace E] [CompleteSpace F]
    (hG : IsClosed (G : Set V)) (hW : FormCalc.IsWaveGroup G W) (f : E) (t : ℝ) :
    pair (Complex.I • (∫ s in 0..t, (W s (pair (f, (0 : F)))).fst),
      (W t (pair (f, (0 : F)))).snd) ∈ G := by
  let x : ℝ → E := fun s => (W s (pair (f, (0 : F)))).fst
  let y : ℝ → F := fun s => (W s (pair (f, (0 : F)))).snd
  have hx : Continuous x := (WithLp.fstL 2 ℂ E F).continuous.comp (hW.continuous _)
  have hy : y 0 = 0 := by simp [y, hW.zero]
  have hp (a : F) (z : E) (ha : Bg.GraphAdjoint G a z) :
      ⟪z, Complex.I • (∫ s in 0..t, x s)⟫_ℂ = ⟪a, y t⟫_ℂ := by
    have hc : Continuous (fun s => Complex.I * ⟪z, x s⟫_ℂ) :=
      continuous_const.mul ((innerSL ℂ z).continuous.comp hx)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (fun s _ => form_pairing_deriv hW ha f s) (hc.intervalIntegrable 0 t)
    change (∫ s in 0..t, Complex.I * ⟪z, x s⟫_ℂ) = ⟪a, y t⟫_ℂ - ⟪a, y 0⟫_ℂ at he
    rw [hy, inner_zero_right, sub_zero, intervalIntegral.integral_const_mul] at he
    rw [inner_smul_right]
    change Complex.I * (innerSL ℂ z) (∫ s in 0..t, x s) = _
    rw [← (innerSL ℂ z).intervalIntegral_comp_comm (hx.intervalIntegrable 0 t)]
    exact he
  have hm : pair (Complex.I • (∫ s in 0..t, x s), y t) ∈ Gᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro p hp'
    rw [Submodule.mem_orthogonal'] at hp'
    have ha : Bg.GraphAdjoint G (-p.snd) p.fst := by
      intro w hw
      have he := hp' w hw
      rw [WithLp.prod_inner_apply] at he
      simpa [inner_neg_left, eq_neg_iff_add_eq_zero] using he
    simpa [WithLp.prod_inner_apply, inner_neg_left, eq_neg_iff_add_eq_zero] using
      hp (-p.snd) p.fst ha
  change pair (Complex.I • (∫ s in 0..t, x s), y t) ∈ (Gᗮᗮ : Set V) at hm
  rwa [G.orthogonal_orthogonal_eq_closure, G.topologicalClosure_coe, hG.closure_eq] at hm

end SigmaModel.ConditionalWave

namespace SigmaModel

theorem RangeWaveExact.proof : RangeWaveExact.Stmt := by
  intro n t w μ β _ I W hG hW f u
  exact ⟨_, ConditionalWave.exact_form hG.closed hW f (u / √β)⟩

end SigmaModel
