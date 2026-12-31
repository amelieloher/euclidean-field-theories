module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Joint
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# PolyZero, helper: calculus of the coordinate gradient

`⟪∂_e F(A), X⟫ = DF(A)(X at e)` for differentiable `F`, its norm bound, the continuity of `A ↦ ∂_eF(A)`
for `F ∈ C¹`, and the joint measurability of `(A, B) ↦ DF(·,B)(A) v` for `F` jointly Borel and
differentiable in `A`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open YMFlow MeasureTheory Filter Topology

variable {N : ℕ} {L : ℕ+}

theorem hasFDerivAt_atLink (A : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    HasFDerivAt (fun X : Lie N => A + atLink e X)
      (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e) 0 := by
  have h := (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e).hasFDerivAt (x := (0 : Lie N))
  have h2 := h.const_add A
  have : (fun X : Lie N => A + atLink e X) =
      fun x => A + (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e) x := by
    funext x; simp [atLink]
  rw [this]; exact h2

theorem fderiv_atLink {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Fn : Field (Torus L) (Lie N) → W) (A : Field (Torus L) (Lie N))
    (e : Link (Torus L)) (hF : DifferentiableAt ℝ Fn A) :
    fderiv ℝ (fun X : Lie N => Fn (A + atLink e X)) 0 =
      (fderiv ℝ Fn A).comp (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e) := by
  have h1 : HasFDerivAt (fun X : Lie N => A + atLink e X)
      (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e) 0 := hasFDerivAt_atLink A e
  have h0 : A + atLink e (0 : Lie N) = A := by simp [atLink]
  have h2 : HasFDerivAt Fn (fderiv ℝ Fn A) (A + atLink e (0 : Lie N)) := by
    rw [h0]; exact hF.hasFDerivAt
  exact (h2.comp (0 : Lie N) h1).fderiv

theorem inner_coordGrad_eq (Fn : Field (Torus L) (Lie N) → ℝ) (A : Field (Torus L) (Lie N))
    (e : Link (Torus L)) (hF : DifferentiableAt ℝ Fn A) (X : Lie N) :
    inner ℝ (coordGrad Fn A e) X = fderiv ℝ Fn A (atLink e X) := by
  rw [inner_coordGrad, fderiv_atLink Fn A e hF]
  simp [atLink]

theorem norm_coordGrad_le (Fn : Field (Torus L) (Lie N) → ℝ) (A : Field (Torus L) (Lie N))
    (e : Link (Torus L)) :
    ‖coordGrad Fn A e‖ ≤ ‖fderiv ℝ (fun X : Lie N => Fn (A + atLink e X)) 0‖ := by
  unfold coordGrad
  exact ((InnerProductSpace.toDual ℝ (Lie N)).symm.norm_map _).le

theorem continuous_coordGrad (Fn : Field (Torus L) (Lie N) → ℝ) (hF : ContDiff ℝ 1 Fn)
    (e : Link (Torus L)) : Continuous fun A => coordGrad Fn A e := by
  have : (fun A => coordGrad Fn A e) = fun A =>
      (InnerProductSpace.toDual ℝ (Lie N)).symm
        ((fderiv ℝ Fn A).comp (ContinuousLinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e)) := by
    funext A
    unfold coordGrad
    rw [fderiv_atLink Fn A e (hF.differentiable one_ne_zero A)]
  rw [this]
  exact (InnerProductSpace.toDual ℝ (Lie N)).symm.continuous.comp
    ((hF.continuous_fderiv one_ne_zero).clm_comp continuous_const)

/-- The derivative of a Borel function of `(x, a)` which is differentiable in `x`, applied to a fixed
vector, is Borel in `(x, a)` (a limit of difference quotients). -/
theorem measurable_fderiv_apply {α : Type*} [MeasurableSpace α] (G : Field (Torus L) (Lie N) × α → ℝ)
    (hG : Measurable G) (hd : ∀ a, Differentiable ℝ (fun x => G (x, a)))
    (v : Field (Torus L) (Lie N)) :
    Measurable (fun p : Field (Torus L) (Lie N) × α => fderiv ℝ (fun x => G (x, p.2)) p.1 v) := by
  let g : ℕ → Field (Torus L) (Lie N) × α → ℝ := fun n p =>
    ((n : ℝ) + 1) * (G (p.1 + (1 / ((n : ℝ) + 1)) • v, p.2) - G p)
  have hg : ∀ n, Measurable (g n) := by
    intro n
    refine measurable_const.mul (Measurable.sub ?_ hG)
    exact hG.comp ((measurable_fst.add_const _).prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun p => ?_)
  have h1 : HasDerivAt (fun t : ℝ => G (p.1 + t • v, p.2)) (fderiv ℝ (fun x => G (x, p.2)) p.1 v) 0 := by
    have h2 : HasFDerivAt (fun x => G (x, p.2)) (fderiv ℝ (fun x => G (x, p.2)) p.1) (p.1 + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hd p.2 p.1).hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ => p.1 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.1
    exact h2.comp_hasDerivAt (0 : ℝ) h3
  have h4 := h1.tendsto_slope_zero
  have h5 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => (one_div_pos.2 (by positivity : (0:ℝ) < (n : ℝ) + 1)).ne'
  refine (h4.comp h5).congr fun n => ?_
  simp only [Function.comp, g, zero_add, one_div, smul_eq_mul, inv_inv, zero_smul, add_zero]

end YMFlow.M1.PolyZero
