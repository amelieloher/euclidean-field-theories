import Poincare
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Restrictions of ambient C¹ functions, including the actual plaquette
and nonnegative smooth tests supported in prescribed neighborhoods.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open Filter MeasureTheory Lattice Wilson RG
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology ContDiff

abbrev Ambient (G : Gauge) (m : Side) := Edge (Site m) → G.Mat

variable {G : Gauge} {m : Side}

def embed (X : Config G m) : Ambient G m := fun e => G.mat (X e)

theorem embedding : Topology.IsEmbedding (embed (G:=G) (m:=m)) := by
  have hc : Continuous (embed (G:=G) (m:=m)) :=
    continuous_pi fun i => G.continuous_mat.comp (continuous_apply i)
  have hi : Function.Injective (embed (G:=G) (m:=m)) :=
    fun U V h => funext fun i => G.mat_injective (congrFun h i)
  exact (hc.isClosedEmbedding hi).isEmbedding

private def vary (X : Ambient G m) (A : Tangent G m) : Ambient G m :=
  fun i => G.mat (G.lieExp (A i)) * X i

private theorem varying : ContDiff ℝ 1
    (Function.uncurry (vary (G:=G) (m:=m))) := by
  apply contDiff_pi.mpr
  intro i
  have h₁ : ContDiff ℝ 1 (fun z : Ambient G m × Tangent G m => G.mat (G.lieExp (z.2 i))) :=
    (G.exp_jet.of_le (by exact le_top)).comp
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Edge (Site m) => G.Color) i).contDiff.comp contDiff_snd)
  exact h₁.mul ((contDiff_apply ℝ G.Mat i).comp contDiff_fst)

section Abstract

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def differential (R : E → H → ℝ) (x : E) : H :=
  (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (R x) 0)

private theorem diff_cont {R : E → H → ℝ}
    (hr : ContDiff ℝ 1 (Function.uncurry R)) :
    Continuous (differential R) := by
  have hd : Continuous (fun X => fderiv ℝ (R X) 0) :=
    (hr.fderiv (g:=fun _ => 0) (n:=0) contDiff_const (by simp)).continuous
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp hd

private theorem diff_along {R : E → H → ℝ}
    (hr : ContDiff ℝ 1 (Function.uncurry R)) (x : E) (A : H) :
    HasDerivAt (fun t : ℝ => R x (t • A)) ⟪differential R x,A⟫_ℝ 0 := by
  have h₁ : ContDiff ℝ 1 (R x) :=
    hr.comp ((contDiff_const (c:=x)).prodMk contDiff_id)
  have hv : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const A)
  have h₂ := (h₁.differentiable (by simp)) ((0:ℝ) • A)
  have h := h₂.hasFDerivAt.comp_hasDerivAt _ hv
  rw [zero_smul] at h
  rw [differential,InnerProductSpace.toDual_symm_apply]
  exact h

end Abstract

def restrict (F : Ambient G m → ℝ) (hF : ContDiff ℝ 1 F) : Test G m := by
  let R (X : Ambient G m) (A : Tangent G m) := F (vary X A)
  have hr : ContDiff ℝ 1 (Function.uncurry R) := hF.comp varying
  refine ⟨fun X => F (embed X),fun X => differential R (embed X),
      hF.continuous.comp embedding.continuous,
      (diff_cont hr).comp embedding.continuous,?_⟩
  intro X A
  refine (diff_along hr (embed X) A).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change F (embed (stepExp (t • A)*X)) = F (vary (embed X) (t • A))
  apply congrArg F
  funext e
  exact G.mat_mul _ _

private def trace (G : Gauge) : G.Mat →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin G.repDim) ℝ ℂ).toContinuousLinearMap

private def plaque (X : Ambient G m) : ℝ :=
  1 - trace G (X (0,0) * (X (step 0,1) * (star (X (step 1,0)) * star (X (0,1))))) / G.repDim

private theorem plaque_cont : ContDiff ℝ 1 (plaque (G:=G) (m:=m)) := by
  have s : ContDiff ℝ 1 (star : G.Mat → G.Mat) := (starL ℝ).contDiff
  have h (e : Edge (Site m)) : ContDiff ℝ 1 (fun X : Ambient G m => X e) :=
    contDiff_apply _ _ _
  exact contDiff_const.sub (((trace G).contDiff.comp ((h _).mul ((h _).mul
    ((s.comp (h _)).mul (s.comp (h _)))))).div_const _)

def elementary (G : Gauge) (m : Side) : Test G m :=
  restrict plaque plaque_cont

theorem elementary_value (X : Config G m) :
    (elementary G m).f X = Native.face X := by
  change plaque (embed X) = _
  have hx : (step 0 : Site m) + step 1 - step 0 = step 1 := by abel
  have hy : (step 0 : Site m) + step 1 + -step 0 - step 1 = 0 := by abel
  simp only [Native.face,faceValue,square,travel,Step.neg_read,Step.pos_read,
    Step.vec_pos,Step.vec_neg,zero_add,hx,hy,mul_one,Gauge.price,Gauge.mat_mul,Gauge.mat_inv]
  rfl

theorem local_test (X : Config G m) {W : Set (Config G m)} (hW : W ∈ 𝓝 X) :
    ∃ P : Test G m, P.f X = 1 ∧ (∀ Y, 0 ≤ P.f Y) ∧ Function.support P.f ⊆ W := by
  rw [embedding.toIsInducing.nhds_eq_comap, mem_comap] at hW
  obtain ⟨U,hU,hUW⟩ := hW
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hU
  let b : ContDiffBump (embed X) := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  have hd : ContDiff ℝ 1 (b : Ambient G m → ℝ) := b.contDiff (n:=1)
  refine ⟨restrict b hd,?_,fun _ => b.nonneg,?_⟩
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  intro Y hY
  apply hUW
  apply h
  rw [show ε = b.rOut from rfl,← b.support_eq]
  exact hY

#print axioms elementary_value
#print axioms local_test

end YM.HS.Weak
