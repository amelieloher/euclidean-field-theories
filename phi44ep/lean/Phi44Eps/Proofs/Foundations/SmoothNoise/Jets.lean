module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From coordinate increments to iterated derivatives on `ℝ³`

A family of continuous functions `G_α`, indexed by words `α` in the three coordinates, with
`G_α(z + he_i) - G_α(z) = ∫₀ʰ G_{iα}(z + θe_i) dθ` consists of the partial derivatives of `G_∅`. The iterated
derivative of the order `k` is a finite sum of the functions `G_β` times fixed multilinear forms. So the continuity in further
parameters and the bounds pass from the functions `G_β` to the iterated derivatives.
-/

open Filter MeasureTheory Asymptotics
open scoped Topology

namespace Phi44Eps.Proofs.SmoothNoise

/-- The unit vector `e_i`. -/
@[expose] public noncomputable def unitVec (i : Fin 3) : Space := EuclideanSpace.single i 1

private noncomputable def coordMap (i : Fin 3) : ℝ →L[ℝ] Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj i)

private theorem coordMap_apply (i : Fin 3) (r : ℝ) (v : Space) : coordMap i r v = r * v i := rfl

private noncomputable def move (x y : Space) (s : Finset (Fin 3)) : Space :=
  x + ∑ i ∈ s, (y i - x i) • unitVec i

private theorem move_self (x : Space) (s : Finset (Fin 3)) : move x x s = x := by
  simp [move]

private theorem move_univ (x y : Space) : move x y Finset.univ = y := by
  ext i
  simp [move, unitVec, Finset.sum_apply, Pi.single_apply]

private theorem continuous_coord (i : Fin 3) : Continuous fun y : Space => y i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem hasFDerivAt_mul_sub (x : Space) (i : Fin 3) {J : Space → ℝ} (hJ : ContinuousAt J x) :
    HasFDerivAt (fun y => (y i - x i) * J y) (coordMap i (J x)) x := by
  apply HasFDerivAt.of_isLittleO
  have h₁ : (fun y : Space => y i - x i) =O[𝓝 x] (fun y => ‖y - x‖) :=
    isBigO_of_le _ fun y => by
      rw [Real.norm_of_nonneg (norm_nonneg (y - x))]
      exact PiLp.norm_apply_le (y - x) i
  have h₂ : (fun y => J y - J x) =o[𝓝 x] (fun _ : Space => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hJ)
  have h := h₁.mul_isLittleO h₂
  simp only [mul_one] at h
  refine (h.of_norm_right).congr_left fun y => ?_
  change _ = (y i - x i) * J y - (x i - x i) * J x - J x * (y i - x i)
  ring

private theorem hasFDerivAt_of_increments {f : Space → ℝ} {g : Fin 3 → Space → ℝ} (hg : ∀ i, Continuous (g i))
    (hI : ∀ i (z : Space) (h : ℝ), f (z + h • unitVec i) - f z = ∫ θ in (0 : ℝ)..h, g i (z + θ • unitVec i))
    (x : Space) : HasFDerivAt f (∑ i, coordMap i (g i x)) x := by
  suffices hs : ∀ s : Finset (Fin 3),
      HasFDerivAt (fun y => f (move x y s)) (∑ i ∈ s, coordMap i (g i x)) x by
    simpa only [move_univ] using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [move] using hasFDerivAt_const (𝕜 := ℝ) (f x) x
  | insert i s hi ih =>
    let J (y : Space) := ∫ t in (0 : ℝ)..1, g i (move x y s + (t * (y i - x i)) • unitVec i)
    have hJ : Continuous J := by
      unfold J
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      have hm : Continuous (fun y => move x y s) :=
        continuous_const.add (continuous_finsetSum _ fun j _ =>
          ((continuous_coord j).sub continuous_const).smul continuous_const)
      exact (hg i).comp ((hm.comp continuous_fst).add
        ((continuous_snd.mul (((continuous_coord i).comp continuous_fst).sub continuous_const)).smul
          continuous_const))
    have hjx : J x = g i x := by simp [J, move_self]
    have hstep (y : Space) : f (move x y (insert i s)) = (y i - x i) * J y + f (move x y s) := by
      have h := hI i (move x y s) (y i - x i)
      rw [show move x y (insert i s) = move x y s + (y i - x i) • unitVec i by
        simp only [move, Finset.sum_insert hi]; abel, ← sub_eq_iff_eq_add, h]
      simpa only [J, smul_eq_mul, zero_mul, one_mul] using
        (intervalIntegral.smul_integral_comp_mul_right
          (fun t => g i (move x y s + t • unitVec i)) (a := 0) (b := 1) (y i - x i)).symm
    rw [Finset.sum_insert hi]
    simpa only [hjx] using ((hasFDerivAt_mul_sub x i hJ.continuousAt).add ih).congr_of_eventuallyEq
      (Eventually.of_forall hstep)

/-- The iterated derivative as a finite sum. The words and the forms depend on the order `k` only. -/
public theorem exists_jet_formula (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (word : J → List (Fin 3))
    (T : J → Space [×k]→L[ℝ] ℝ), ∀ G : List (Fin 3) → Space → ℝ, (∀ α, Continuous (G α)) →
      (∀ α i (z : Space) (h : ℝ),
        G α (z + h • unitVec i) - G α z = ∫ θ in (0 : ℝ)..h, G (i :: α) (z + θ • unitVec i)) →
      ∀ α, ContDiff ℝ k (G α) ∧ ∀ z, iteratedFDeriv ℝ k (G α) z = ∑ j, G (word j ++ α) z • T j := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => [], fun _ => ContinuousMultilinearMap.uncurry0 ℝ Space 1, ?_⟩
    intro G hC _ α
    refine ⟨contDiff_zero.2 (hC α), fun z => ?_⟩
    ext m
    simp
  | succ k ih =>
    obtain ⟨J, hJ, word, T, h⟩ := ih
    let E : (Space [×k]→L[ℝ] Space →L[ℝ] ℝ) →ₗ[ℝ] Space [×(k + 1)]→L[ℝ] ℝ :=
      (continuousMultilinearCurryRightEquiv' ℝ k Space ℝ).symm.toLinearEquiv.toLinearMap
    refine ⟨J × Fin 3, inferInstance, fun j => word j.1 ++ [j.2],
      fun j => E ((coordMap j.2).compContinuousMultilinearMap (T j.1)), ?_⟩
    intro G hC hI α
    have hD (z : Space) := hasFDerivAt_of_increments (fun i => hC (i :: α)) (hI α) z
    have hf : fderiv ℝ (G α) = fun z => ∑ i, coordMap i (G (i :: α) z) := funext fun z => (hD z).fderiv
    have hs (i : Fin 3) := h G hC hI (i :: α)
    have hd (i : Fin 3) : ContDiff ℝ k (fun z => coordMap i (G (i :: α) z)) := (coordMap i).contDiff.comp (hs i).1
    refine ⟨?_, fun z => ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hf]
      exact ⟨fun z => (hD z).differentiableAt, by simp, ContDiff.sum fun i _ => hd i⟩
    · rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hf,
        iteratedFDeriv_fun_sum_apply fun i _ => (hd i).contDiffAt, Fintype.sum_prod_type_right]
      change E _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : iteratedFDeriv ℝ k (fun z => coordMap i (G (i :: α) z)) z =
          (coordMap i).compContinuousMultilinearMap (iteratedFDeriv ℝ k (G (i :: α)) z) :=
        (coordMap i).iteratedFDeriv_comp_left (hs i).1.contDiffAt le_rfl
      rw [e, (hs i).2 z]
      have e2 : (coordMap i).compContinuousMultilinearMap (∑ j, G (word j ++ i :: α) z • T j) =
          ∑ j, G (word j ++ i :: α) z • (coordMap i).compContinuousMultilinearMap (T j) := by
        ext m v
        simp [coordMap_apply, mul_assoc]
      rw [e2, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, List.append_assoc, List.singleton_append]

end Phi44Eps.Proofs.SmoothNoise
