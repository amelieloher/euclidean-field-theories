module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.Gibbs.Moments
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The conjugated Hessian bound of paper line 1312 on finite tensors. -/

open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

omit [DecidableEq X] in
private theorem hsWb_slot_transpose (A : X → X → ℝ) (hA : ∀ a b, A a b = A b a)
    (w f : X → ℝ) :
    (∑ a, ∑ b, Real.exp (-w a) * f a * A a b * (Real.exp (w b) * f b)) =
      ∑ a, ∑ b, Real.exp (w a) * f a * A a b * (Real.exp (-w b) * f b) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hA b a]
  ring

omit [Fintype X] [DecidableEq X] in
private theorem hsWb_weight_update (d : X → X → ℝ) (T I : Fin k → X) (j : Fin k) (x : X) :
    -(∑ i, d (I i) (T i)) + (∑ i, d (Function.update I j x i) (T i)) =
      -d (I j) (T j) + d x (T j) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
  have h : (∑ i ∈ Finset.univ.erase j, d (Function.update I j x i) (T i)) =
      ∑ i ∈ Finset.univ.erase j, d (I i) (T i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h]
  ring

omit [DecidableEq X] in
private theorem hsWb_slot_ge (A : X → X → ℝ) (b : X → ℝ) (κ : ℝ)
    (h : ∀ f : X → ℝ, κ * ∑ a, f a ^ 2 ≤
      ∑ a, ∑ x, Real.exp (-b a) * f a * A a x * (Real.exp (b x) * f x))
    (v : (Fin k → X) → ℝ) (j : Fin k) :
    κ * ∑ I, v I ^ 2 ≤ ∑ I, ∑ x,
      Real.exp (-b (I j)) * v I * A (I j) x * (Real.exp (b x) * v (Function.update I j x)) := by
  let e := Equiv.funSplitAt j X
  have hj (a : X) (r : {i // i ≠ j} → X) : (e.symm (a, r)) j = a := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have hu (a b : X) (r : {i // i ≠ j} → X) :
      Function.update (e.symm (a, r)) j b = e.symm (b, r) := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [Function.update_self, hj]
    · rw [Function.update_of_ne hi]
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hi]
  rw [← e.symm.sum_comp (fun I => v I ^ 2), ← e.symm.sum_comp (fun I => ∑ x,
    Real.exp (-b (I j)) * v I * A (I j) x * (Real.exp (b x) * v (Function.update I j x)))]
  simp only [Fintype.sum_prod_type, hj, hu]
  rw [Finset.sum_comm (f := fun a r => v (e.symm (a, r)) ^ 2), Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun r _ => h fun a => v (e.symm (a, r))

/-- The diagonal conjugation centered at the output uses the transpose of the
one-site conjugation in the hypothesis. Each tensor slot contributes κ. -/
public theorem hsWb_tensor_ge {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 2 W) (κ : ℝ)
    (d : X → X → ℝ)
    (h : ∀ (x₀ : X) (φ f : X → ℝ), κ * ∑ x, f x ^ 2 ≤ ∑ x, ∑ x',
      Real.exp (d x x₀) * f x * sitePartial x (sitePartial x' W) φ *
        (Real.exp (-d x' x₀) * f x'))
    (T : Fin k → X) (φ : X → ℝ) (v : (Fin k → X) → ℝ) :
    ((k : ℝ) * κ) * ∑ I, v I ^ 2 ≤ ∑ I, v I * (Real.exp (-∑ j, d (I j) (T j)) *
      ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) φ *
        (Real.exp (∑ i, d (Function.update I j x i) (T i)) * v (Function.update I j x))) := by
  let A (a b : X) := sitePartial a (sitePartial b W) φ
  have hA (a b) : A a b = A b a := by
    dsimp [A]
    rw [gibbs_secondPartial hW, gibbs_secondPartial hW]
    exact hW.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single a 1) (Pi.single b 1)
  have hslot (j : Fin k) := hsWb_slot_ge A (d · (T j)) κ (fun f => by
    rw [hsWb_slot_transpose A hA]
    exact h (T j) φ f) v j
  calc
    _ = ∑ _j : Fin k, κ * ∑ I, v I ^ 2 := by simp [mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun j _ => hslot j
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp [A]
      calc
        _ = Real.exp (-d (I j) (T j) + d x (T j)) *
          (v I * sitePartial (I j) (sitePartial x W) φ * v (Function.update I j x)) := by
            rw [Real.exp_add]
            ring
        _ = _ := by
          rw [← hsWb_weight_update d T I j x, Real.exp_add]
          ring

end Phi44.Proofs
