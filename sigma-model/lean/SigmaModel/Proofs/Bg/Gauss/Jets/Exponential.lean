module

public import SigmaModel.Proofs.Bg.Gauss.Jets.Composition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Relative exponential bounds for factorial jets

The relative density estimate at L1509–L1514 and the complex exponents at
L6973–L6984.
-/

public section

namespace SigmaModel.Bg

universe u v

private lemma jetNorm_exponential_bound {A : Type v} [NormedRing A] [NormedAlgebra ℝ A]
    (r : ℕ) (e : A → A) (he : ContDiff ℝ r e) (headd : ∀ a b, e (a + b) = e a * e b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → A) (x : V),
        ContDiffAt ℝ r f x →
        jetNorm r (e ∘ f) x ≤
          C * ‖e (f x)‖ * (1 + jetNorm r (fun v => f v - f x) x) ^ r := by
  obtain ⟨K, hK, hcomp⟩ := JetNormComp.proof.{u,v,v} r
  refine ⟨K * (1 + jetNorm r e 0), ?_, ?_⟩
  · have := JetNormNonneg.proof r e 0
    positivity
  intro V _ _ f x hf
  let g := fun v => f v - f x
  have hg : ContDiffAt ℝ r g x := hf.sub contDiffAt_const
  have hg0 : g x = 0 := sub_self _
  let L := ContinuousLinearMap.mul ℝ A (e (f x))
  have hL : ‖L‖ ≤ ‖e (f x)‖ :=
    (ContinuousLinearMap.le_opNorm (ContinuousLinearMap.mul ℝ A) _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ℝ A))
  have heq : e ∘ f = L ∘ e ∘ g := by
    funext v
    change e (f v) = e (f x) * e (f v - f x)
    rw [← headd]
    congr 1
    abel
  have hj : jetNorm r (L ∘ e ∘ g) x ≤ ‖e (f x)‖ * jetNorm r (e ∘ g) x := by
    dsimp only [jetNorm, jetNormOver]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjr : (j : WithTop ℕ∞) ≤ r := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := L.norm_iteratedFDeriv_comp_left (he.contDiffAt.comp x hg) hjr
    calc
      _ ≤ (j.factorial : ℝ)⁻¹ * (‖e (f x)‖ * ‖iteratedFDeriv ℝ j (e ∘ g) x‖) := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
      _ = _ := by ring
  have h := hcomp g e x hg he.contDiffAt
  rw [hg0] at h
  simp only [sub_zero] at h
  rw [heq]
  have h₀ := JetNormNonneg.proof r e 0
  have hg₀ := JetNormNonneg.proof r g x
  calc
    _ ≤ ‖e (f x)‖ * jetNorm r (e ∘ g) x := hj
    _ ≤ ‖e (f x)‖ * (K * jetNorm r e 0 * (1 + jetNorm r g x) ^ r) := by gcongr
    _ ≤ ‖e (f x)‖ * (K * (1 + jetNorm r e 0) * (1 + jetNorm r g x) ^ r) := by
      gcongr
      linarith
    _ = _ := by ring

theorem JetNormExp.proof : JetNormExp.Stmt := by
  intro r
  obtain ⟨C, hC, h⟩ :=
    jetNorm_exponential_bound r Real.exp Real.contDiff_exp (fun _ _ => Real.exp_add _ _)
  refine ⟨C, hC, fun f x hf => ?_⟩
  simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using h f x hf

theorem JetNormComplexExp.proof : JetNormComplexExp.Stmt := by
  intro r
  exact jetNorm_exponential_bound r Complex.exp Complex.contDiff_exp
    Complex.exp_add

end SigmaModel.Bg
