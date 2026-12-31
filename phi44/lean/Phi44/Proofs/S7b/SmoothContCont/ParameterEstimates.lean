module

public import Phi44.Proofs.S7b.SmoothContCont.Affine
public import Phi44.Proofs.S7b.SmoothContCont.FieldFamilies
public import Phi44.Proofs.S7b.SmoothContCont.ParameterJets
import Phi44.Proofs.S7b.SmoothContCont.FieldEstimates
import Phi44.Proofs.S7b.SmoothContCont.Bounds
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Difference and Taylor estimates for the affine parameter dependence
of the transfer equation in paper lines 1597–1599. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

variable {X : Type} [Fintype X] [DecidableEq X] {I : Type*} [Fintype I] {S : Set (I → ℝ)}
variable {k : ℕ}

public theorem FieldFamily.memLp_two {P : Type*} {a : P → ℝ} {u : P → (X → ℝ) → ℝ}
    (hu : FieldFamily a u) {μ : Measure (X → ℝ)}
    (hexp : ∀ b : ℝ, Integrable (fun z : X → ℝ => Real.exp (b * ‖z‖)) μ)
    (p : P) (ha : 0 ≤ a p) : MemLp (u p) 2 μ := by
  obtain ⟨C, N, hC, h⟩ := hu.value
  exact memLp_polynomial hexp (hu.smooth p).continuous.aestronglyMeasurable 2 (by decide)
    (mul_nonneg hC ha) N (h p)

/-- The field estimate written for smooth families with all jet bounds. -/
public theorem fieldFamily_of_equation {P : Type*}
    (hinv : HSInverse.ExistsUnique.Stmt) (hgibbs : GibbsLaw.ExpMoments.Stmt)
    {W : P → (X → ℝ) → ℝ} (hW : UniformPotential W) {c : ℝ} (hc : 0 < c)
    (hH : ∀ p, HessianGE c (W p)) {a : P → ℝ} (ha : ∀ p, 0 ≤ a p) (hk : 0 < k)
    {u F : P → (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ p J, ContDiff ℝ ∞ fun z => u p z J)
    (hL : ∀ p J, MemLp (fun z => u p z J) 2 (gibbsLaw (W p)))
    (hEq : ∀ p z J, hsOperator (W p) (u p) z J = F p z J)
    (hF : ∀ J, FieldFamily a (fun p z => F p z J)) :
    ∀ J, FieldFamily a (fun p z => u p z J) := fun J =>
  ⟨fun p => hu p J, fun n => fieldJet_of_equation hinv hgibbs hW hc hH ha n hk hu
    (fun p J => (hF J).smooth p) hL hEq (fun J => (hF J).jets n) J⟩

private theorem UniformPotential.pullback {P Q : Type*} {W : P → (X → ℝ) → ℝ}
    (hW : UniformPotential W) (f : Q → P) : UniformPotential (W ∘ f) := by
  refine ⟨fun p => hW.smooth (f p), fun n hn => ?_, ?_⟩
  · obtain ⟨C, hC, h⟩ := hW.bounded n hn
    exact ⟨C, hC, fun p => h (f p)⟩
  · obtain ⟨D, hD, h⟩ := hW.origin
    exact ⟨D, hD, fun p => h (f p)⟩

private theorem variation_perturbation_bound {W : I → (X → ℝ) → ℝ}
    (hW : ∀ i, HasBoundedHigherDerivs (W i)) {a : S × S → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u : S × S → (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ J, FieldFamily a (fun p z => u p z J)) (J : Fin k → X) :
    FieldFamily (fun p => parameterDistance p * a p)
      (fun p z => ∑ i, (p.2.val i - p.1.val i) * hsVariation (W i) (u p) z J) := by
  apply FieldFamily.sum _ (fun p => mul_nonneg (norm_nonneg _) (ha p))
  intro i _
  have hscalar : FieldFamily (parameterDistance (S := S)) (fun p (_ : X → ℝ) => p.2.val i - p.1.val i) :=
    FieldFamily.const ⟨1, zero_le_one, fun p => by
      simpa only [one_mul, parameterDistance, Pi.sub_apply] using norm_le_pi_norm (p.2.val - p.1.val) i⟩
  apply hscalar.mul (fun _ => norm_nonneg _) ha
  exact ⟨fun p => hsVariation_smooth (hW i).contDiff (fun J => (hu J).smooth p) J,
    fun n => hsVariation_fieldJet (uniformPotential_const _ (hW i)) ha
      (fun p J => (hu J).smooth p) (fun J => (hu J).jets (n + 1)) J⟩

/-- Subtracting the equations gives a bound linear in parameter distance. -/
public theorem parameter_lipschitz_of_equation
    (hinv : HSInverse.ExistsUnique.Stmt) (hgibbs : GibbsLaw.ExpMoments.Stmt)
    {W₀ : (X → ℝ) → ℝ} {W : I → (X → ℝ) → ℝ}
    (h₀ : HasBoundedHigherDerivs W₀) (hW : ∀ i, HasBoundedHigherDerivs (W i))
    (hU : UniformPotential (fun p : S => affinePotential W₀ W p.val))
    {c : ℝ} (hc : 0 < c) (hH : ∀ p : S, HessianGE c (affinePotential W₀ W p.val))
    (hk : 0 < k) {u F : S → (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ J, FieldFamily (fun _ => 1) (fun p z => u p z J))
    (hEq : ∀ p z J, hsOperator (affinePotential W₀ W p.val) (u p) z J = F p z J)
    (hF : ∀ J, FieldFamily parameterDistance (fun p z => F p.2 z J - F p.1 z J)) :
    ∀ J, FieldFamily parameterDistance (fun p z => u p.2 z J - u p.1 z J) := by
  let V (p : S × S) := affinePotential W₀ W p.1.val
  let G (p : S × S) (z : X → ℝ) (J : Fin k → X) :=
    F p.2 z J - F p.1 z J - ∑ i, (p.2.val i - p.1.val i) * hsVariation (W i) (u p.2) z J
  have hG (J : Fin k → X) : FieldFamily parameterDistance (fun p z => G p z J) := by
    refine (hF J).sub (a := parameterDistance) (fun _ => norm_nonneg _) ?_
    simpa only [mul_one, Function.comp_apply] using variation_perturbation_bound hW
      (a := fun _ => 1) (fun _ => zero_le_one)
      (fun J => (hu J).pullback (Prod.snd : S × S → S)) J
  have hs (p : S × S) (J : Fin k → X) :
      ContDiff ℝ ∞ (fun z => u p.2 z J - u p.1 z J) := ((hu J).smooth p.2).sub ((hu J).smooth p.1)
  have hL (p : S × S) (J : Fin k → X) :
      MemLp (fun z => u p.2 z J - u p.1 z J) 2 (gibbsLaw (V p)) := by
    obtain ⟨_, _, he⟩ := hgibbs X (V p) c hc ((hU.smooth p.1).of_le (by simp)) (hH p.1)
    exact ((hu J).memLp_two he p.2 zero_le_one).sub ((hu J).memLp_two he p.1 zero_le_one)
  have hGeq (p : S × S) (z : X → ℝ) (J : Fin k → X) :
      hsOperator (V p) (fun z J => u p.2 z J - u p.1 z J) z J = G p z J := by
    rw [hsOperator_sub_tensor (fun J => (hu J).smooth p.2) (fun J => (hu J).smooth p.1)]
    have he := hsOperator_affine_difference h₀.contDiff (fun i => (hW i).contDiff)
      p.1.val p.2.val (u p.2) z J
    have h₁ := hEq p.1 z J
    have h₂ := hEq p.2 z J
    change hsOperator (V p) (u p.1) z J = _ at h₁
    change hsOperator _ (u p.2) z J - hsOperator (V p) (u p.2) z J = _ at he
    dsimp only [G]
    linarith only [he, h₁, h₂]
  exact fieldFamily_of_equation hinv hgibbs (hU.pullback Prod.fst) hc
    (fun p => hH p.1) (fun _ => norm_nonneg _) hk hs hL hGeq hG

private theorem hsOperator_sum_tensor {U : (X → ℝ) → ℝ} {A : Type*} [Fintype A]
    {u : A → (X → ℝ) → (Fin k → X) → ℝ} (hu : ∀ i J, ContDiff ℝ ∞ fun z => u i z J)
    (z : X → ℝ) (J : Fin k → X) :
    hsOperator U (fun t J => ∑ i, u i t J) z J = ∑ i, hsOperator U (u i) z J := by
  have hp (x : X) {f : A → (X → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
      sitePartial x (fun t => ∑ i, f i t) = fun t => ∑ i, sitePartial x (f i) t := by
    funext y
    unfold sitePartial
    rw [fderiv_fun_sum (fun i _ => (hf i).differentiable (by simp) y)]
    simp only [sum_apply]
  simp only [hsOperator, hp _ (fun i => hu i J), hp _ (fun i => contDiff_sitePartial _ (hu i J)),
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_comm
  · let f (j : Fin k) (x : X) (i : A) :=
      sitePartial (J j) (sitePartial x U) z * u i z (Function.update J j x)
    change (∑ j, ∑ x, ∑ i, f j x i) = ∑ i, ∑ j, ∑ x, f j x i
    calc
      _ = ∑ j, ∑ i, ∑ x, f j x i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm

/-- Subtracting the candidate derivative leaves a quadratic parameter residual. -/
public theorem parameter_taylor_of_equation
    (hinv : HSInverse.ExistsUnique.Stmt) (hgibbs : GibbsLaw.ExpMoments.Stmt)
    {W₀ : (X → ℝ) → ℝ} {W : I → (X → ℝ) → ℝ}
    (h₀ : HasBoundedHigherDerivs W₀) (hW : ∀ i, HasBoundedHigherDerivs (W i))
    (hU : UniformPotential (fun p : S => affinePotential W₀ W p.val))
    {c : ℝ} (hc : 0 < c) (hH : ∀ p : S, HessianGE c (affinePotential W₀ W p.val))
    (hk : 0 < k) {u F : S → (X → ℝ) → (Fin k → X) → ℝ}
    {v G : I → S → (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ J, FieldFamily (fun _ => 1) (fun p z => u p z J))
    (hv : ∀ i J, FieldFamily (fun _ => 1) (fun p z => v i p z J))
    (hLip : ∀ J, FieldFamily parameterDistance (fun p z => u p.2 z J - u p.1 z J))
    (hEq : ∀ p z J, hsOperator (affinePotential W₀ W p.val) (u p) z J = F p z J)
    (hvEq : ∀ i p z J, hsOperator (affinePotential W₀ W p.val) (v i p) z J =
      G i p z J - hsVariation (W i) (u p) z J)
    (hF : ∀ J, FieldFamily (fun p => parameterDistance p ^ 2)
      (parameterResidual (fun p z => F p z J) (fun i p z => G i p z J))) :
    ∀ J, FieldFamily (fun p => parameterDistance p ^ 2)
      (parameterResidual (fun p z => u p z J) (fun i p z => v i p z J)) := by
  let V (p : S × S) := affinePotential W₀ W p.1.val
  let D (p : S × S) (z : X → ℝ) (J : Fin k → X) := u p.2 z J - u p.1 z J
  let r (p : S × S) (z : X → ℝ) (J : Fin k → X) :=
    parameterResidual (fun p z => u p z J) (fun i p z => v i p z J) p z
  let g (p : S × S) (z : X → ℝ) (J : Fin k → X) :=
    parameterResidual (fun p z => F p z J) (fun i p z => G i p z J) p z -
      ∑ i, (p.2.val i - p.1.val i) * hsVariation (W i) (D p) z J
  have hg (J : Fin k → X) :
      FieldFamily (fun p => parameterDistance p ^ 2) (fun p z => g p z J) := by
    refine (hF J).sub (fun _ => sq_nonneg _) ?_
    simpa only [pow_two] using variation_perturbation_bound hW (a := parameterDistance) (fun _ => norm_nonneg _) hLip J
  have hT (p : S × S) (J : Fin k → X) :
      ContDiff ℝ ∞ (fun z => ∑ i, (p.2.val i - p.1.val i) * v i p.1 z J) :=
    ContDiff.sum fun i _ => contDiff_const.mul ((hv i J).smooth p.1)
  have hs (p : S × S) (J : Fin k → X) : ContDiff ℝ ∞ (fun z => r p z J) :=
    ((hLip J).smooth p).sub (hT p J)
  have hL (p : S × S) (J : Fin k → X) :
      MemLp (fun z => r p z J) 2 (gibbsLaw (V p)) := by
    obtain ⟨_, _, he⟩ := hgibbs X (V p) c hc ((hU.smooth p.1).of_le (by simp)) (hH p.1)
    exact ((hLip J).memLp_two he p (norm_nonneg _)).sub
      (memLp_finsetSum _ fun i _ => ((hv i J).memLp_two he p.1 zero_le_one).const_mul' _)
  have heq (p : S × S) (z : X → ℝ) (J : Fin k → X) :
      hsOperator (V p) (r p) z J = g p z J := by
    change hsOperator (V p) (fun z J => D p z J - ∑ i, (p.2.val i - p.1.val i) * v i p.1 z J) z J = _
    rw [hsOperator_sub_tensor (fun J => (hLip J).smooth p) (hT p),
      hsOperator_sum_tensor (fun i J => contDiff_const.mul ((hv i J).smooth p.1))]
    have hdiff := hsOperator_affine_difference h₀.contDiff (fun i => (hW i).contDiff)
      p.1.val p.2.val (u p.2) z J
    have hδ : hsOperator (V p) (D p) z J =
        F p.2 z J - F p.1 z J -
          ∑ i, (p.2.val i - p.1.val i) * hsVariation (W i) (u p.2) z J := by
      unfold D
      rw [hsOperator_sub_tensor (fun J => (hu J).smooth p.2) (fun J => (hu J).smooth p.1)]
      have h₁ := hEq p.1 z J
      have h₂ := hEq p.2 z J
      change hsOperator (V p) (u p.1) z J = _ at h₁
      change hsOperator _ (u p.2) z J - hsOperator (V p) (u p.2) z J = _ at hdiff
      linarith only [h₁, h₂, hdiff]
    have hvEq' (i : I) :
        hsOperator (V p) (fun t J => (p.2.val i - p.1.val i) * v i p.1 t J) z J =
          (p.2.val i - p.1.val i) * (G i p.1 z J - hsVariation (W i) (u p.1) z J) := by
      rw [hsOperator_smul_tensor (fun J => (hv i J).smooth p.1)]
      exact congrArg (_ * ·) (hvEq i p.1 z J)
    change hsOperator (V p) (D p) z J - _ = _
    simp only [hδ, hvEq']
    have hvar (i : I) : hsVariation (W i) (D p) z J =
        hsVariation (W i) (u p.2) z J - hsVariation (W i) (u p.1) z J :=
      hsVariation_sub (fun J => (hu J).smooth p.2) (fun J => (hu J).smooth p.1) z J
    simp only [g, parameterResidual, hvar, mul_sub, Finset.sum_sub_distrib]
    ring
  exact fieldFamily_of_equation hinv hgibbs (hU.pullback Prod.fst) hc
    (fun p => hH p.1) (fun _ => sq_nonneg _) hk hs hL heq hg

end Phi44.Proofs.SmoothContCont
