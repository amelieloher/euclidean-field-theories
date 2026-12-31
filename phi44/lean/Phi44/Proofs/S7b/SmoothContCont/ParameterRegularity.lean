module

public import Phi44.Proofs.S7b.SmoothContCont.ParameterEstimates
import Phi44.Proofs.S7b.SmoothContCont.ForcedSolution
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity in every mixture parameter for the classical solution
of the transfer equation in paper lines 1597–1599. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

variable {X : Type} [Fintype X] [DecidableEq X] {I : Type*} [Fintype I] {S : Set (I → ℝ)}
variable {k : ℕ}

private theorem hsVariation_parameterJet {W : (X → ℝ) → ℝ} (hW : HasBoundedHigherDerivs W)
    {u : S → (X → ℝ) → (Fin k → X) → ℝ} {n : ℕ}
    (hu : ∀ J, ParameterJet (fun p z => u p z J) n) (J : Fin k → X) :
    ParameterJet (fun p z => hsVariation W (u p) z J) n := by
  have h := uniformPotential_const Unit hW
  have hg (x : X) : FieldFamily (fun _ : Unit => 1) (fun _ => sitePartial x W) :=
    ⟨fun _ => contDiff_sitePartial x hW.contDiff, fun n => h.gradientJet n x⟩
  have hH (x y : X) : FieldFamily (fun _ : Unit => 1) (fun _ => sitePartial x (sitePartial y W)) :=
    ⟨fun _ => contDiff_sitePartial x (contDiff_sitePartial y hW.contDiff), fun n => h.hessianJet n x y⟩
  apply ParameterJet.add
  · exact ParameterJet.sum _ fun x _ => ((hu J).fieldPartial x).mulField (hg x)
  · exact ParameterJet.sum _ fun j _ => ParameterJet.sum _ fun x _ =>
      (hu (Function.update J j x)).mulField (hH (J j) x)

/-- Affine perturbations preserve the quantitative parameter regularity
of smooth polynomially bounded data. -/
public theorem parameterJet_of_equation
    (hinv : HSInverse.ExistsUnique.Stmt) (hgibbs : GibbsLaw.ExpMoments.Stmt)
    {W₀ : (X → ℝ) → ℝ} {W : I → (X → ℝ) → ℝ}
    (h₀ : HasBoundedHigherDerivs W₀) (hW : ∀ i, HasBoundedHigherDerivs (W i))
    (hU : UniformPotential (fun p : S => affinePotential W₀ W p.val))
    {c : ℝ} (hc : 0 < c) (hH : ∀ p : S, HessianGE c (affinePotential W₀ W p.val))
    (hk : 0 < k) {u F : S → (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ p J, ContDiff ℝ ∞ fun z => u p z J)
    (hL : ∀ p J, MemLp (fun z => u p z J) 2 (gibbsLaw (affinePotential W₀ W p.val)))
    (hEq : ∀ p z J, hsOperator (affinePotential W₀ W p.val) (u p) z J = F p z J)
    {n : ℕ} (hF : ∀ J, ParameterJet (fun p z => F p z J) n) :
    ∀ J, ParameterJet (fun p z => u p z J) n := by
  classical
  have hf {u F : S → (X → ℝ) → (Fin k → X) → ℝ} {n : ℕ}
      (hu : ∀ p J, ContDiff ℝ ∞ fun z => u p z J)
      (hL : ∀ p J, MemLp (fun z => u p z J) 2 (gibbsLaw (affinePotential W₀ W p.val)))
      (hEq : ∀ p z J, hsOperator (affinePotential W₀ W p.val) (u p) z J = F p z J)
      (hF : ∀ J, ParameterJet (fun p z => F p z J) n) (J : Fin k → X) :
      FieldFamily (fun _ => 1) (fun p z => u p z J) :=
    fieldFamily_of_equation hinv hgibbs hU hc hH (fun _ => zero_le_one) hk hu hL hEq
      (fun J => (hF J).field) J
  have hlip {u F : S → (X → ℝ) → (Fin k → X) → ℝ} {n : ℕ}
      (hu : ∀ p J, ContDiff ℝ ∞ fun z => u p z J)
      (hL : ∀ p J, MemLp (fun z => u p z J) 2 (gibbsLaw (affinePotential W₀ W p.val)))
      (hEq : ∀ p z J, hsOperator (affinePotential W₀ W p.val) (u p) z J = F p z J)
      (hF : ∀ J, ParameterJet (fun p z => F p z J) n) (J : Fin k → X) :
      FieldFamily parameterDistance (fun p z => u p.2 z J - u p.1 z J) :=
    parameter_lipschitz_of_equation hinv hgibbs h₀ hW hU hc hH hk (hf hu hL hEq hF) hEq
      (fun J => (hF J).lipschitz) J
  induction n generalizing u F with
  | zero => exact fun J => ⟨hf hu hL hEq hF J, hlip hu hL hEq hF J⟩
  | succ n ih =>
    have hlow := ih hu hL hEq (fun J => (hF J).lower)
    have hdata (J : Fin k → X) := (hF J).2.2
    choose V hV hRem using hdata
    let G (i : I) (p : S) (z : X → ℝ) (J : Fin k → X) := V J i p z
    let K (i : I) (p : S) (z : X → ℝ) (J : Fin k → X) :=
      G i p z J - hsVariation (W i) (u p) z J
    have hK (i : I) (J : Fin k → X) : ParameterJet (fun p z => K i p z J) n :=
      (hV J i).sub (hsVariation_parameterJet (hW i) hlow J)
    have exists_derivative (i : I) (p : S) :
        ∃ v : (X → ℝ) → (Fin k → X) → ℝ, (∀ J, ContDiff ℝ ∞ fun z => v z J) ∧
          (∀ J, MemLp (fun z => v z J) 2 (gibbsLaw (affinePotential W₀ W p.val))) ∧
          ∀ z J, hsOperator (affinePotential W₀ W p.val) v z J = K i p z J := by
      obtain ⟨_, _, he⟩ := hgibbs X _ c hc ((hU.smooth p).of_le (by simp)) (hH p)
      exact exists_smooth_solution hinv hc (hU.hasBoundedHigherDerivs p) (hH p) hk
        (fun J => (hK i J).field.smooth p) (fun J => (hK i J).field.memLp_two he p zero_le_one)
    choose v hv hVL hvEq using exists_derivative
    have hVreg (i : I) := ih (hv i) (hVL i) (hvEq i) (hK i)
    have ht := parameter_taylor_of_equation hinv hgibbs h₀ hW hU hc hH hk
      (hf hu hL hEq hF) (fun i J => (hVreg i J).field) (hlip hu hL hEq hF) hEq hvEq hRem
    exact fun J => ⟨hf hu hL hEq hF J, hlip hu hL hEq hF J,
      fun i p z => v i p z J, fun i => hVreg i J, ht J⟩

end Phi44.Proofs.SmoothContCont
