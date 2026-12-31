module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The transfer equation differentiated in a field coordinate, as in
paper lines 1588–1591. -/

open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem partial_add (i : X) {f g : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sitePartial i (fun z => f z + g z) = fun z => sitePartial i f z + sitePartial i g z := by
  funext z
  unfold sitePartial
  rw [fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

private theorem partial_sub (i : X) {f g : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sitePartial i (fun z => f z - g z) = fun z => sitePartial i f z - sitePartial i g z := by
  funext z
  unfold sitePartial
  rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

private theorem partial_sum {A : Type*} [Fintype A] (i : X)
    {f : A → (X → ℝ) → ℝ} (hf : ∀ a, ContDiff ℝ ∞ (f a)) :
    sitePartial i (fun z => ∑ a, f a z) = fun z => ∑ a, sitePartial i (f a) z := by
  funext z
  unfold sitePartial
  rw [fderiv_fun_sum (fun a _ => (hf a).differentiable (by simp) z)]
  simp only [sum_apply]

private theorem partial_comm (i j : X) {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    sitePartial i (sitePartial j f) = sitePartial j (sitePartial i f) := by
  funext z
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  rw [gibbs_secondPartial hf₂, gibbs_secondPartial hf₂]
  exact hf₂.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

/-- The field gradient of a tensor, with the new index in the first slot. -/
@[expose] public noncomputable def tensorGradient {k : ℕ}
    (u : (X → ℝ) → (Fin k → X) → ℝ) (z : X → ℝ) (I : Fin (k + 1) → X) : ℝ :=
  sitePartial (I 0) (fun t => u t (Fin.tail I)) z

/-- The extra zeroth-order term on differentiating the Hessian slots. -/
@[expose] public noncomputable def tensorThirdTerm {k : ℕ}
    (W : (X → ℝ) → ℝ) (u : (X → ℝ) → (Fin k → X) → ℝ)
    (z : X → ℝ) (I : Fin (k + 1) → X) : ℝ :=
  ∑ j : Fin k, ∑ x, sitePartial (I 0) (sitePartial (I j.succ) (sitePartial x W)) z *
    u z (Function.update (Fin.tail I) j x)

/-- A field derivative adds a Hessian slot. The remaining commutator
differentiates the Hessian coefficients in the old slots. -/
public theorem hsOperator_tensorGradient {k : ℕ}
    {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W)
    {u : (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ I, ContDiff ℝ ∞ fun z => u z I) (z : X → ℝ) (I : Fin (k + 1) → X) :
    hsOperator W (tensorGradient u) z I =
      tensorGradient (hsOperator W u) z I - tensorThirdTerm W u z I := by
  let i := I 0
  let J := Fin.tail I
  have hI : Fin.cons i J = I := Fin.cons_self_tail _
  have hx (x : X) := contDiff_sitePartial x hW
  have hy (K : Fin k → X) (x : X) := contDiff_sitePartial x (hu K)
  have hyy (K : Fin k → X) (x : X) := contDiff_sitePartial x (hy K x)
  have hfirst (x : X) :
      sitePartial i (fun t => sitePartial x W t * sitePartial x (fun y => u y J) t -
        sitePartial x (sitePartial x fun y => u y J) t) z =
        sitePartial x W z * sitePartial x (fun t => tensorGradient u t I) z -
          sitePartial x (sitePartial x fun t => tensorGradient u t I) z +
        sitePartial i (sitePartial x W) z * sitePartial x (fun t => u t J) z := by
    rw [partial_sub i ((hx x).mul (hy J x)) (hyy J x),
      hs_sitePartial_mul (hx x) (hy J x)]
    dsimp only [tensorGradient]
    rw [partial_comm i x (hy J x), partial_comm i x (hu J)]
    ring
  have hsecond (j : Fin k) (x : X) :
      sitePartial i (fun t => sitePartial (J j) (sitePartial x W) t *
        u t (Function.update J j x)) z =
        sitePartial (I j.succ) (sitePartial x W) z *
          tensorGradient u z (Function.update I j.succ x) +
        sitePartial i (sitePartial (I j.succ) (sitePartial x W)) z *
          u z (Function.update J j x) := by
    rw [hs_sitePartial_mul (contDiff_sitePartial (J j) (hx x)) (hu _)]
    rw [← hI, ← Fin.cons_update]
    simp only [tensorGradient, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, J]
    ring
  have hdriftSlot (x : X) :
      tensorGradient u z (Function.update I 0 x) = sitePartial x (fun t => u t J) z := by
    rw [← hI, Fin.update_cons_zero]
    simp [tensorGradient]
  change _ = sitePartial i (fun t => hsOperator W u t J) z - _
  unfold hsOperator
  rw [partial_add i
      (ContDiff.sum fun x _ => ((hx x).mul (hy J x)).sub (hyy J x))
      (ContDiff.sum fun j _ => ContDiff.sum fun x _ =>
        (contDiff_sitePartial (J j) (hx x)).mul (hu _)),
    partial_sum i (fun x => ((hx x).mul (hy J x)).sub (hyy J x)),
    partial_sum i (fun j => ContDiff.sum fun x _ =>
      (contDiff_sitePartial (J j) (hx x)).mul (hu _))]
  have hslot (j : Fin k) :
      sitePartial i (fun t => ∑ x, sitePartial (J j) (sitePartial x W) t *
          u t (Function.update J j x)) z =
        ∑ x, (sitePartial (I j.succ) (sitePartial x W) z *
          tensorGradient u z (Function.update I j.succ x) +
        sitePartial i (sitePartial (I j.succ) (sitePartial x W)) z *
          u z (Function.update J j x)) := by
    rw [partial_sum i (fun x => (contDiff_sitePartial (J j) (hx x)).mul (hu _))]
    exact Finset.sum_congr rfl fun x _ => hsecond j x
  simp only [hfirst, hslot, tensorThirdTerm, Fin.sum_univ_succ, hdriftSlot, Finset.sum_add_distrib]
  change _ = _
  ring

end Phi44.Proofs.SmoothContCont
