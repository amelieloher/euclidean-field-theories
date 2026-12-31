module

public import Phi44.Proofs.S7b.SmoothContCont.Potential
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The affine variation of the transfer operator in paper lines 1597–1599. -/

open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

variable {X P : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

/-- The part of the transfer operator linear in the potential. -/
@[expose] public noncomputable def hsVariation (W : (X → ℝ) → ℝ)
    (u : (X → ℝ) → (Fin k → X) → ℝ) (z : X → ℝ) (I : Fin k → X) : ℝ :=
  (∑ x, sitePartial x W z * sitePartial x (fun t => u t I) z) +
    ∑ j, ∑ x, sitePartial (I j) (sitePartial x W) z * u z (Function.update I j x)

public theorem hsVariation_smooth {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W)
    {u : (X → ℝ) → (Fin k → X) → ℝ} (hu : ∀ I, ContDiff ℝ ∞ fun z => u z I) (I : Fin k → X) :
    ContDiff ℝ ∞ (fun z => hsVariation W u z I) :=
  (ContDiff.sum fun x _ => (contDiff_sitePartial x hW).mul (contDiff_sitePartial x (hu I))).add
    (ContDiff.sum fun j _ => ContDiff.sum fun x _ =>
      (contDiff_sitePartial (I j) (contDiff_sitePartial x hW)).mul (hu _))

private theorem partial_sub (i : X) {f g : (X → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sitePartial i (fun z => f z - g z) = fun z => sitePartial i f z - sitePartial i g z := by
  funext z
  unfold sitePartial
  rw [fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  rfl

private theorem partial_smul (i : X) (r : ℝ) {f : (X → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    sitePartial i (fun z => r * f z) = fun z => r * sitePartial i f z := by
  funext z
  rw [hs_sitePartial_mul contDiff_const hf]
  simp [sitePartial]

public theorem hsVariation_sub {W : (X → ℝ) → ℝ}
    {u v : (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ I, ContDiff ℝ ∞ fun z => u z I) (hv : ∀ I, ContDiff ℝ ∞ fun z => v z I)
    (z : X → ℝ) (I : Fin k → X) :
    hsVariation W (fun z I => u z I - v z I) z I = hsVariation W u z I - hsVariation W v z I := by
  simp only [hsVariation, partial_sub _ (hu I) (hv I), mul_sub, Finset.sum_sub_distrib]
  ring

public theorem hsOperator_sub_tensor {W : (X → ℝ) → ℝ}
    {u v : (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ I, ContDiff ℝ ∞ fun z => u z I) (hv : ∀ I, ContDiff ℝ ∞ fun z => v z I)
    (z : X → ℝ) (I : Fin k → X) :
    hsOperator W (fun z I => u z I - v z I) z I = hsOperator W u z I - hsOperator W v z I := by
  simp only [hsOperator, partial_sub _ (hu I) (hv I),
    partial_sub _ (contDiff_sitePartial _ (hu I)) (contDiff_sitePartial _ (hv I)),
    mul_sub, sub_sub_sub_comm, Finset.sum_sub_distrib]
  ring

public theorem hsOperator_smul_tensor {W : (X → ℝ) → ℝ}
    {u : (X → ℝ) → (Fin k → X) → ℝ} (hu : ∀ I, ContDiff ℝ ∞ fun z => u z I)
    (r : ℝ) (z : X → ℝ) (I : Fin k → X) :
    hsOperator W (fun z I => r * u z I) z I = r * hsOperator W u z I := by
  simp only [hsOperator, partial_smul _ r (hu I),
    partial_smul _ r (contDiff_sitePartial _ (hu I)), mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A potential perturbation costs one field derivative of the tensor. -/
public theorem hsVariation_fieldJet {W : P → (X → ℝ) → ℝ} (hW : UniformPotential W)
    {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    {u : P → (X → ℝ) → (Fin k → X) → ℝ} (hu : ∀ p I, ContDiff ℝ ∞ fun z => u p z I)
    {n : ℕ} (hj : ∀ I, FieldJet a (fun p z => u p z I) (n + 1)) (I : Fin k → X) :
    FieldJet a (fun p z => hsVariation (W p) (u p) z I) n := by
  apply FieldJet.add ha
    (fun p => ContDiff.sum fun x _ =>
      (contDiff_sitePartial x (hW.smooth p)).mul (contDiff_sitePartial x (hu p I)))
    (fun p => ContDiff.sum fun j _ => ContDiff.sum fun x _ =>
      (contDiff_sitePartial (I j) (contDiff_sitePartial x (hW.smooth p))).mul (hu p _))
  · apply FieldJet.sum _ ha (fun x _ p =>
      (contDiff_sitePartial x (hW.smooth p)).mul (contDiff_sitePartial x (hu p I)))
    intro x _
    simpa only [one_mul] using FieldJet.mul (fun _ => zero_le_one) ha
      (fun p => contDiff_sitePartial x (hW.smooth p)) (fun p => contDiff_sitePartial x (hu p I))
      (hW.gradientJet n x) ((hj I).2 x)
  · apply FieldJet.sum _ ha (fun j _ p => ContDiff.sum fun x _ =>
      (contDiff_sitePartial (I j) (contDiff_sitePartial x (hW.smooth p))).mul (hu p _))
    intro j _
    apply FieldJet.sum _ ha (fun x _ p =>
      (contDiff_sitePartial (I j) (contDiff_sitePartial x (hW.smooth p))).mul (hu p _))
    intro x _
    simpa only [one_mul] using FieldJet.mul (fun _ => zero_le_one) ha
      (fun p => contDiff_sitePartial (I j) (contDiff_sitePartial x (hW.smooth p))) (fun p => hu p _)
      (hW.hessianJet n (I j) x) ((hj _).lower)

public theorem uniformPotential_const (P : Type*) {W : (X → ℝ) → ℝ} (hW : HasBoundedHigherDerivs W) :
    UniformPotential (fun _ : P => W) := by
  refine ⟨fun _ => hW.contDiff, fun n hn => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hW.bounded n hn
    exact ⟨C, (norm_nonneg _).trans (hC 0), fun _ => hC⟩
  · exact ⟨∑ x, |sitePartial x W 0|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ x =>
      Finset.single_le_sum (fun y _ => abs_nonneg (sitePartial y W 0)) (Finset.mem_univ x)⟩

end Phi44.Proofs.SmoothContCont
