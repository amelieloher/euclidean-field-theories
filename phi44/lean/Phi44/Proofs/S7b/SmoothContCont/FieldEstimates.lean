module

public import Phi44.Proofs.S7b.SmoothContCont.FieldEquation
public import Phi44.Proofs.S7b.SmoothContCont.Potential
import Phi44.Proofs.S7b.SmoothContCont.Bounds
import Phi44.Proofs.S7b.SmoothContCont.Energy
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Locally uniform bounds on every field derivative of a classical solution
of the transfer equation in paper lines 1588–1591. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.SmoothContCont

open TransferRegularity

variable {P : Type*} {X : Type} [Fintype X] [DecidableEq X]

/-- The field estimates preserve the amplitude of the forcing at each parameter. -/
public theorem fieldJet_of_equation
    (hinv : HSInverse.ExistsUnique.Stmt) (hgibbs : GibbsLaw.ExpMoments.Stmt)
    {W : P → (X → ℝ) → ℝ} (hW : UniformPotential W) {c : ℝ} (hc : 0 < c)
    (hH : ∀ p, HessianGE c (W p)) {a : P → ℝ} (ha : ∀ p, 0 ≤ a p)
    (n : ℕ) {k : ℕ} (hk : 0 < k)
    {u F : P → (X → ℝ) → (Fin k → X) → ℝ}
    (hu : ∀ p I, ContDiff ℝ ∞ fun z => u p z I)
    (hF : ∀ p I, ContDiff ℝ ∞ fun z => F p z I)
    (hL : ∀ p I, MemLp (fun z => u p z I) 2 (gibbsLaw (W p)))
    (hEq : ∀ p z I, hsOperator (W p) (u p) z I = F p z I)
    (hb : ∀ I, FieldJet a (fun p z => F p z I) n) :
    ∀ I, FieldJet a (fun p z => u p z I) n := by
  obtain ⟨D, hD, hOrigin⟩ := hW.origin
  let R : ℝ := Fintype.card X * (D ^ 2 / (4 * c))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hDrift (p : P) := radial_drift_bound (hW.smooth p) (hH p) hc (hOrigin p)
  have hμ (p : P) := hgibbs X (W p) c hc ((hW.smooth p).of_le (by simp)) (hH p)
  have hvalue {k : ℕ} (hk : 0 < k)
      {u F : P → (X → ℝ) → (Fin k → X) → ℝ}
      (hu : ∀ p I, ContDiff ℝ ∞ fun z => u p z I)
      (hF : ∀ p I, ContDiff ℝ ∞ fun z => F p z I)
      (hL : ∀ p I, MemLp (fun z => u p z I) 2 (gibbsLaw (W p)))
      (hEq : ∀ p z I, hsOperator (W p) (u p) z I = F p z I)
      (hb : ∀ I, FieldEnvelope a (fun p z => F p z I)) :
      ∀ I, FieldEnvelope a (fun p z => u p z I) := by
    obtain ⟨B, N, hB, hforce⟩ := FieldEnvelope.uniform ha hb
    obtain ⟨C, hC, hbound⟩ := tensor_polynomial_bound (X := X) hinv hgibbs hc hR k hk N
    exact fun I => ⟨C * B, 2 * N, mul_nonneg hC hB, fun p z => by
      rw [mul_assoc C B]
      exact hbound (hW.hasBoundedHigherDerivs p) (hH p) (hDrift p)
        (mul_nonneg hB (ha p)) (hu p) (fun I' => (hF p I').continuous)
        (hL p) (hEq p) (hforce p) z I⟩
  induction n generalizing k with
  | zero => exact hvalue hk hu hF hL hEq hb
  | succ n ih =>
    have hlow := ih hk hu hF hL hEq (fun I => (hb I).lower)
    let v (p : P) := tensorGradient (u p)
    let G (p : P) (z : X → ℝ) (I : Fin (k + 1) → X) :=
      tensorGradient (F p) z I - tensorThirdTerm (W p) (u p) z I
    have hv (p : P) (I : Fin (k + 1) → X) : ContDiff ℝ ∞ (fun z => v p z I) :=
      contDiff_sitePartial _ (hu p _)
    have hGs (p : P) (I : Fin (k + 1) → X) :
        ContDiff ℝ ∞ (fun z => tensorThirdTerm (W p) (u p) z I) :=
      ContDiff.sum fun j _ => ContDiff.sum fun x _ =>
        (contDiff_sitePartial _ (contDiff_sitePartial _ (contDiff_sitePartial _ (hW.smooth p)))).mul
          (hu p _)
    have hG (p : P) (I : Fin (k + 1) → X) : ContDiff ℝ ∞ (fun z => G p z I) :=
      (contDiff_sitePartial _ (hF p _)).sub (hGs p I)
    have hGeq (p z I) : hsOperator (W p) (v p) z I = G p z I := by
      rw [hsOperator_tensorGradient (hW.smooth p) (hu p)]
      congr
      exact funext (fun z => funext (hEq p z))
    have hGL (p : P) (I : Fin k → X) :
        MemLp (scalarGenerator (W p) (fun z => u p z I)) 2 (gibbsLaw (W p)) := by
      let S (p : P) (z : X → ℝ) := ∑ j : Fin k, ∑ x,
        sitePartial (I j) (sitePartial x (W p)) z * u p z (Function.update I j x)
      have hs (p : P) : ContDiff ℝ ∞ (S p) := ContDiff.sum fun j _ => ContDiff.sum fun x _ =>
        (contDiff_sitePartial _ (contDiff_sitePartial _ (hW.smooth p))).mul (hu p _)
      have hbS : FieldJet a S 0 := by
        apply FieldJet.sum _ ha (fun j _ p => ContDiff.sum fun x _ =>
          (contDiff_sitePartial _ (contDiff_sitePartial _ (hW.smooth p))).mul (hu p _))
        intro j _
        apply FieldJet.sum _ ha (fun x _ p =>
          (contDiff_sitePartial _ (contDiff_sitePartial _ (hW.smooth p))).mul (hu p _))
        intro x _
        simpa only [one_mul] using FieldJet.mul (fun _ => zero_le_one) ha
          (fun p => contDiff_sitePartial _ (contDiff_sitePartial _ (hW.smooth p))) (fun p => hu p _)
          (hW.hessianJet 0 (I j) x) ((hlow (Function.update I j x)).value : FieldJet a _ 0)
      have hlp (f : P → (X → ℝ) → ℝ) (hf : Continuous (f p)) (h : FieldEnvelope a f) :
          MemLp (f p) 2 (gibbsLaw (W p)) := by
        obtain ⟨B, N, hB, hbf⟩ := h
        exact memLp_polynomial (hμ p).2.2 hf.aestronglyMeasurable 2 (by decide)
          (mul_nonneg hB (ha p)) N (hbf p)
      have he : scalarGenerator (W p) (fun z => u p z I) = fun z => F p z I - S p z := by
        funext z
        have h := hEq p z I
        change scalarGenerator (W p) (fun z => u p z I) z + S p z = _ at h
        exact eq_sub_of_add_eq h
      rw [he]
      exact (hlp _ (hF p I).continuous (hb I).value).sub (hlp _ (hs p).continuous hbS)
    have hvL (p : P) (I : Fin (k + 1) → X) :
        MemLp (fun z => v p z I) 2 (gibbsLaw (W p)) :=
      memLp_partial_of_generator (hμ p).2.1 (hW.smooth p) (hu p _) (hL p _) (hGL p _) _
    have hbG (I : Fin (k + 1) → X) : FieldJet a (fun p z => G p z I) n := by
      have hsum : FieldJet a (fun p z => tensorThirdTerm (W p) (u p) z I) n := by
        apply FieldJet.sum _ ha (fun j _ p => ContDiff.sum fun x _ =>
          (contDiff_sitePartial _ (contDiff_sitePartial _ (contDiff_sitePartial _ (hW.smooth p)))).mul (hu p _))
        intro j _
        apply FieldJet.sum _ ha (fun x _ p =>
          (contDiff_sitePartial _ (contDiff_sitePartial _ (contDiff_sitePartial _ (hW.smooth p)))).mul (hu p _))
        intro x _
        simpa only [one_mul] using FieldJet.mul (fun _ => zero_le_one) ha
          (fun p => contDiff_sitePartial _ (contDiff_sitePartial _ (contDiff_sitePartial _ (hW.smooth p))))
          (fun p => hu p _) (hW.thirdJet n (I 0) (I j.succ) x)
          (hlow (Function.update (Fin.tail I) j x))
      exact FieldJet.add ha (fun p => contDiff_sitePartial _ (hF p _)) (fun p => (hGs p I).neg)
        ((hb (Fin.tail I)).2 (I 0)) hsum.neg
    have hvJet := ih (Nat.zero_lt_succ k) hv hG hvL hGeq hbG
    exact fun I => ⟨(hlow I).value, fun x => by
      simpa only [v, tensorGradient, Fin.cons_zero, Fin.tail_cons] using hvJet (Fin.cons x I)⟩

end Phi44.Proofs.SmoothContCont
