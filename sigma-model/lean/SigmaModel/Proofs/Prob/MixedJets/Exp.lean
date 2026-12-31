module

public import SigmaModel.Proofs.Prob.MixedJets.Basic
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Insert
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Exponential mixed jets

ProbMixedExp, P2:L2223–2226. The insertion recurrence is
`Bg.Cumulants.partitionProducts_insert` from Paper 1.
-/

public section

open Finset Filter
open scoped Topology

namespace SigmaModel.ProbMixedJets

variable {J : Type*} [Fintype J] [LinearOrder J]

private theorem partitionProducts_axis {s : Finset J} {a : J}
    {f : (J → ℝ) → ℝ} {x : J → ℝ}
    (ha : ∀ j ∈ s, a < j) (hf : ContDiffAt ℝ (s.card + 1 : ℕ) f x) :
    HasDerivAt (fun t : ℝ => ∑ P : Finpartition s,
      ∏ b ∈ P.parts, probMixedJet b f (x + t • Pi.single a 1))
      (∑ P : Finpartition s, ∑ b ∈ P.parts, probMixedJet (insert a b) f x *
        ∏ c ∈ P.parts.erase b, probMixedJet c f x) 0 := by
  apply HasDerivAt.fun_sum
  intro P _
  have hb (b : Finset J) (h : b ∈ P.parts) :=
    mixedJet_axis (s := b) (a := a) (fun j hj => ha j (P.le h hj))
      (hf.of_le (by exact_mod_cast (Nat.add_le_add_right (card_le_card (P.le h)) 1)))
  have hd := HasDerivAt.fun_finsetProd (u := P.parts) hb
  simpa only [zero_smul, add_zero, smul_eq_mul, mul_comm] using hd

private theorem exp_axis {s : Finset J} {a : J} {f : (J → ℝ) → ℝ} {x : J → ℝ}
    (ha : ∀ j ∈ s, a < j) (hf : ContDiffAt ℝ (s.card + 1 : ℕ) f x) :
    HasDerivAt (fun t : ℝ => Real.exp (f (x + t • Pi.single a 1)) *
      ∑ P : Finpartition s, ∏ b ∈ P.parts, probMixedJet b f (x + t • Pi.single a 1))
      (Real.exp (f x) * ∑ P : Finpartition (insert a s), ∏ b ∈ P.parts,
        probMixedJet b f x) 0 := by
  have han : a ∉ s := fun h => lt_irrefl a (ha a h)
  have hf1 : ContDiffAt ℝ ((∅ : Finset J).card + 1 : ℕ) f x :=
    hf.of_le (by simp)
  have h := mixedJet_axis (s := ∅) (a := a) (by simp) hf1
  simp only [mixedJet_empty, insert_empty] at h
  have hd := h.exp.mul (partitionProducts_axis ha hf)
  rw [Bg.Cumulants.partitionProducts_insert han]
  convert hd using 1
  simp only [zero_smul, add_zero]
  ring

private theorem exp_formula (s : Finset J) (f : (J → ℝ) → ℝ) (x : J → ℝ)
    (hf : ContDiffAt ℝ s.card f x) :
    probMixedJet s (Real.exp ∘ f) x =
      Real.exp (f x) * ∑ P : Finpartition s, ∏ b ∈ P.parts, probMixedJet b f x := by
  induction s using Finset.induction_on_min generalizing x with
  | empty =>
    let _ : Unique (Finpartition (∅ : Finset J)) :=
      inferInstanceAs (Unique (Finpartition (⊥ : Finset J)))
    simp [mixedJet_empty, Finpartition.parts_eq_empty_iff.mpr rfl]
  | insert a s ha ih =>
    have han : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem han] at hf
    have hg : ContDiffAt ℝ (s.card + 1 : ℕ) (Real.exp ∘ f) x :=
      Real.contDiff_exp.contDiffAt.comp x hf
    have h := mixedJet_axis ha hg
    have hline : ContinuousAt (fun t : ℝ => x + t • Pi.single a (1 : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ s.card f y :=
      (hf.of_le (by exact_mod_cast Nat.le_succ s.card)).eventually (by simp)
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ s.card f (x + t • Pi.single a 1) :=
      hline.tendsto.eventually (by simpa only [zero_smul, add_zero] using hn)
    have he : (fun t : ℝ => probMixedJet s (Real.exp ∘ f) (x + t • Pi.single a 1))
        =ᶠ[𝓝 0] (fun t => Real.exp (f (x + t • Pi.single a 1)) *
          ∑ P : Finpartition s, ∏ b ∈ P.parts, probMixedJet b f (x + t • Pi.single a 1)) := by
      filter_upwards [hnear] with t ht
      exact ih _ ht
    exact (he.hasDerivAt_iff.mp h).unique (exp_axis ha hf)

end SigmaModel.ProbMixedJets

namespace SigmaModel

theorem ProbMixedExp.proof : ProbMixedExp.Stmt := by
  intro J _ _ s f x hf
  exact ProbMixedJets.exp_formula s f x hf

end SigmaModel

