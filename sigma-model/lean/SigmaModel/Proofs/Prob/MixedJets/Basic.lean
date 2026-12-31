module

public import SigmaModel.Statements.Prob.Calculus
import Mathlib.Order.Fin.Tuple
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Adjoining the least label of a mixed jet

P2:L2220–2227, L2293–2296. Differentiation of the increasing enumeration.
-/

public section

open Finset Filter
open scoped Topology

namespace SigmaModel.ProbMixedJets

variable {J : Type*} [Fintype J] [LinearOrder J]

@[simp] theorem mixedJet_empty (f : (J → ℝ) → ℝ) (x : J → ℝ) :
    probMixedJet ∅ f x = f x := by
  unfold probMixedJet
  exact iteratedFDeriv_zero_apply _

private theorem mixedJet_card (s : Finset J) (f : (J → ℝ) → ℝ) (x : J → ℝ)
    {n : ℕ} (h : s.card = n) :
    probMixedJet s f x =
      iteratedFDeriv ℝ n f x (fun i => Pi.single (s.orderEmbOfFin h i) 1) := by
  subst n
  rfl

omit [Fintype J] in
private theorem orderEmb_insert_min {s : Finset J} {a : J}
    (ha : ∀ j ∈ s, a < j) (hn : (insert a s).card = s.card + 1) :
    (↑((insert a s).orderEmbOfFin hn) : Fin (s.card + 1) → J) =
      Fin.cons a (s.orderEmbOfFin rfl) := by
  symm
  apply orderEmbOfFin_unique hn
  · intro i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp
  · rw [Fin.strictMono_cons]
    exact ⟨fun i => ha _ (by simp), (s.orderEmbOfFin rfl).strictMono⟩

/-- Differentiation along a coordinate line adjoins a new least label. -/
theorem mixedJet_axis {s : Finset J} {a : J} {f : (J → ℝ) → ℝ} {x : J → ℝ}
    (ha : ∀ j ∈ s, a < j) (hf : ContDiffAt ℝ (s.card + 1 : ℕ) f x) :
    HasDerivAt (fun t : ℝ => probMixedJet s f (x + t • Pi.single a 1))
      (probMixedJet (insert a s) f x) 0 := by
  have hnot : a ∉ s := fun h => (lt_irrefl a) (ha _ h)
  have hn := card_insert_of_notMem hnot
  let v : Fin (s.card + 1) → J → ℝ :=
    fun i => Pi.single ((insert a s).orderEmbOfFin hn i) 1
  have hv0 : v 0 = Pi.single a 1 := by
    simp [v, orderEmb_insert_min ha hn]
  have hvt : Fin.tail v = fun i => Pi.single (s.orderEmbOfFin rfl i) 1 := by
    funext i
    simp [v, Fin.tail, orderEmb_insert_min ha hn]
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ s.card f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by
      exact_mod_cast (show 1 + s.card ≤ s.card + 1 by omega))).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single a 1) (Pi.single a 1) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (𝕜' := ℝ) (Pi.single a (1 : ℝ))).const_add x
  rw [mixedJet_card _ _ _ hn]
  change HasDerivAt _ (iteratedFDeriv ℝ (s.card + 1) f x v) 0
  rw [hd.iteratedFDeriv_succ_apply_left', hv0, hvt]
  exact (hd.continuousMultilinear_apply_const _).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)

end SigmaModel.ProbMixedJets
