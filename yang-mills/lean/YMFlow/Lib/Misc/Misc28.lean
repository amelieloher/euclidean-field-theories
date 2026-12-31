module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Resolvent.Resolvent07
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus07

/-!
# YMFlow.Lib.Misc.Misc28

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Spin.Ord1a`
- `YMFlow.M3.Proofs.Ward.OneS`
- `YMFlow.M3.Proofs.Ward.OneP`
- `YMFlow.M3.Proofs.Ward.InvG`
- `YMFlow.M3.Proofs.Ward.Inv3`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.LocalTerms YMFlow.M3
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem mem_Sx_iff {x : Pt ℤ} {f : Link ℤ} : f ∈ YMFlow.Lib.Misc.sL x ↔ f.1 = x ∨ f.tgt = x := by
  refine ⟨fun h => ?_, YMFlow.Lib.Taylor.mem_Sx⟩
  unfold YMFlow.Lib.Misc.sL at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    exact Or.inl rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr (by simp [Link.tgt])

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem finite_linksAt (k : Link ℤ) : {x | k ∈ YMFlow.Lib.Misc.sL x}.Finite := by
  refine (Set.toFinite ({k.1, k.tgt} : Set (Pt ℤ))).subset fun x hx => ?_
  rcases YMFlow.Lib.Misc.mem_Sx_iff.1 hx with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem phi_eq_zero_of_disjoint (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) {S : Finset (Link ℤ)}
    {A : Field ℤ (Lie N)} (hA : ∀ e ∉ S, A e = 0) (p : Pt ℤ × Finset (Link ℤ))
    (hp : ∀ e ∈ S, e ∉ shiftLinks p.1 p.2) (s : ℝ) : YMFlow.Lib.Series.phi W U A p s = 0 := by
  unfold YMFlow.Lib.Series.phi
  rw [sub_eq_zero]
  apply YMFlow.Lib.Torus.dependsOn_shift (W.dep p.2) p.1
  intro f hf
  have hf' : f ∉ S := fun h => hp f h hf
  simp [expMul, hA f hf', YMFlow.Lib.SUChart.expSU_zero']

/-- `A^ι_f = -A_{ιf}`. -/
def invA (A : Field ℤ (Lie N)) : Field ℤ (Lie N) := fun f => -A (YMFlow.Lib.Torus.flipLink f)

theorem invA_add (A B : Field ℤ (Lie N)) : invA (A + B) = invA A + invA B := by
  funext f; simp only [invA, Pi.add_apply, neg_add]

theorem invA_smul (r : ℝ) (A : Field ℤ (Lie N)) : invA (r • A) = r • invA A := by
  funext f; simp only [invA, Pi.smul_apply, smul_neg]

theorem invA_neg (A : Field ℤ (Lie N)) : invA (-A) = -invA A := by
  funext f; simp only [invA, Pi.neg_apply]

theorem invA_sub (A B : Field ℤ (Lie N)) : invA (A - B) = invA A - invA B := by
  rw [sub_eq_add_neg, invA_add, invA_neg, ← sub_eq_add_neg]

theorem invA_atLink (e : Link ℤ) (Y : Lie N) : invA (atLink e Y) = atLink (YMFlow.Lib.Torus.flipLink e) (-Y) := by
  funext f
  simp only [invA, atLink]
  by_cases h : f = YMFlow.Lib.Torus.flipLink e
  · subst h; simp [YMFlow.Lib.Resolvent.linkInv_linkInv]
  · have h' : YMFlow.Lib.Torus.flipLink f ≠ e := fun h'' => h (by rw [← h'', YMFlow.Lib.Resolvent.linkInv_linkInv])
    simp [h, h']

end YMFlow.Lib.Misc
