module

public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.Forms.Maxwell
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Taylor.Taylor10

/-!
# Forms: the form `(K̃_i)'` has the class (e.class), the point symmetries and Maxwell coefficient one
-/

public section

noncomputable section

namespace YMFlow.M1.Forms

open YMFlow
open scoped ENNReal

/-- Statements 4.9(ii),(iii) and 4.6 for `L'`, `L` with the properties of Statement 7.1(i). -/
theorem prime_facts (hQ : _root_.YMFlow.Quadratic.Stmt) (p : BlockParams) {η ν c C : ℝ} (hc : 0 < c)
    (hB : ∀ Kf : Kern, InClass η ν Kf → _root_.YMFlow.Fluctuation.Body p η ν c C Kf)
    {L : Kern} (hL : _root_.YMFlow.Forms.ClassI η ν L) :
    InClass c c (L.prime p) ∧ (L.prime p).SymInv ∧ (L.prime p).HasMaxwell 1 := by
  obtain ⟨hcls, hcub, hsym, hmax⟩ := hL
  have hBody := hB L hcls
  obtain ⟨-, hcls', hcub'⟩ := hBody.2.1
  have hcub'' := hcub' hcub
  have hsym' : (L.prime p).SymInv := hBody.2.2.1.2.2.1 hsym
  have hcg : (L.prime p).VanishesOnGrad := Lib.Taylor.cls_vanishesOnGrad hcls' hc
  obtain ⟨⟨CQ, hCQ, hq⟩, hq2⟩ := hQ
  obtain ⟨Cν, hCν, hqν⟩ := hq2 c hc
  have hnorm : (L.prime p).norm4 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hqν (L.prime p))
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcls'.wnorm_le
  obtain ⟨⟨π, hπ⟩, -⟩ := hq (L.prime p) hcls'.isSymm hcls'.transInv hsym' hcg hnorm
  have h1 : π = 1 := maxwell_eq_one hπ hcub''
  subst h1
  exact ⟨hcls', hsym', hπ⟩

end YMFlow.M1.Forms
