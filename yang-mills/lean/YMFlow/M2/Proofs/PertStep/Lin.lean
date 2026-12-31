module

public import YMFlow.Paper.Defs.S6
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.GaussStep
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep07
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Taylor.Taylor24

/-!
# x.pertstep, helper: linear combinations of families, local terms and forms

* `coverForm · l` is linear on the families of local terms (`coverSub`, copied from the M2 proof of
  l.actions, `Actions/Lin.lean`: `derivForm_add`, `derivForm_smul`, `GoodFam`, `coverSub`, `coverLin`,
  `cNorm_add_le`, `addLT`, `lowerLT`).
* Linear combinations of local terms (`exists_LT_comb`), with a multiple `smulLT`.
* The invariances and the weighted norm of forms are kept by linear combinations (`GoodF`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Additivity of the derivative forms (M2 `Actions/Lin.lean`) -/

/-! ## The submodule where `coverForm` is linear -/

/-- `coverForm` of a linear combination. -/
theorem coverForm_comb {ι : Type} {l : ℕ} (hl : 1 ≤ l) (s : Finset ι) (r : ι → ℝ) {a : Lib.OneStep.Fam N}
    {b : ι → Lib.OneStep.Fam N} (ha : a ∈ Lib.OneStep.coverSub N l) (hb : ∀ i ∈ s, b i ∈ Lib.OneStep.coverSub N l) :
    coverForm (a - ∑ i ∈ s, r i • b i) l hl = coverForm a l hl - ∑ i ∈ s, r i • coverForm (b i) l hl := by
  classical
  have hmem : ∀ t ⊆ s, ∑ i ∈ t, r i • b i ∈ Lib.OneStep.coverSub N l := fun t ht =>
    Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hb i (ht hi))
  have hsum : ∀ t ⊆ s, coverForm (∑ i ∈ t, r i • b i) l hl = ∑ i ∈ t, r i • coverForm (b i) l hl := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact Lib.OneStep.coverForm_zero hl
    | insert j t hj ih =>
      intro ht
      have hjs : j ∈ s := ht (Finset.mem_insert_self j t)
      have hts : t ⊆ s := fun x hx => ht (Finset.mem_insert_of_mem hx)
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        Lib.OneStep.coverForm_add hl (Submodule.smul_mem _ _ (hb j hjs)) (hmem t hts),
        Lib.OneStep.coverForm_smul hl _ (hb j hjs), ih hts]
  rw [Lib.OneStep.coverForm_sub hl ha (hmem s le_rfl), hsum s le_rfl]

/-! ## Local terms -/

/-- **Linear combinations of local terms** `a - Σ r_i b_i`. -/
theorem exists_LT_comb {ι : Type} (s : Finset ι) (r : ι → ℝ) (b : ι → Lib.OneStep.Fam N)
    (hb : ∀ i ∈ s, ∃ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalTerms N c Cj), W.a = b i)
    {c₀ : ℝ} {C₀ : ℕ → ℝ} (W₀ : LocalTerms N c₀ C₀) :
    ∃ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalTerms N c Cj), W.a = W₀.a - ∑ i ∈ s, r i • b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c₀, C₀, W₀, by simp⟩
  | insert j s hj ih =>
    obtain ⟨c₁, C₁, W₁, hW₁⟩ := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    obtain ⟨c₂, C₂, W₂, hW₂⟩ := hb j (Finset.mem_insert_self j s)
    let V₂ := Lib.Misc.smulLT (Lib.Misc.posLT W₂) (-r j)
    refine ⟨_, _, Lib.SUChart.addLT (Lib.Misc.posLT W₁) V₂ (fun _ => le_max_right _ _)
      (fun _ => mul_nonneg (norm_nonneg _) (le_max_right _ _)), ?_⟩
    show W₁.a + (-r j) • W₂.a = _
    rw [hW₁, hW₂, Finset.sum_insert hj, neg_smul]
    abel

/-! ## Forms -/

/-- The properties of the forms which l.actions asks for. -/
def GoodF {l : ℕ} (ν : ℝ) (F : Form N l) : Prop :=
  F.IsSymm ∧ F.TransInv ∧ F.SymInv ∧ F.ConjInv ∧ F.wnorm ν ≠ ⊤

theorem goodF_add {l : ℕ} {ν : ℝ} {F G : Form N l} (hF : GoodF ν F) (hG : GoodF ν G) :
    GoodF ν (F + G) := by
  obtain ⟨hF1, hF2, hF3, hF4, hF5⟩ := hF
  obtain ⟨hG1, hG2, hG3, hG4, hG5⟩ := hG
  refine ⟨fun σ es X => ?_, fun x es => ?_, fun σ => ?_, fun V es Xs => ?_, ?_⟩
  · simp only [Pi.add_apply, add_apply, hF1 σ es X, hG1 σ es X]
  · simp only [Pi.add_apply, hF2 x es, hG2 x es]
  · have e : Form.pull σ (F + G) = Form.pull σ F + Form.pull σ G := by
      funext es
      simp only [Form.pull, Pi.add_apply, smul_add]
    rw [e, hF3 σ, hG3 σ]
  · simp only [Pi.add_apply, add_apply, hF4 V es Xs, hG4 V es Xs]
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hF5, hG5⟩) (Lib.Taylor.wnorm_add_le F G ν)

theorem goodF_smul {l : ℕ} {ν : ℝ} (r : ℝ) {F : Form N l} (hF : GoodF ν F) : GoodF ν (r • F) := by
  obtain ⟨hF1, hF2, hF3, hF4, hF5⟩ := hF
  refine ⟨fun σ es X => ?_, fun x es => ?_, fun σ => ?_, fun V es Xs => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_apply, hF1 σ es X]
  · simp only [Pi.smul_apply, hF2 x es]
  · have e : Form.pull σ (r • F) = r • Form.pull σ F := by
      funext es
      simp only [Form.pull, Pi.smul_apply, smul_comm r]
    rw [e, hF3 σ]
  · simp only [Pi.smul_apply, smul_apply, hF4 V es Xs]
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hF5) (Lib.OneStep.wnorm_smul_le r F ν)

theorem goodF_comb {ι : Type} {l : ℕ} {ν : ℝ} (s : Finset ι) (r : ι → ℝ) {F : Form N l}
    {G : ι → Form N l} (hF : GoodF ν F) (hG : ∀ i ∈ s, GoodF ν (G i)) :
    GoodF ν (F - ∑ i ∈ s, r i • G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hF
  | insert j s hj ih =>
    have h1 := ih fun i hi => hG i (Finset.mem_insert_of_mem hi)
    have h2 := goodF_smul (-r j) (hG j (Finset.mem_insert_self j s))
    have e : F - ∑ i ∈ insert j s, r i • G i = (F - ∑ i ∈ s, r i • G i) + (-r j) • G j := by
      rw [Finset.sum_insert hj]
      module
    rw [e]
    exact goodF_add h1 h2

end YMFlow.M2.Proofs.PertStep
