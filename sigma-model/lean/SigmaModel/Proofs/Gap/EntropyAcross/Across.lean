module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Proofs.Gap.EntropyAcross.MassCross
public import SigmaModel.Proofs.Gap.Annulus.Chain
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# GapEntropyAcross: the entropy chain across a revealed set (P2:L5970–5973)

`Y` separates the free set `A` from the set `B` which holds the prescriptions. Given `Y`, the
conditional density on `A` depends on `B` only through the direct influence across `Y`. The chain
rule therefore costs `interaction C c A B`, and the set `Z ⊆ A ∪ Y` is obtained by projection.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- P2:L5970–5973. -/
theorem GapEntropyAcross.proof : GapEntropyAcross.Stmt := by
  intro X _ _ v C c hC hc hinc A B Y P Z hAB hAY hBY hcover hPB hZ q
  have h : GapAnnulus.Bounded v := ⟨C, hinc.1⟩
  have hP : Disjoint (A ∪ Y) P :=
    Finset.disjoint_union_left.mpr ⟨hAB.mono_right hPB, hBY.symm.mono_right hPB⟩
  have hΔ : 0 ≤ interaction C c A B :=
    mul_nonneg hC.le (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hext : ∀ i ∉ Finset.univ \ (A ∪ Y), i ∉ B := by
    intro i hi hiB
    refine hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hAYi => ?_⟩)
    rcases Finset.mem_union.mp hAYi with hA | hY
    · exact Finset.disjoint_left.mp hAB hA hiB
    · exact Finset.disjoint_left.mp hBY hiB hY
  have hagree : ∀ i ∉ B, i ∈ A ∪ Y := by
    intro i hiB
    have hi : i ∈ A ∪ B ∪ Y := hcover ▸ Finset.mem_univ i
    simp only [Finset.mem_union] at hi ⊢
    tauto
  have hsdiff : Finset.univ \ (A ∪ Y) = B := by
    ext i
    constructor
    · intro hi
      by_contra hiB
      exact (Finset.mem_sdiff.mp hi).2 (hagree i hiB)
    · intro hiB
      by_contra hi
      exact hext i hi hiB
  have hchain := h.klDiv_chain hAY hP q hΔ (fun x y hxy => by
    rw [hsdiff] at hxy
    exact GapEntropyAcross.weight_mul_mass_le v hC hc hinc A B hAB x y hxy)
  have hm : Measurable (fun (f : (A ∪ Y : v.Sites) → X) (x : Z) => f ⟨x.1, hZ x.2⟩) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply _
  have hcomp : ∀ μ : Measure v.Array, marginal μ Z =
      (marginal μ (A ∪ Y)).map (fun f x => f ⟨x.1, hZ x.2⟩) := by
    intro μ
    rw [marginal, marginal, Measure.map_map hm (measurable_pi_iff.mpr fun x =>
      measurable_pi_apply _)]
    rfl
  have := h.isProbability_given P q
  have := h.isProbability_law
  have hfin : ∀ (μ : Measure v.Array) [IsProbabilityMeasure μ],
      IsFiniteMeasure (marginal μ (A ∪ Y)) := by
    intro μ _
    unfold marginal
    infer_instance
  have := hfin (v.given P q)
  have := hfin v.law
  change klDiv (marginal (v.given P q) Z) (marginal v.law Z) ≤
    klDiv (marginal (v.given P q) Y) (marginal v.law Y) + ENNReal.ofReal (interaction C c A B)
  rw [hcomp, hcomp]
  exact (klDiv_map_le _ _ hm).trans hchain

end SigmaModel
