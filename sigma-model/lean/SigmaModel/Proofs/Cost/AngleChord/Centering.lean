module

public import SigmaModel.Proofs.Tools.History.Norms
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Cancellation against the full future by the Bayes law, L5011–L5012. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SigmaModel.CostAngleChord

/-- A centred adjacent-level increment pairs to zero with every bounded future test. -/
theorem future_pairing_zero {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 3 ≤ n) (hcompat : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J)
    (S : X.LocHistory J n → E) (hS : X.IsLocFuture (i.val + 1) S)
    (f : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → E)
    (hf : Measurable f) (h : Config (X.Grp (i + 1)) n → E) (hh : Measurable h)
    (C D : ℝ) (hSB : ∀ q, ‖S q‖ ≤ C) (hfB : ∀ z, ‖f z‖ ≤ D)
    (hhB : ∀ V, ‖h V‖ ≤ D)
    (hhdef : ∀ V, h V = ∫ q, f (V, q) ∂X.locBelow g b β i V) :
    ∫ q, inner ℝ (S q) (f (q i.succ, q i.castSucc) - h (q i.succ))
      ∂X.locHistoryLaw g b β J = 0 := by
  classical
  let μ := X.locHistoryLaw (n := n) g b β J
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g A b β J X hcompat hr).1
  let I := {k : Fin (J + 1) // i.succ ≤ k}
  let o : I := ⟨i.succ, le_rfl⟩
  let V := ∀ k : I, Config (X.Grp k.val.val) n
  let future : X.LocHistory J n → V := fun q k => q k.val
  let pair (q : X.LocHistory J n) := (future q, q i.castSucc)
  let q₀ : X.LocHistory J n := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let extend (v : V) : X.LocHistory J n := fun k =>
    if hk : i.succ ≤ k then v ⟨k, hk⟩ else q₀ k
  let S' : V → E := S ∘ extend
  have hS' : Measurable S' := by
    apply hS.1.comp (Measurable.of_eval fun k => ?_)
    by_cases hk : i.succ ≤ k
    · simpa only [extend, dite_eq_left hk] using (measurable_pi_apply (⟨k, hk⟩ : I))
    · simpa only [extend, dite_eq_right hk] using (measurable_const (a := q₀ k))
  have hS'eq (q : X.LocHistory J n) : S' (future q) = S q := by
    apply hS.2
    intro k hk
    have hk' : i.succ ≤ k := hk
    simp only [extend, future, dite_eq_left hk']
  have hfuture : Measurable future := Measurable.of_eval fun k => measurable_pi_apply k.val
  have hpair : Measurable pair := hfuture.prodMk (measurable_pi_apply _)
  obtain ⟨_, reverse, hrev, hrev', hjoint⟩ :=
    LocHistoryKernels.proof n hn g A b β J X hcompat hr i
  let : IsMarkovKernel reverse := hrev
  let : IsFiniteMeasure (μ.map future) := inferInstance
  change (μ.map future) ⊗ₘ reverse = μ.map pair at hjoint
  let F (z : V × Config (X.Grp i) n) :=
    inner ℝ (S' z.1) (f (z.1 o, z.2) - h (z.1 o))
  have hread : Measurable (fun z : V × Config (X.Grp i) n => z.1 o) :=
    (measurable_pi_apply o).comp measurable_fst
  have hF : Measurable F :=
    (hS'.comp measurable_fst).inner
      ((hf.comp (hread.prodMk measurable_snd)).sub (hh.comp hread))
  have hFB (z : V × Config (X.Grp i) n) : ‖F z‖ ≤ C * (D + D) := by
    have hC : 0 ≤ C := (norm_nonneg (S' z.1)).trans (hSB _)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hSB _) ((norm_sub_le _ _).trans (add_le_add (hfB _) (hhB _)))
        (norm_nonneg _) hC)
  have hI : Integrable F ((μ.map future) ⊗ₘ reverse) :=
    Integrable.of_bound hF.aestronglyMeasurable _ (.of_forall hFB)
  have hpoint (q : X.LocHistory J n) :
      F (pair q) = inner ℝ (S q) (f (q i.succ, q i.castSucc) - h (q i.succ)) := by
    change inner ℝ (S' (future q)) _ = _
    rw [hS'eq]
  simp only [← hpoint]
  rw [← integral_map hpair.aemeasurable hF.aestronglyMeasurable, ← hjoint]
  change (∫ z : V × Config (X.Grp i) n, F z ∂((μ.map future) ⊗ₘ reverse)) = 0
  rw [Measure.integral_compProd hI]
  suffices hz : ∀ v, (∫ q, F (v, q) ∂reverse v) = 0 by simp [hz]
  intro v
  have hR : reverse v = X.locBelow g b β i (v o) := hrev' v
  have hfI : Integrable (fun q => f (v o, q)) (reverse v) :=
    Integrable.of_bound ((hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      D (.of_forall fun q => hfB (v o, q))
  have hhI : Integrable (fun _ : Config (X.Grp i) n => h (v o)) (reverse v) :=
    integrable_const _
  have hcomp := (innerSL ℝ (S' v)).integral_comp_comm (hfI.sub hhI)
  simp only [Pi.sub_apply] at hcomp
  change (∫ q, (innerSL ℝ (S' v)) (f (v o, q) - h (v o)) ∂reverse v) = 0
  rw [hcomp]
  have hsub := integral_sub hfI hhI
  rw [hsub, integral_const, probReal_univ, one_smul, hR, ← hhdef, sub_self, map_zero]

end SigmaModel.CostAngleChord
