module

public import KPZ.Proofs.Sec06.Expansion.FreeTransferL1
import KPZ.Proofs.Sec06.Expansion.FreeMarginals
public import KPZ.Proofs.Sec06.Futures.Blocks
import Mathlib.MeasureTheory.Constructions.Pi

/-! Independent blocks of free positions in the two-future row
(the proof of Lemma 6.7 and Step 4 of the proof of Theorem 6.4). -/

open MeasureTheory Set

namespace KPZ.Expansion

open Futures

private theorem append_preserving {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (a b : ℕ) :
    MeasurePreserving (fun Z : (Fin a → E) × (Fin b → E) => Fin.append Z.1 Z.2)
      ((Measure.pi fun _ : Fin a => μ).prod (Measure.pi fun _ : Fin b => μ))
      (Measure.pi fun _ : Fin (a+b) => μ) := by
  let f (z : (Fin a → E) × (Fin b → E)) := Fin.append z.1 z.2
  have hf : Measurable f := by
    refine measurable_pi_iff.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i => simpa only [f,Fin.append_left,Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
    | right i => simpa only [f,Fin.append_right,Function.comp_def] using (measurable_pi_apply i).comp measurable_snd
  refine ⟨hf, (Measure.pi_eq (fun S hS => ?_)).symm⟩
  let L : Fin a → Set E := fun i => S (i.castAdd b)
  let R : Fin b → Set E := fun i => S (i.natAdd a)
  have he : f ⁻¹' (univ.pi S) = (univ.pi L) ×ˢ (univ.pi R) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    refine ⟨fun h => ⟨?_,?_⟩,fun h i => ?_⟩
    · intro i
      simpa only [f,L,Fin.append_left,Function.comp_def] using h (i.castAdd b)
    · intro i
      simpa only [f,R,Fin.append_right,Function.comp_def] using h (i.natAdd a)
    · cases i using Fin.addCases with
      | left i => simpa only [f,L,Fin.append_left,Function.comp_def] using h.1 i
      | right i => simpa only [f,R,Fin.append_right,Function.comp_def] using h.2 i
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hS),he,Measure.prod_prod,
    Measure.pi_pi,Measure.pi_pi,Fin.prod_univ_add]

private theorem split_preserving {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (a b : ℕ) :
    MeasurePreserving (fun Z : Fin (a+b) → E => (fun i : Fin a => Z (i.castAdd b),
      fun i : Fin b => Z (i.natAdd a))) (Measure.pi fun _ : Fin (a+b) => μ)
      ((Measure.pi fun _ : Fin a => μ).prod (Measure.pi fun _ : Fin b => μ)) := by
  let f (Z : Fin (a+b) → E) := (fun i : Fin a => Z (i.castAdd b),fun i : Fin b => Z (i.natAdd a))
  have hf : Measurable f := (measurable_pi_iff.mpr fun i => measurable_pi_apply (i.castAdd b)).prodMk
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (i.natAdd a))
  have hg := append_preserving μ a b
  refine ⟨hf, ?_⟩
  rw [← hg.map_eq,Measure.map_map hf hg.measurable,
    show f ∘ (fun Z : (Fin a → E) × (Fin b → E) => Fin.append Z.1 Z.2) = id by
      funext Z
      exact Prod.ext (funext fun i => Fin.append_left _ _ i) (funext fun i => Fin.append_right _ _ i),
    Measure.map_id]

/-- Restricting to three successive disjoint blocks of the Gaussian input
gives independent product laws in the three blocks. -/
public theorem freeTupleLaw_blocks {s : ℝ} (hs : 0 < s) {a b c n : ℕ} (h : a+b+c ≤ n) :
    MeasurePreserving (fun Z : Fin n → Plane =>
      (block (n := a) (o := 0) (by omega) Z,
       block (n := b) (o := a) (by omega) Z,
       block (n := c) (o := a+b) (by omega) Z))
      (freeTupleLaw n s)
      ((freeTupleLaw a s).prod ((freeTupleLaw b s).prod (freeTupleLaw c s))) := by
  let μ := freePositionLaw s
  let _ : IsProbabilityMeasure μ := freePositionLaw_probability hs
  let e : Fin (a+b+c) ↪ Fin n := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  have he : MeasurePreserving (fun X : Fin n → Plane => X ∘ e)
      (freeTupleLaw n s) (freeTupleLaw (a+b+c) s) :=
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (e i),product_sample_marginal μ e⟩
  let e' : Fin (a+(b+c)) ↪ Fin (a+b+c) :=
    ⟨Fin.cast (by omega),Fin.cast_injective _⟩
  have he' : MeasurePreserving (fun X : Fin (a+b+c) → Plane => X ∘ e')
      (freeTupleLaw (a+b+c) s) (freeTupleLaw (a+(b+c)) s) :=
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (e' i),product_sample_marginal μ e'⟩
  have hs₀ := split_preserving μ a (b+c)
  have hs₁ := split_preserving μ b c
  let _ := freeTupleLaw_probability hs a
  have hp := (MeasurePreserving.id (freeTupleLaw a s)).prod hs₁
  have hh : (Prod.map id (fun Z : Fin (b+c) → Plane =>
      (fun i : Fin b => Z (i.castAdd c),fun i : Fin c => Z (i.natAdd b)))) ∘
      (fun Z : Fin (a+(b+c)) → Plane => (fun i : Fin a => Z (i.castAdd (b+c)),
        fun i : Fin (b+c) => Z (i.natAdd a))) ∘
      ((fun X : Fin (a+b+c) → Plane => X ∘ e') ∘ (fun X : Fin n → Plane => X ∘ e)) =
      (fun Z => (block (n := a) (o := 0) (by omega) Z,
       block (n := b) (o := a) (by omega) Z,
       block (n := c) (o := a+b) (by omega) Z)) := by
    funext Z
    apply Prod.ext
    · funext i
      unfold block
      exact congrArg Z (Fin.ext (Nat.zero_add _).symm)
    · apply Prod.ext
      · rfl
      · funext i
        exact congrArg Z (Fin.ext (Nat.add_assoc a b i).symm)
  rw [← hh]
  exact hp.comp (hs₀.comp (he'.comp he))

end KPZ.Expansion
