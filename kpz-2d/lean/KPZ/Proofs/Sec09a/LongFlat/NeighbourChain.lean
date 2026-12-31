module

public import KPZ.Defs.Sec09a.Information
import KPZ.Proofs.Foundations.Information.ChainRule
import KPZ.Proofs.Foundations.Information.Entropy
import KPZ.Proofs.Foundations.Information.Map

/-!
# Chain rule for revealing the neighbouring positions

The orders of reveal in Step 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
  {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]

private theorem condInfoMonoNoise {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {X : Ω → α} (hX : Measurable[mΩ] X) {A B G : MeasurableSpace Ω}
    (hAB : A ≤ B) (hB : B ≤ mΩ) (hG : G ≤ mΩ) :
    condMutualInfo μ X A G ≤ condMutualInfo μ X B G := by
  have hh := (condMutualInfoChainRule Ω (mΩ := mΩ) μ α α X X hX hX
    A B G (hAB.trans hB) hB hG).1
  rw [sup_eq_right.mpr hAB] at hh
  rw [hh]
  exact le_self_add

private theorem condInfoPair {α β : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    {A G : MeasurableSpace Ω} (hA : A ≤ mΩ) (hG : G ≤ mΩ) :
    condMutualInfo μ (fun ω => (X ω, Y ω)) A G =
      condMutualInfo μ X A G +
        condMutualInfo μ Y A (G ⊔ MeasurableSpace.comap X inferInstance) :=
  (condMutualInfoChainRule Ω (mΩ := mΩ) μ α β X Y hX hY A A G hA hA hG).2

theorem condInfoMap {α β : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {X : Ω → α} (hX : Measurable[mΩ] X) (f : α → β)
    {A G : MeasurableSpace Ω} (hA : A ≤ mΩ) (hG : G ≤ mΩ) :
    condMutualInfo μ (fun ω => f (X ω)) A G ≤ condMutualInfo μ X A G :=
  condMutualInfoMapLe Ω (mΩ := mΩ) μ α Unit β X (fun _ => ()) (f ∘ Prod.fst)
    hX A G hA hG measurable_const

/-- Adding a deterministic coarsening before the fine index gives the conditional information
between the two resolutions. -/
theorem condInfoCoarsen {α β : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (f : α → β) (hf : ∀ ω, Y ω = f (X ω))
    {A : MeasurableSpace Ω} (hA : A ≤ mΩ) :
    condMutualInfo μ Y A ⊥ + condMutualInfo μ X A (MeasurableSpace.comap Y inferInstance) =
      condMutualInfo μ X A ⊥ := by
  have hh := condInfoPair (μ := μ) hY hX hA bot_le
  rw [bot_sup_eq] at hh
  rw [← hh]
  have hXY : Measurable[mΩ] (fun ω => (Y ω, X ω)) := hY.prodMk hX
  have hX' : (fun ω => (f (X ω), X ω)) = (fun ω => (Y ω, X ω)) := by
    funext ω
    rw [hf]
  exact le_antisymm (hX' ▸ condInfoMap (μ := μ) hX (fun a => (f a, a)) hA bot_le)
    (condInfoMap (μ := μ) hXY Prod.snd hA bot_le)

variable {Z : Type} [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z] [AddCommGroup Z]

/-- The three reveals in a neighbour: the near coarse index, the near fine index, and the far
coarse index. The last reveal costs at most the entropy of the coarse displacement. -/
theorem neighbourTripleInfo {X Y W : Ω → Z}
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y) (hW : Measurable[mΩ] W)
    (hD : Measurable[mΩ] (fun p => W p - X p))
    {A G B : MeasurableSpace Ω} (hB : B ≤ mΩ) (hA : A ≤ B) (hG : G ≤ B) :
    condMutualInfo μ (fun p => (X p, Y p, W p)) A G ≤
      condMutualInfo μ X A G +
        condMutualInfo μ Y B (MeasurableSpace.comap X inferInstance) +
          discreteEntropy μ (fun p => W p - X p) := by
  have hA' := hA.trans hB
  have hG' := hG.trans hB
  let mX (_ : Unit) : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  let mY (_ : Unit) : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
  have hmx : mX () ≤ mΩ := hX.comap_le
  have hmy : mY () ≤ mΩ := hY.comap_le
  have hI₁ := condInfoPair (μ := μ) hX (hY.prodMk hW) hA' hG'
  have hI₂ := condInfoPair (μ := μ) hY hW hA' (sup_le hG' hmx)
  have hU : condMutualInfo μ Y A (G ⊔ mX ()) ≤ condMutualInfo μ Y B (mX ()) := by
    have hh := (condMutualInfoChainRule Ω (mΩ := mΩ) μ Z Z Y Y hY hY
      G A (mX ()) hG' hA' hmx).1
    have h₁ : condMutualInfo μ Y A (G ⊔ mX ()) ≤ condMutualInfo μ Y (G ⊔ A) (mX ()) := by
      rw [hh]
      exact le_add_self
    exact h₁.trans (condInfoMonoNoise (μ := μ) hY (sup_le hG hA) hB hmx)
  let J (_ : Unit) := G ⊔ mX () ⊔ mY ()
  have hJ : J () ≤ mΩ := sup_le (sup_le hG' hmx) hmy
  have hXJ : Measurable[J ()] X := Measurable.of_comap_le
    ((le_sup_right (a := G) (b := mX ())).trans le_sup_left)
  have hE : condMutualInfo μ W A (J ()) ≤ discreteEntropy μ (fun p => W p - X p) := by
    have h₁ := condMutualInfoMapLe Ω (mΩ := mΩ) μ Z Z Z
      (fun p => W p - X p) X (fun q => q.1 + q.2) hD A (J ()) hA' hJ hXJ
    simp only [sub_add_cancel] at h₁
    exact h₁.trans (condMutualInfoLeEntropy Ω (mΩ := mΩ) μ Z _ hD A (J ()) hA' hJ)
  rw [hI₁, hI₂, ← add_assoc]
  exact add_le_add (add_le_add le_rfl hU) hE

/-- A fourth reveal at the right neighbour costs at most its unconditioned entropy. -/
theorem neighbourFourthInfo {α β : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    {A G : MeasurableSpace Ω} (hA : A ≤ mΩ) (hG : G ≤ mΩ) :
    condMutualInfo μ (fun p => (X p, Y p)) A G ≤
      condMutualInfo μ X A G + discreteEntropy μ Y := by
  rw [condInfoPair (μ := μ) hX hY hA hG]
  exact add_le_add le_rfl (condMutualInfoLeEntropy Ω (mΩ := mΩ) μ β Y hY A _
    hA (sup_le hG hX.comap_le))

end KPZ.LongFlat
