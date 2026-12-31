module

public import KPZ.Proofs.Sec09a.LongFlat.RunInformation
import KPZ.Proofs.Sec09a.LongFlat.DyadicEntropy
import KPZ.Proofs.Sec09a.LongFlat.NeighbourChain
import Mathlib.Data.Finset.Max

/-!
# Telescoping the information over mesh intervals

The parity decomposition of Step 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

/-- Position index at a cut of the sampled path. -/
@[expose] noncomputable def cutIndex {Ω : Type} (k : ℕ) (i : ℤ) (p : Ω × Path) : Fin 2 → ℤ :=
  squareIndex i (p.2 k)

theorem measurable_cutIndex {Ω : Type} [MeasurableSpace Ω] (k : ℕ) (i : ℤ) :
    Measurable (cutIndex (Ω := Ω) k i) :=
  (measurable_squareIndexLongFlat i).comp ((ContinuousMap.measurable_eval _).comp measurable_snd)

/-- The residual information of the fine index after revealing the coarse index. -/
@[expose] noncomputable def meshResidual {Ω : Type} [MeasurableSpace Ω] (Q : Measure (Ω × Path))
    (m : MeasurableSpace (Ω × Path)) (k : ℕ) (fine coarse : ℤ) : ℝ≥0∞ :=
  condMutualInfo Q (cutIndex k fine) m (MeasurableSpace.comap (cutIndex k coarse) inferInstance)

private theorem sum_ordered_intervals (f : ℤ → ℝ≥0∞) (hf : Antitone f)
    (a b : ℕ → ℤ) (g : ℕ → ℝ≥0∞) (S : Finset ℕ) (m : ℤ)
    (hl : ∀ j ∈ S, m ≤ a j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → b i ≤ a j)
    (he : ∀ j ∈ S, f (b j) + g j = f (a j)) :
    ∑ j ∈ S, g j ≤ f m := by
  induction S using Finset.induction_on_min generalizing m with
  | empty => simp
  | insert j S hj ih =>
    have hjS : j ∉ S := fun h => (hj j h).false
    have hjI : j ∈ insert j S := Finset.mem_insert_self _ _
    have hs (i : ℕ) (hi : i ∈ S) : i ∈ insert j S := Finset.mem_insert_of_mem hi
    have htail := ih (b j) (fun i hi => hd j hjI i (hs i hi) (hj i hi))
      (fun i hi k hk => hd i (hs i hi) k (hs k hk)) (fun i hi => he i (hs i hi))
    rw [Finset.sum_insert hjS]
    calc
      _ ≤ g j + f (b j) := add_le_add le_rfl htail
      _ = f (a j) := by rw [add_comm, he j hjI]
      _ ≤ f m := hf (hl j hjI)

/-- At each time, both parities together cost at most twice the finest-mesh information. -/
theorem sumMeshResidual {Ω : Type} [MeasurableSpace Ω] (Q : Measure (Ω × Path))
    [IsProbabilityMeasure Q] {m : MeasurableSpace (Ω × Path)}
    (hm : m ≤ Prod.instMeasurableSpace) (k : ℕ) (i₀ : ℤ)
    (a b : ℕ → ℤ) (S : Finset ℕ) (hl : ∀ j ∈ S, i₀ ≤ a j ∧ a j ≤ b j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i + 2 ≤ j → b i ≤ a j) :
    ∑ j ∈ S, meshResidual Q m k (a j) (b j) ≤ 2 * condMutualInfo Q (cutIndex k i₀) m ⊥ := by
  let f (i : ℤ) := condMutualInfo Q (cutIndex k i) m ⊥
  let g (j : ℕ) := meshResidual Q m k (a j) (b j)
  have he {i j : ℤ} (hij : i ≤ j) :
      f j + meshResidual Q m k i j = f i :=
    condInfoCoarsen (Ω := Ω × Path) (mΩ := Prod.instMeasurableSpace) (μ := Q) (A := m)
      (measurable_cutIndex (Ω := Ω) k i) (measurable_cutIndex (Ω := Ω) k j)
      (coarsenSquare (j - i).toNat) (fun p => squareIndex_coarsen hij (p.2 k)) hm
  have hf : Antitone f := fun _ _ hij => (le_self_add (a := f _)).trans_eq (he hij)
  have hp (p : ℕ → Prop) [DecidablePred p]
      (hp : ∀ i j, p i → p j → i < j → i + 2 ≤ j) :
      ∑ j ∈ S.filter p, g j ≤ f i₀ :=
    sum_ordered_intervals f hf a b g _ _ (fun j hj => (hl j (Finset.mem_filter.1 hj).1).1)
      (fun i hi j hj hij => hd i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
        (hp i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij))
      (fun j hj => he (hl j (Finset.mem_filter.1 hj).1).2)
  change ∑ j ∈ S, g j ≤ 2 * f i₀
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => j % 2 = 0), two_mul]
  exact add_le_add (hp _ fun _ _ => by omega) (hp _ fun _ _ => by omega)

end KPZ.LongFlat
