module

public import SigmaModel.Proofs.Tilt.SharedLaw.Termination
public import SigmaModel.Proofs.Tilt.SharedLaw.ProductProjection
public import Mathlib.Probability.ProductMeasure

/-!
# Seed coordinates for TiltSharedLaw
Each occurrence in a prescribed schedule uses its own coordinate (P2:L5670, L1825–1830).
-/

@[expose] public section

open MeasureTheory SigmaModel.Hist SigmaModel.Tilt SigmaModel.Compact

namespace SigmaModel.TiltSharedLaw

noncomputable section

variable {J : Type} [LinearOrder J] {m N : ℕ}

/-- The zero-based occurrence of a label at a given position of a schedule. -/
def occurrence (s : Fin m → J) (i : Fin m) : ℕ :=
  (((List.ofFn s).take i.val).filter fun j => j = s i).length

theorem occurrence_le (s : Fin m → J) (i : Fin m) : occurrence s i ≤ i.val :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem occurrence_lt (s : Fin m → J) {i k : Fin m} (hik : i < k) (hs : s i = s k) :
    occurrence s i < occurrence s k := by
  have hprefix : (List.ofFn s).take (i.val + 1) <+: (List.ofFn s).take k.val := by
    have h := List.take_prefix (i.val + 1) ((List.ofFn s).take k.val)
    rwa [List.take_take, min_eq_left (show i.val + 1 ≤ k.val from hik)] at h
  have h := (hprefix.filter (fun j => j = s k)).length_le
  have hi : i.val < (List.ofFn s).length := by simp
  rw [List.take_succ_eq_append_getElem hi, List.getElem_ofFn, List.filter_append,
    List.length_append] at h
  simpa [occurrence, ← hs, Nat.add_one_le_iff] using h

/-- The label and the seed index are jointly distinct at different positions. -/
theorem injective_occurrence (s : Fin m → J) (hm : m ≤ N) :
    Function.Injective (fun i => (s i, Fin.ofNat (N+1) (occurrence s i))) := by
  intro i k h
  have hl := congrArg Prod.fst h
  have he := congrArg (fun q : J × Fin (N+1) => q.2.val) h
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((occurrence_le s _).trans_lt
    (Nat.lt_succ_of_le ((Nat.le_of_lt (Fin.isLt _)).trans hm)))] at he
  rcases lt_trichotomy i k with hi | hi | hi
  · exact False.elim ((occurrence_lt s hi hl).ne he)
  · exact hi
  · exact False.elim ((occurrence_lt s hi hl.symm).ne he.symm)

variable [Fintype J] {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]

/-- Read the seeds for a prescribed schedule in their order of use. -/
def readSchedule (s : Fin m → J) (w : ∀ j, Fin (N+1) → Ω j) : ∀ i, Ω (s i) :=
  fun i => w (s i) (Fin.ofNat (N+1) (occurrence s i))

theorem measurePreserving_readSchedule (s : Fin m → J) (hm : m ≤ N)
    (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)] :
    MeasurePreserving (readSchedule (Ω := Ω) (N := N) s)
      (Measure.pi fun j => Measure.pi fun _ : Fin (N+1) => ν j)
      (Measure.pi (α := fun i => Ω (s i)) fun i => ν (s i)) := by
  let E := (MeasurableEquiv.piCurry (fun (j : J) (_ : Fin (N+1)) => Ω j)).symm
  have hE : MeasurePreserving E
      (Measure.pi fun j => Measure.pi fun _ : Fin (N+1) => ν j)
      (Measure.pi (α := fun p : Σ _ : J, Fin (N+1) => Ω p.1) fun p => ν p.1) := by
    refine ⟨E.measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry_symm (fun (j : J) (_ : Fin (N+1)) => ν j))
  let e : Fin m → Σ _ : J, Fin (N+1) := fun i => ⟨s i, Fin.ofNat _ (occurrence s i)⟩
  have he : Function.Injective e := fun _ _ h =>
    injective_occurrence s hm (congrArg (fun p => (p.1,p.2)) h)
  exact (measurePreserving_pi_subfamily (fun p => ν p.1) he).comp hE

end

end SigmaModel.TiltSharedLaw

