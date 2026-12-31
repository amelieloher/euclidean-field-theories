module

public import SigmaModel.Proofs.Exp.TorusWeights.FactorsLocal
public import SigmaModel.Proofs.Exp.TorusWeights.Draws

/-! Common mark and declaration tests for TorusSelectionIntegral (L1501–L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    (h : RegionLift X Y C w₀ w)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)

include h

theorem RegionLift.fine_mark_iff {e : EdgeOf Lattice} (he : e.1 ∈ Y.sites P) :
    Sum.inl (X.T.projEdge e) ∈ m' ↔ Sum.inl e ∈ m := by
  rw [pattern_image]
  constructor
  · intro hh
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hh
    cases k with
    | inl a =>
      have hp := h.mark_parent (.inl a) hk
      change X.g.index a.1 ∈ P at hp
      have ha : a.1 ∈ Y.sites P := by
        apply (h.mem_sites_iff a.1).mpr
        rw [h.geometry.grid_eq, h.folded.plane.1, h.folded.plane.2]
        exact hp
      have hpr : X.T.projEdge a = X.T.projEdge e := by simpa [projMark] using heq
      have he' : a = e := Prod.ext (h.fine_inj ha he (congrArg Prod.fst hpr))
        (congrArg (fun b : EdgeOf G => b.2) hpr)
      simpa only [he'] using hk
    | inr a => simp [projMark] at heq
  · intro hh
    exact Finset.mem_image.mpr ⟨Sum.inl e, hh, rfl⟩

theorem RegionLift.block_mark_iff {o : Lattice} (ho : o ∈ P) :
    Sum.inr (Sum.inl (X.T'.proj o)) ∈ m' ↔ Sum.inr (Sum.inl o) ∈ m := by
  rw [pattern_image]
  constructor
  · intro hh
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hh
    rcases k with a | b | c
    · simp [projMark] at heq
    · have hp := h.mark_parent (.inr (.inl b)) hk
      change b ∈ P at hp
      have he := h.patch.coarse_inj hp ho (by simpa [projMark] using heq)
      simpa only [he] using hk
    · simp [projMark] at heq
  · intro hh
    exact Finset.mem_image.mpr ⟨Sum.inr (Sum.inl o), hh, rfl⟩

theorem RegionLift.output_mark_iff {e : EdgeOf Lattice} (he : e.1 ∈ P) :
    Sum.inr (Sum.inr (X.T'.projEdge e)) ∈ m' ↔ Sum.inr (Sum.inr e) ∈ m := by
  rw [outMark_image]
  constructor
  · rintro ⟨a, ha, hpr⟩
    have hp := h.mark_parent (.inr (.inr a)) ha
    have he' : a = e := Prod.ext (h.patch.coarse_inj hp he (congrArg Prod.fst hpr))
      (congrArg (fun b : EdgeOf G' => b.2) hpr)
    simpa only [he'] using ha
  · exact fun hh => ⟨e, hh, rfl⟩

omit h in
theorem hasOutput_eq : hasOutput m' ↔ hasOutput m := by
  unfold hasOutput
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨a, ha, _⟩ := (outMark_image X.T X.T' C e).mp he
    exact ⟨a, ha⟩
  · rintro ⟨e, he⟩
    exact ⟨X.T'.projEdge e, (outMark_image X.T X.T' C _).mpr ⟨e, he, rfl⟩⟩

/-- Active fine-mark declarations transport along each internal fine bond. -/
theorem RegionLift.active_iff {e : EdgeOf Lattice} (he : e.1 ∈ Y.sites P) :
    StepLabel.fineMark (X.T.projEdge e) true ∈ C.image f ↔ StepLabel.fineMark e true ∈ C := by
  constructor
  · intro hh
    obtain ⟨l, hl, hproj⟩ := Finset.mem_image.mp hh
    cases l <;> simp [projLabel, StepLabel.map] at hproj
    case fineMark a b =>
      have hp : Y.T.blockOf Y.g Y.T' a.1 ∈ P :=
        place_sub (Y := Y) hl (by simp [StepOn.place])
      have ha := (h.mem_sites_iff a.1).mpr hp
      have he' : a = e := Prod.ext (h.fine_inj ha he (congrArg Prod.fst hproj.1))
        (congrArg (fun b : EdgeOf G => b.2) hproj.1)
      simpa [he', hproj.2] using hl
  · intro hh
    exact Finset.mem_image.mpr ⟨_, hh, rfl⟩

end SigmaModel.TorusWeightsProof
