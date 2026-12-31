module

public import SigmaModel.Proofs.Step.RestoreExponent.Folding
public import SigmaModel.Defs.Step.Over

/-! Supports of the changes retain their anchors (RestoreExponent, L2097–L2114). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

theorem energyChange_off_anchor (Y : Lattice) (P : Finset Lattice) (V : Config Lattice n)
    (h : Y ∉ P) : R.energyChange Y P V = 0 := by
  have hy := Periods.plane.anchor_mem_ball R.M Y
  have hP : P ≠ Periods.plane.ball R.M Y := fun hh => h (hh.symm ▸ hy)
  unfold Restoration.energyChange
  rw [ite_eq_right hP]
  have hz (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice) :
      ¬ Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P :=
    fun hh => h (hh ▸ Finset.mem_union_left _ hy)
  simp [hz]

theorem restChange_off_anchor (Y : Lattice) (P : Finset Lattice) (V : Config Lattice n)
    (hraw : ∀ E, R.raw Y P E = 0) (henergy : ∀ E, R.energyRaw Y P E = 0)
    (h : Y ∉ P) : R.restChange Y P V = 0 := by
  simp [Restoration.restChange, energyChange_off_anchor R Y P V h, hraw, henergy,
    Restoration.slopeRest, Restoration.testValue, Restoration.testSlope]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem full_change_sum (T : Periods G) (F : TermFamily 𝕜 n G) (V : Config G n)
    (h : ∀ Y P V, Y ∉ P → R.restChange Y P V = 0) :
    (∑ P, R.changeOn T F P V) =
      ∑ Y, ((∑ P, (F - T.foldTerms R.counter).gatherChange T R.M R.u Y P V) +
        ∑ P, T.foldChanges R.restChange Y P V) := by
  have hzero (Y : G) (P : Finset G) (hY : Y ∉ P) :
      (F - T.foldTerms R.counter).gatherChange T R.M R.u Y P V +
        T.foldChanges R.restChange Y P V = 0 := by
    have hP : P ≠ T.ball R.M Y := fun he => hY (he.symm ▸ T.anchor_mem_ball R.M Y)
    rw [TermFamily.gatherChange, ite_eq_right hP, zero_add, Periods.foldChanges]
    refine (tsum_congr (g := fun _ => (0 : 𝕜)) ?_).trans tsum_zero
    intro Q
    apply h
    intro hm
    apply hY
    have hh := Finset.mem_image_of_mem T.proj hm
    simpa [T.proj_lift, Q.property] using hh
  unfold Restoration.changeOn
  have heq (P : Finset G) :
      (∑ Y ∈ P, ((F - T.foldTerms R.counter).gatherChange T R.M R.u Y P V +
        T.foldChanges R.restChange Y P V)) =
      ∑ Y, ((F - T.foldTerms R.counter).gatherChange T R.M R.u Y P V +
        T.foldChanges R.restChange Y P V) := by
    exact Finset.sum_subset (Finset.subset_univ _) (fun Y _ hY => hzero Y P hY)
  simp only [heq]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]

end SigmaModel.RestoreExponentProof
