module

public import SigmaModel.Proofs.FieldLimit.DriftPatch.Geometry
public import SigmaModel.Proofs.Spin.Smoothing.Patch
public import SigmaModel.Proofs.FieldLimit.Coupling.ProfileMap
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Weights

/-! # The smooth field as one plane cylinder (L7890–L7898, L7906). -/

public section

open MeasureTheory

namespace SigmaModel.FieldDriftPatchAux

open SpinSmoothing FieldCouplingProof PointLimit

/-- The same smooth function on the finite plane cylinder is read in every
period and at every translated origin. -/
theorem cylinder_field {n L k : ℕ} [NeZero L] {m : ℝ} (hm : 2 ≤ m)
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ)
    (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (Q : Finset (Site 0 0))
    (hcell : ∀ z : Lattice, Bg.latticeRadius z ≤ 4 * m ^ 2 →
      ∀ x : MobOffset (L ^ k), mobSite (fieldCorner 0 0 (L ^ k) z) x ∈ Q) :
    ∃ Y : (E2 → ℝ) → (Q → Amb n) → Amb n,
      (∀ f, ContDiff ℝ (⊤ : ℕ∞) (Y f)) ∧
      ∀ (R : ℕ) (b : Site R R) (e : Q ↪ Site R R),
        (∀ x : Q, e x = b + toTorus R x) →
        (fun f v => Y f (patchRestriction e v)) =
          (fun f (v : Site R R → Amb n) =>
            fieldSmoothAmbient (L := L) ρ c S k m ζ h f (fun x => v (b + x))) := by
  classical
  obtain ⟨I, hI⟩ := finite_fieldWeight_support hζ hh (by linarith : 1 ≤ m)
  let D := I.filter fun z => Bg.latticeRadius z ≤ 4 * m ^ 2
  have hz (f : E2 → ℝ) (z : Lattice) (hz : z ∉ D) :
      fieldWeight m⁻¹ (fieldLocalize ζ h m f) z = 0 := by
    by_contra! hne
    have hi : z ∈ I := by
      by_contra hni
      exact hne (hI f z hni)
    have hr := FieldValueAnchor.weight_radius hm
      (fun x hx => localize_support hζ hh (by linarith) f x hx) hne
    exact hz (Finset.mem_filter.mpr ⟨hi, hr⟩)
  let read (z : D) (x : MobOffset (L ^ k)) : Q :=
    ⟨mobSite (fieldCorner 0 0 (L ^ k) z) x, hcell z (Finset.mem_filter.mp z.2).2 x⟩
  let Y (f : E2 → ℝ) (v : Q → Amb n) :=
    Real.sqrt (S k) • ∑ z : D, fieldWeight m⁻¹ (fieldLocalize ζ h m f) z •
      mobDirection (L := L) ρ c S k (fun x => v (read z x))
  refine ⟨Y, ?_, ?_⟩
  · intro f
    apply ContDiff.const_smul
    apply ContDiff.sum
    intro z _
    apply ContDiff.const_smul
    exact hy.comp (contDiff_pi.mpr fun x => contDiff_apply ℝ (Amb n) (read z x))
  · intro R b e he
    funext f v
    unfold fieldSmoothAmbient
    rw [tsum_eq_sum (s := D) (fun z h => by rw [hz f z h, zero_smul])]
    unfold Y
    congr 1
    rw [Finset.sum_subtype D (fun _ => Iff.rfl)]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    apply congrArg (mobDirection (L := L) ρ c S k)
    funext x
    change v (e (read z x)) =
      v (b + mobSite (fieldCorner R R (L ^ k) z) x)
    rw [he, show (read z x : Site 0 0) =
      mobSite (fieldCorner 0 0 (L ^ k) z) x from rfl, toTorus_mobSite, toTorus_corner]

end SigmaModel.FieldDriftPatchAux
