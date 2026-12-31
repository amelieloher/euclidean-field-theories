module

public import SigmaModel.Proofs.Exp.TorusWeights.Affine
public import SigmaModel.Proofs.Exp.TorusWeights.Measure

/-! The sampled fields correspond under the reindexed Gaussian and area coordinates (L2112). -/

public section

open scoped Matrix Classical
open MeasureTheory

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
local notation "V₀" V => (fun o => V (X.T'.proj o))

include h

theorem RegionLift.fixed_mem_iff {x : Lattice} (hx : x ∈ Y.sites P) :
    X.T.proj x ∈ X.fixed P' m' ↔ x ∈ Y.fixed P m := by
  rw [← h.fixed_image]
  constructor
  · intro hh
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hh
    have hy' := hy
    simp only [StepOn.fixed, Finset.mem_filter] at hy'
    rwa [h.fine_inj hy'.1 hx hyx] at hy
  · exact Finset.mem_image_of_mem _

theorem RegionLift.free_mem_iff {x : Lattice} (hx : x ∈ Y.sites P) :
    X.T.proj x ∈ X.free P' m' ↔ x ∈ Y.free P m := by
  rw [← h.free_image]
  constructor
  · intro hh
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hh
    have hy' := hy
    simp only [StepOn.free, Finset.mem_filter] at hy'
    rwa [h.fine_inj hy'.1 hx hyx] at hy
  · exact Finset.mem_image_of_mem _

/-- The fixed-spin readouts are transported with the same coordinate equivalence. -/
theorem RegionLift.withFixed_agreement (V : Config G' n) (η : Config (Y.fixed P m) n) :
    SampleAgreement (X := X) (Y := Y) (C := C) V
      (Y.withFixed P m (V₀ V) η)
      (X.withFixed P' m' V (MeasurableEquiv.piCongrLeft (fun _ => Sph n) h.fixedEquiv η)) := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro x hx
    unfold StepOn.withFixed
    by_cases hfix : x ∈ Y.fixed P m
    · have hfix' := (h.fixed_mem_iff hx).mpr hfix
      rw [dite_eq_left hfix, dite_eq_left hfix']
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Sph n) h.fixedEquiv η ⟨x, hfix⟩
    · rw [dite_eq_right hfix, dite_eq_right (mt (h.fixed_mem_iff hx).mp hfix)]
      exact h.parent_eq V x
  · intro x hx
    unfold StepOn.withFixed
    apply dite_eq_right
    intro hfix
    simp only [StepOn.fixed, Finset.mem_filter] at hfix
    exact hx hfix.1
  · intro x hx
    unfold StepOn.withFixed
    apply dite_eq_right
    intro hfix
    simp only [StepOn.fixed, Finset.mem_filter] at hfix
    exact hx hfix.1

/-- Both finite sampled fields agree on the region and agree with the parent outside. -/
theorem RegionLift.sample_agreement (hd : IntegrationData X) (V : Config G' n)
    (η : Config (Y.fixed P m) n) (Z : Y.free P m × Fin n → ℝ) :
    SampleAgreement (X := X) (Y := Y) (C := C) V
      (Y.sample P m (V₀ V) η Z)
      (X.sample P' m' V (MeasurableEquiv.piCongrLeft (fun _ => Sph n) h.fixedEquiv η)
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
          (h.freeEquiv.prodCongr (Equiv.refl (Fin n))) Z)) := by
  let η' := MeasurableEquiv.piCongrLeft (fun _ => Sph n) h.fixedEquiv η
  let Z' := MeasurableEquiv.piCongrLeft (fun _ => ℝ)
    (h.freeEquiv.prodCongr (Equiv.refl (Fin n))) Z
  let q := Y.withFixed P m (V₀ V) η
  let q' := X.withFixed P' m' V η'
  have hq := h.withFixed_agreement V η
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro x hx
    unfold StepOn.sample
    by_cases hf : x ∈ Y.free P m
    · have hf' := (h.free_mem_iff hx).mpr hf
      rw [dite_eq_left hf, dite_eq_left hf']
      congr 1
      · exact h.parent_eq V x
      · unfold tangentSample
        dsimp only
        have hm := h.mu_eq hd V q q' hq.toSpinAgreement ⟨x, hf⟩
        have heps : X.eps = Y.eps := congrArg StepData.eps h.folded.data.symm
        change X.mu (StepState.mk P' m' V q') (X.T.proj x) = _ at hm
        have hZ : (fun i => Z' (h.freeEquiv ⟨x, hf⟩, i)) = fun i => Z (⟨x, hf⟩, i) := by
          funext i
          exact MeasurableEquiv.piCongrLeft_apply_apply
            (β := fun _ => ℝ) (h.freeEquiv.prodCongr (Equiv.refl (Fin n))) Z (⟨x, hf⟩, i)
        change X.mu (StepState.mk P' m' V q') (X.T.proj x) + X.eps •
          tang (X.parent V (X.T.proj x) : Amb n) (WithLp.toLp 2 fun i =>
            Z' (h.freeEquiv ⟨x, hf⟩, i)) = _
        rw [hm, heps, h.parent_eq V x, hZ]
    · rw [dite_eq_right hf, dite_eq_right (mt (h.free_mem_iff hx).mp hf)]
      exact hq.sites x hx
  · intro x hx
    unfold StepOn.sample
    have hf : x ∉ Y.free P m := by
      intro hf
      simp only [StepOn.free, Finset.mem_filter] at hf
      exact hx hf.1
    rw [dite_eq_right hf]
    exact hq.outside_plane x hx
  · intro x hx
    unfold StepOn.sample
    have hf : x ∉ X.free P' m' := by
      intro hf
      simp only [StepOn.free, Finset.mem_filter] at hf
      exact hx hf.1
    rw [dite_eq_right hf]
    exact hq.outside_torus x hx

end SigmaModel.TorusWeightsProof

