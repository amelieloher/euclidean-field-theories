module

public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Stiff.FrameTransport.Transport
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `ConditionalFrameTransport`, P2:L2465, L2538, L2679–2682
Orthonormal frames of the tangent spaces exist at every family of unit vectors. Given one at
`T`, there is one at `T'` which is the short transport of it on any set of sites where the two
base points are not antipodal. The remaining sites get free frames.
-/

public section

open SigmaModel.Stiff

namespace SigmaModel

namespace ConditionalFrameTransport

/-- The tangent space at a unit vector of `Amb (d+1)` is an isometric copy of `Amb d`. -/
theorem exists_tangent_isometry {d : ℕ} {T : Amb (d+1)} (hT : ‖T‖ = 1) :
    ∃ e : Amb d →ₗᵢ[ℝ] Amb (d+1), ∀ a, inner ℝ T (e a) = 0 := by
  have : Fact (Module.finrank ℝ (Amb (d+1)) = d+1) := ⟨finrank_euclideanSpace_fin⟩
  have hT0 : T ≠ 0 := by
    intro h
    simp [h] at hT
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d hT0
  exact ⟨(ℝ ∙ T)ᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, fun a =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self T)
      (b.repr.symm a).2⟩

/-- Free frames exist at every family of unit vectors. -/
theorem exists_isFrame {d : ℕ} {X : Type} {T : X → Amb (d+1)} (hT : ∀ x, ‖T x‖ = 1) :
    ∃ E : Frame d X, Stiff.IsFrame T E := by
  choose e he using fun x => exists_tangent_isometry (hT x)
  exact ⟨fun x => e x, fun x => ⟨hT x, ⟨e x, rfl⟩, he x⟩⟩

end ConditionalFrameTransport

open ConditionalFrameTransport in
theorem ConditionalFrameTransport.proof : ConditionalFrameTransport.Stmt := by
  classical
  intro d X T hT
  refine ⟨exists_isFrame hT, fun E hE T' A hT' hA => ?_⟩
  obtain ⟨F, hF⟩ := exists_isFrame (d := d) hT'
  refine ⟨fun x => if x ∈ A then fun u => Stiff.transport (T x) (T' x) (E x u) else F x,
    fun x => ?_, fun x hx u => by simp only [ite_eq_left hx]⟩
  by_cases hx : x ∈ A
  · obtain ⟨_, ⟨e, he⟩, horth⟩ := hE x
    have h : 1 + inner ℝ (T x) (T' x) ≠ 0 := by
      have := hA x hx
      exact ne_of_gt (by linarith)
    have htan : ∀ a, inner ℝ (T x) (e a) = 0 := fun a => by
      rw [← he]
      exact horth a
    refine ⟨hT' x, ⟨((transportLinear (T x) (T' x)).comp e.toLinearMap).isometryOfInner
      fun a b => ?_, ?_⟩, fun a => ?_⟩
    · simp only [LinearMap.comp_apply, transportLinear_apply, LinearIsometry.coe_toLinearMap]
      exact (inner_transport_transport (hT x) (hT' x) h (htan a) (htan b)).trans
        (e.inner_map_map a b)
    · simp only [ite_eq_left hx, he]
      funext a
      simp
    · simp only [ite_eq_left hx]
      exact inner_transport_base (hT' x) h (E x a)
  · simpa only [ite_eq_right hx] using hF x

end SigmaModel
