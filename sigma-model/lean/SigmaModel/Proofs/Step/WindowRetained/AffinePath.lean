module

public import SigmaModel.Proofs.Step.WindowRetained.GlobalMeanPath
public import SigmaModel.Proofs.Step.Tail.MeanPath

/-! Unmarked affine and stationary row jets on an arbitrary finite region,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (B : Finset G') (V : D → Config G' n)
  (q : D → Config G n) (a : D)

local notation "st" => (fun t => StepState.mk B ∅ (V t) (q t))

/-- With no fixed input spins the affine source is the physical readout at parents. -/
theorem affine_unmarked (B : Finset G') (V : Config G' n) (q : Config G n)
    (i : RowOf G ⊕ G') :
    X.affine ⟨B,∅,V,q⟩ i = X.phys B (X.parent V) V i := by
  simp [StepOn.affine, StepOn.fixed, StepOn.Near, IsNear]

/-- Uniform ordinary path jets of the unmarked sampled mean in a finite region. -/
theorem unmarked_mean_path (K R N : ℝ) (hK : 0 ≤ K) (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hp : ∀ x ∈ X.free B ∅, LiftFlatScore.JetAt 8
      (fun t => (X.parent (V t) x : Amb n)) a R)
    (hphys : ∀ i ∈ X.rows B ∅, LiftFlatScore.JetAt 8
      (fun t => X.phys B (X.parent (V t)) (V t) i) a N)
    (hD : ∀ i ∈ X.rows B ∅, ∀ x ∈ X.free B ∅, |X.rowK i x| ≤ K)
    (hC : ∀ x ∈ X.free B ∅, ∀ y ∈ X.free B ∅, |X.covK B ∅ x y| ≤ K)
    (x : G) :
    LiftFlatScore.JetAt 8 (fun t => X.mu (st t) x) a
      ((X.free B ∅).card * (X.rows B ∅).card * K ^ 2 * N * (1 + 2 ^ 16 * R ^ 2) ^ 2) := by
  by_cases hx : x ∈ X.free B ∅
  · have he : (fun t => X.mu (st t) x) =
        fun t => tangentMean (X.matD B ∅) (X.matC B ∅)
          (fun y => X.parent (V t) y) (fun i => X.phys B (X.parent (V t)) (V t) i)
          ⟨x,hx⟩ := by
      funext t
      unfold StepOn.mu
      simp only [hx, dite_true, affine_unmarked]
    rw [he]
    simpa using tangentMean_path_jet a (X.matD B ∅) (X.matC B ∅)
      (fun t y => X.parent (V t) y) (fun t i => X.phys B (X.parent (V t)) (V t) i)
      K R N hK hR hN (fun i y => hD i i.2 y y.2)
      (fun y z => hC y y.2 z z.2) (fun y => hp y y.2) (fun i => hphys i i.2) ⟨x,hx⟩
  · have he : (fun t => X.mu (st t) x) = fun _ => 0 := by
      funext t
      unfold StepOn.mu
      simp [hx]
    rw [he]
    exact (LiftFlatScore.JetAt.const 8 (0 : Amb n) a).mono (by simp; positivity)

/-- The affine row evaluation at a varying vector field is linear in the field. -/
theorem affineAt_path_jet (z : D → G → Amb n) (K R N : ℝ)
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hz : ∀ x ∈ X.free B ∅, LiftFlatScore.JetAt 8 (fun t => z t x) a R)
    (i : RowOf G ⊕ G') (hD : ∀ x ∈ X.free B ∅, |X.rowK i x| ≤ K)
    (hphys : LiftFlatScore.JetAt 8
      (fun t => X.phys B (X.parent (V t)) (V t) i) a N) :
    LiftFlatScore.JetAt 8 (fun t => X.affineAt (st t) (z t) i) a
      ((X.free B ∅).card * K * R + N) := by
  have H := weighted_path_sum a (fun x : X.free B ∅ => fun t => z t x)
    (fun x => X.rowK i x) K R hK hR (fun x => hD x x.2) (fun x => hz x x.2)
  have h' := H.add hphys
  have he : (fun t => X.affineAt (st t) (z t) i) =
      fun t => (∑ x : X.free B ∅, X.rowK i x • z t x) +
        X.phys B (X.parent (V t)) (V t) i := by
    funext t
    simp [StepOn.affineAt, affine_unmarked]
    exact (Finset.sum_attach (X.free B ∅) (fun x : G => X.rowK i x • z t x)).symm
  rw [he]
  simpa using h'

end SigmaModel.WindowRetained
