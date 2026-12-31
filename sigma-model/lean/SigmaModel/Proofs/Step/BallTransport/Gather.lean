module

public import SigmaModel.Proofs.Step.FoldGather.Geometry

/-! Transport of finite gathered sums for LowBallTransport (L2008–L2010, L2112). -/

public section

namespace SigmaModel

open scoped Classical
open FoldGather

variable {G : Type} [AddCommGroup G] {T : Periods G}

/-- Projecting a graph commutes with taking its set of endpoints. -/
theorem Periods.sites_projEdge_image (T : Periods G) (E : Finset (EdgeOf Lattice)) :
    T.sites (E.image T.projEdge) = (Periods.plane.sites E).image T.proj := by
  simp only [Periods.sites, Finset.image_union, Finset.image_image]
  congr 1
  congr 1
  funext e
  simp [Periods.projEdge, Periods.tip, Periods.step, Periods.plane]

private theorem sites_subset_ball {B : Finset Lattice} {E : Finset (EdgeOf Lattice)}
    (hE : E ⊆ Periods.plane.bondsIn B) : Periods.plane.sites E ⊆ B := by
  intro x hx
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact (mem_bonds.mp (hE he)).1
  · exact (mem_bonds.mp (hE he)).2

/-- Agreement of a smooth family on small keys transports its gathered ball value.
Only the algebraic support conditions of the two families are required. -/
theorem TermFamily.gather_ball_eq_of_agrees {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {F : TermFamily 𝕜 n G} {H : TermFamily 𝕜 n Lattice} {M : ℕ} {w : ℝ}
    (hT : T.Long w) (hw : 4 * (M : ℝ) + 4 ≤ w)
    (hF : ∀ o P E V, ¬ (o ∈ P ∧ T.sites E ⊆ P) → F o P E V = 0)
    (hH : ∀ o P E V, ¬ (o ∈ P ∧ Periods.plane.sites E ⊆ P) → H o P E V = 0)
    (ha : (⟨0, H, 0⟩ : BulkPart 𝕜 n).Agrees T w F 0)
    (Y : G) (V : Config G n) :
    F.gather T M Y (T.ball M Y) (T.bondsIn (T.ball M Y)) V =
      H.gather Periods.plane M (T.lift Y) (Periods.plane.ball M (T.lift Y))
        (Periods.plane.bondsIn (Periods.plane.ball M (T.lift Y))) (fun x => V (T.proj x)) := by
  classical
  let B := Periods.plane.ball M (T.lift Y)
  let D := Periods.plane.bondsIn B
  have hball : B = planeBall (T.lift Y) M := by
    simp [B, Periods.ball, Periods.plane]
  have hB : IsSmallSet w B := by
    refine ⟨T.lift Y, ?_⟩
    intro x hx
    rw [hball] at hx
    rw [planeBall, Finset.mem_filter] at hx
    linarith [hx.2]
  have hBi : B.image T.proj = T.ball M Y := by
    simp [B, Periods.ball, Periods.plane]
  have hw' : 2 < w := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hi := small_inj (by linarith : 0 < w) hT hB
  have hDi : Set.InjOn T.projEdge (D : Set (EdgeOf Lattice)) := by
    intro e he f hf h
    exact edge_inj hi (mem_bonds.mp he).1 (mem_bonds.mp hf).1 h
  have hD : D.image T.projEdge = T.bondsIn (T.ball M Y) :=
    (image_bonds hw' hT hB).trans (congrArg T.bondsIn hBi)
  simp only [TermFamily.gather, Finset.Subset.refl, and_self, ite_true]
  change (∑ P ∈ (T.ball M Y).powerset, ∑ E ∈ (T.bondsIn (T.ball M Y)).powerset,
      F Y P E V) = ∑ P ∈ B.powerset, ∑ E ∈ D.powerset, H (T.lift Y) P E (fun x => V (T.proj x))
  rw [← hD, ← hBi, Finset.powerset_image, Finset.powerset_image]
  rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hi)]
  apply Finset.sum_congr rfl
  intro P hP
  rw [Finset.sum_image (Finset.image_injOn_powerset_of_injOn hDi)]
  apply Finset.sum_congr rfl
  intro E hE
  have hP' := Finset.mem_powerset.mp hP
  have hE' := Finset.mem_powerset.mp hE
  by_cases hv : T.lift Y ∈ P ∧ Periods.plane.sites E ⊆ P
  · obtain ⟨c, hc⟩ := hB
    have hsmall : IsSmallSet w P := ⟨c, fun x hx => hc x (hP' hx)⟩
    simpa only [T.proj_lift] using (ha P E hsmall hv.2 V).1 (T.lift Y) hv.1
  · rw [hH _ _ _ _ hv, hF]
    intro ht
    apply hv
    constructor
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht.1
      have hY : T.lift Y ∈ B := by
        rw [hball]
        simp [planeBall, Finset.mem_Icc, euclNorm]
        constructor
        · intro i
          change T.lift Y i - (M : ℤ) ≤ T.lift Y i
          omega
        · intro i
          change T.lift Y i ≤ T.lift Y i + (M : ℤ)
          omega
      exact (hi (hP' hx) hY (he.trans (T.proj_lift Y).symm)) ▸ hx
    · rw [Periods.sites_projEdge_image] at ht
      exact image_subset_lift hi (sites_subset_ball hE') hP' ht.2

end SigmaModel

