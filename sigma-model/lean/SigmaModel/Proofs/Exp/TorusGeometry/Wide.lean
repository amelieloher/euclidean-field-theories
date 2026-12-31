module

public import SigmaModel.Proofs.Exp.TorusGeometry.Patch

/-! # Projection and lifting of placement balls (L1055, L1471). -/

public section

open scoped Classical

namespace SigmaModel.TorusGeometry

open ObsLoads

variable {G : Type} [AddCommGroup G] {U : Periods G}

/-- The projection of a centred ball is independent of the representative of its centre. -/
theorem ball_image_eq {a b : Lattice} (h : U.proj a = U.proj b) (r : ℝ) :
    (planeBall a r).image U.proj = (planeBall b r).image U.proj := by
  ext y
  constructor <;> intro hy
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨z + (b - a), ?_, by simp [h]⟩
    rw [Tools.mem_plane_ball] at hz ⊢
    rwa [show z + (b - a) - b = z - a by abel]
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨z + (a - b), ?_, by simp [h]⟩
    rw [Tools.mem_plane_ball] at hz ⊢
    rwa [show z + (a - b) - a = z - b by abel]

theorem wide_image (g : StepGrid) (M : ℕ) (t : ℝ) (A : Finset Lattice) :
    wide g U M t (A.image U.proj) = (wide g Periods.plane M t A).image U.proj := by
  ext y
  simp only [wide, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨o, ⟨a, ha, rfl⟩, z, hz, he⟩
    have hh := ball_image_eq (U := U) (U.proj_lift (U.proj a)) (t * M / g.side + 3)
    obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp
      (hh ▸ Finset.mem_image.mpr ⟨z, hz, he⟩)
    exact ⟨b, ⟨a, ha, b, hb, rfl⟩, hby⟩
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, he⟩
    have hh := ball_image_eq (U := U) (U.proj_lift (U.proj a)) (t * M / g.side + 3)
    exact ⟨U.proj a, ⟨a, ha, rfl⟩, Finset.mem_image.mp
      (hh.symm ▸ Finset.mem_image.mpr ⟨b, hb, he⟩)⟩

/-- Each centre belongs to the widened set. -/
theorem subset_wide (g : StepGrid) (M : ℕ) (t : ℝ) (ht : 0 ≤ t) (A : Finset G) :
    A ⊆ wide g U M t A := by
  intro a ha
  refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr
    ⟨U.lift a, (Tools.mem_plane_ball _ _ _).mpr ?_, U.proj_lift a⟩⟩
  rw [sub_self]
  rw [show euclNorm 0 = 0 by simp [euclNorm]]
  positivity

theorem plane_adj_norm {a b : Lattice} (h : Periods.plane.Adj a b) :
    euclNorm (b - a) ≤ 1 := by
  obtain ⟨i, h | h⟩ := h
  · change b = a + unitStep i at h
    rw [h, add_sub_cancel_left]
    exact (euclNorm_le_stepNorm _).trans (by rw [stepNorm_unit, Nat.cast_one])
  · change a = b + unitStep i at h
    rw [h, show b - (b + unitStep i) = -unitStep i by abel, euclNorm_neg]
    exact (euclNorm_le_stepNorm _).trans (by rw [stepNorm_unit, Nat.cast_one])

/-- A connected lift anchored in a small patch and projecting inside it stays in the patch. -/
theorem connected_subset {w : ℝ} {P Q : Finset Lattice} (hw : 2 < w)
    (hU : U.Long w) (hP : IsSmallSet w P) (hQ : Periods.plane.Connected Q)
    {a : Lattice} (ha : a ∈ P) (haQ : a ∈ Q)
    (h : Q.image U.proj ⊆ P.image U.proj) : Q ⊆ P := by
  have hmem {b : Lattice} (hp : Relation.ReflTransGen
      (fun a b => b ∈ Q ∧ Periods.plane.Adj a b) a b) : b ∈ P := by
    induction hp with
    | refl => exact ha
    | tail _ hs ih =>
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hs.1))
      have heq := small_neighbour hw hU hP ih hz (plane_adj_norm hs.2) he.symm
      exact heq.symm ▸ hz
  exact fun b hb => hmem (hQ a haQ b hb)

/-- A widened footprint with centres in the patch lifts inside the patch. -/
theorem wide_subset {w : ℝ} {P A : Finset Lattice} (hw : 2 < w)
    (hU : U.Long w) (hP : IsSmallSet w P) (g : StepGrid) (M : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hA : A ⊆ P) (h : wide g U M t (A.image U.proj) ⊆ P.image U.proj) :
    wide g Periods.plane M t A ⊆ P := by
  let _ : DecidableEq Lattice := Classical.decEq _
  intro z hz
  obtain ⟨a, ha, hz⟩ := Finset.mem_biUnion.mp hz
  change z ∈ (planeBall a (t * M / g.side + 3)).image Periods.plane.proj at hz
  have hId (B : Finset Lattice) : B.image Periods.plane.proj = B := by
    simp [Periods.plane, AddMonoidHom.coe_id]
  rw [hId] at hz
  have hball := Tools.projected_ball_connected Periods.plane a (t * M / g.side + 3)
  rw [hId] at hball
  apply connected_subset hw hU hP hball (hA ha) ?_ ?_ hz
  · apply (Tools.mem_plane_ball _ _ _).mpr
    rw [sub_self]
    rw [show euclNorm 0 = 0 by simp [euclNorm]]
    positivity
  · rw [wide_image] at h
    apply (Finset.image_subset_image ?_).trans h
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨a, ha, by rwa [hId]⟩

end SigmaModel.TorusGeometry


