module

public import SigmaModel.Statements.Exp.Bulk
public import SigmaModel.Proofs.Count.RawKept.Translation
public import SigmaModel.Proofs.Exp.ReferenceWindows.Geometry

/-!
# Geometry of WeightTranslation (L1092–L1093, L1471, L1752)
Translation carries the finite regions, labels, and anchors by whole blocks.
-/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

abbrev PlaneStep {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (D : StepData) (F : TermFamily 𝕜 n Lattice) (K : WeightFamily 𝕜 n Lattice) :
    StepOn 𝕜 n Lattice Lattice := ⟨D, Periods.plane, Periods.plane, F, K⟩

abbrev siteShift (a : Lattice) : Lattice → Lattice := (· + a)

abbrev edgeShift (a : Lattice) : EdgeOf Lattice → EdgeOf Lattice :=
  fun e => (e.1 + a, e.2)

theorem siteShift_injective (a : Lattice) : Function.Injective (siteShift a) :=
  fun _ _ h => add_right_cancel h

theorem edgeShift_injective (a : Lattice) : Function.Injective (edgeShift a) :=
  ((Equiv.addRight a).prodCongr (Equiv.refl (Fin 2))).injective

@[simp] theorem tip_shift (a : Lattice) (e : EdgeOf Lattice) :
    Periods.plane.tip (edgeShift a e) = Periods.plane.tip e + a := by
  simp [Periods.tip, add_right_comm]

@[simp] theorem sites_shift (a : Lattice) (E : Finset (EdgeOf Lattice)) :
    Periods.plane.sites (E.image (edgeShift a)) =
      (Periods.plane.sites E).image (siteShift a) := by
  simp only [Periods.sites, Finset.image_union, Finset.image_image, Function.comp_def, tip_shift]
  ext z
  simp only [Finset.mem_union, Finset.mem_image, siteShift]

theorem planeBall_shift (a x : Lattice) (r : ℝ) :
    planeBall (x + a) r = (planeBall x r).image (siteShift a) := by
  ext z
  rw [ExpReferenceWindows.mem_planeBall, Finset.mem_image]
  constructor
  · intro hz
    refine ⟨z - a, (ExpReferenceWindows.mem_planeBall _ _ _).2 ?_, sub_add_cancel _ _⟩
    rwa [show z - a - x = z - (x + a) by abel]
  · rintro ⟨y, hy, rfl⟩
    simpa using (ExpReferenceWindows.mem_planeBall _ _ _).1 hy

theorem wide_shift (g : StepGrid) (a : Lattice) (M : ℕ) (t : ℝ) (P : Finset Lattice) :
    wide g Periods.plane M t (P.image (siteShift a)) =
      (wide g Periods.plane M t P).image (siteShift a) := by
  classical
  have hw (Q : Finset Lattice) (z : Lattice) :
      z ∈ wide g Periods.plane M t Q ↔
        ∃ Y ∈ Q, z ∈ planeBall Y (t * M / g.side + 3) := by
    simp only [wide, Finset.mem_biUnion, Finset.mem_image, Periods.plane, id_eq,
      AddMonoidHom.id_apply, exists_eq_right]
  ext z
  rw [hw, Finset.mem_image]
  constructor
  · rintro ⟨Y, hY, hz⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hY
    rw [planeBall_shift] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x, (hw _ _).2 ⟨y, hy, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := (hw _ _).1 hx
    refine ⟨y + a, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [planeBall_shift]
    exact Finset.mem_image_of_mem _ hxy

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K

theorem place_shift (hg : D.g.IsLawful) (a : Lattice) (l : StepLabel Lattice Lattice)
    (h : ∀ P J, l = .old P J → P.Nonempty) :
    (X).place (shiftLabel D.g a l) = ((X).place l).image (siteShift a) := by
  classical
  have hb (x : Lattice) :
      Periods.plane.blockOf D.g Periods.plane (x + D.g.mat *ᵥ a) =
        Periods.plane.blockOf D.g Periods.plane x + a := hg.index_add x a
  cases l with
  | old P J =>
    have hp := h P J rfl
    simp only [shiftLabel, StepLabel.map, StepOn.place, Finset.image_eq_empty, hp.ne_empty,
      ite_false, blocksOf, Finset.image_image, Function.comp_def, hb, siteShift]
    ext x
    simp only [Finset.mem_image]
  | prof p =>
    cases p <;> simp only [shiftLabel, StepLabel.map, Sum.map_inl, Sum.map_inr,
      StepOn.place, tip_shift, hb, Finset.image_insert, Finset.image_singleton,
      siteShift]
    all_goals (try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]))
  | _ => simp only [shiftLabel, StepLabel.map, StepOn.place, tip_shift, hb,
      Finset.image_insert, Finset.image_singleton, siteShift] <;>
      ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, siteShift]

theorem supp_shift (hg : D.g.IsLawful) (a : Lattice) {C : Finset (StepLabel Lattice Lattice)}
    (hc : (X).ValidSel C) (l : StepLabel Lattice Lattice) (hl : l ∈ C) :
    (X).supp (shiftLabel D.g a l) = ((X).supp l).image (siteShift a) := by
  classical
  have hp : ∀ P J, l = .old P J → P.Nonempty := by
    rintro P J rfl
    obtain ⟨hne, hs⟩ := hc.old P J hl
    obtain ⟨e, he⟩ := hne
    apply Finset.nonempty_of_ne_empty
    intro hp
    have hm : e.1 ∈ Periods.plane.sites J := by
      simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨e, he, rfl⟩
    have := hs hm
    simp [hp] at this
  have hm : (shiftLabel D.g a l).IsMark ↔ l.IsMark := by
    cases l <;> rfl
  unfold StepOn.supp
  rw [if_congr hm rfl rfl, place_shift hg a l hp, wide_shift]

end SigmaModel.ExpTranslation



