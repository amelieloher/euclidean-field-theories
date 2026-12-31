module

public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Defs.Exp.Opened

/-! Transport of the rotation-jet estimates under translations (L7073, L7079). -/

public section

namespace SigmaModel.CountRawKept

open scoped Classical

variable {G : Type} [AddCommGroup G] {n r : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {T : Periods G} {u N : ℝ} {o : G} {E : Finset (EdgeOf G)}
  {f : Config G n → 𝕜}

/-- Translation of the configuration, graph and anchor preserves the rotation-jet budget. -/
theorem jetLe_translate (a : G) (h : T.JetLe r u o E f N) :
    T.JetLe r u (o + a) (E.image fun e => (e.1 + a, e.2))
      (fun q => f (fun x => q (x + a))) N := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b, hb, ?_⟩
  intro m hm q hq A hA
  let q' : Config G n := fun x => q (x + a)
  let A' : Fin m → G → Skew n := fun j x => A j (x + a)
  have hq' (e : EdgeOf G) (he : e ∈ E) : ‖T.diff q' e‖ < 4 * u := by
    have h1 := hq (e.1 + a, e.2) (Finset.mem_image_of_mem _ he)
    have heq : T.diff q' e = T.diff q (e.1 + a, e.2) := by
      simp [Periods.diff, Periods.tip, q', add_right_comm]
    rw [heq]
    exact h1
  have hA' j x v : ‖Matrix.toEuclideanLin (A' j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖ := by
    have h1 := hA j (x + a) v
    simpa [A', Periods.graphDist, add_sub_add_right_eq_sub] using h1
  have heq : (fun z : Fin m → ℝ => f (fun x => rotateSpins A z q (x + a))) =
      fun z => f (rotateSpins A' z q') := rfl
  rw [heq]
  exact h m hm q' hq' A' hA'

/-- Whole-block shifts act bijectively on the labels. -/
theorem shiftLabel_inv (g : StepGrid) (a : Lattice) (l : StepLabel Lattice Lattice) :
    shiftLabel g (-a) (shiftLabel g a l) = l := by
  classical
  cases l with
  | old P J =>
    simp only [shiftLabel, StepLabel.map, Matrix.mulVec_neg, Finset.image_image]
    simp [Function.comp_def]
  | term k o P r =>
    simp only [shiftLabel, StepLabel.map, Finset.image_image]
    simp [Function.comp_def]
  | prof l =>
    cases l <;> simp [shiftLabel, StepLabel.map, Matrix.mulVec_neg]
  | _ => simp [shiftLabel, StepLabel.map, Matrix.mulVec_neg]

/-- Internal bonds translate together with their site set. -/
theorem bondsIn_translate (T : Periods G) (P : Finset G) (a : G) :
    T.bondsIn (P.image (· + a)) = (T.bondsIn P).image (fun e => (e.1 + a, e.2)) := by
  classical
  ext e
  simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩
    refine ⟨(x, e.2), ⟨hx, ?_⟩, Prod.ext hxe rfl⟩
    have he : y = T.tip (x, e.2) := by
      apply add_right_cancel (b := a)
      rw [hye, Periods.tip, ← hxe]
      simp [Periods.tip, add_right_comm]
    rwa [← he]
  · rintro ⟨e', ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨e'.1, hx, rfl⟩, ⟨T.tip e', hy, by simp [Periods.tip, add_right_comm]⟩⟩

end SigmaModel.CountRawKept
