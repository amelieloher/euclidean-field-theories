module

public import SigmaModel.Statements.Gap.LastParts
public import SigmaModel.Proofs.Gap.VertexGeometry.Incident
public import SigmaModel.Proofs.Gap.VertexGeometry.SamplingBoundary

/-!
# GapOutputInterior: A changed vertex moves the output only in the interior of its four faces

The output on an outer side is the side sample from the corresponding unchanged vertices,
including the corner values. P2:L6187.
-/

public section

namespace SigmaModel

namespace GapOutputInterior

open Cal Compact GapVertexGeometry

variable {K R n : ℕ} {S : Samplers n} {p p' : Vertices R K n}

private theorem side_read_congr (y : Site (R / K) (R / K)) (d : Fin 2)
    (h₀ : p y = p' y) (h₁ : p (y + step (R / K) (R / K) d) = p' (y + step (R / K) (R / K) d))
    (i : ℕ) : sideRead S p y d i = sideRead S p' y d i := by
  have hb : sideBoundary p y d = sideBoundary p' y d := by
    funext x
    simp only [sideBoundary, corner, h₀, h₁]
  simp only [sideRead, sideOutput, corner, hb, h₀]

private theorem face_output_congr (y : Site (R / K) (R / K))
    (h₀ : p y = p' y)
    (h₁ : p (y + step (R / K) (R / K) 0) = p' (y + step (R / K) (R / K) 0))
    (h₂ : p (y + step (R / K) (R / K) 1) = p' (y + step (R / K) (R / K) 1))
    (h₃ : p (y + step (R / K) (R / K) 0 + step (R / K) (R / K) 1) =
      p' (y + step (R / K) (R / K) 0 + step (R / K) (R / K) 1)) :
    faceOutput S p y = faceOutput S p' y := by
  have ht : p (y + step (R / K) (R / K) 1 + step (R / K) (R / K) 0) =
      p' (y + step (R / K) (R / K) 1 + step (R / K) (R / K) 0) := by
    rw [add_right_comm y]
    exact h₃
  have hb : faceBoundary S p y = faceBoundary S p' y := by
    funext v
    simp only [faceBoundary, side_read_congr y 0 h₀ h₁, side_read_congr y 1 h₀ h₂,
      side_read_congr _ 0 h₂ ht, side_read_congr _ 1 h₁ h₃]
  simp only [faceOutput, hb, h₀]

variable [NeZero R] [NeZero (R / K)]

private theorem unaffected_outside_faces (hK : 0 < K) (hW : 2 ≤ R / K)
    {z : Site (R / K) (R / K)} (hp : ∀ y ≠ z, p y = p' y) {x : Site R R}
    (hx : x ∉ incident (K := K) z) : output S p x = output S p' x := by
  let y := owner R K x
  have hv (v : Site (R / K) (R / K)) (h₁ : v.1 = y.1 ∨ v.1 = y.1 + 1)
      (h₂ : v.2 = y.2 ∨ v.2 = y.2 + 1) : v ≠ z := by
    rintro rfl
    apply hx
    rw [incident_eq_rectangle hW, Finset.mem_product]
    have haxis (u : ZMod R) (c : ZMod (R / K))
        (h : c = axisOwner K R u ∨ c = axisOwner K R u + 1) :
        u ∈ cyclicInterval (axisStart K R (c - 1)) (pairLength K R c) := by
      apply mem_axis_pair_of_owner hK hW
      rcases h with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by rw [add_sub_cancel_right])
    exact ⟨haxis x.1 v.1 h₁, haxis x.2 v.2 h₂⟩
  have h₀ := hp y (hv y (Or.inl rfl) (Or.inl rfl))
  have h₁ := hp _ (hv (y + step (R / K) (R / K) 0)
    (Or.inr rfl) (Or.inl (add_zero _)))
  have h₂ := hp _ (hv (y + step (R / K) (R / K) 1)
    (Or.inl (add_zero _)) (Or.inr rfl))
  have h₃ := hp _ (hv (y + step (R / K) (R / K) 0 + step (R / K) (R / K) 1)
    (Or.inr (add_zero _)) (Or.inr (congrArg (· + 1) (add_zero _))))
  change boxRead (faceOutput S p y) (axisOffset K R x.1) (axisOffset K R x.2) (corner p y) =
    boxRead (faceOutput S p' y) (axisOffset K R x.1) (axisOffset K R x.2) (corner p' y)
  rw [face_output_congr y h₀ h₁ h₂ h₃, show corner p y = corner p' y from congrArg Prod.fst h₀]

private theorem owner_ne_of_endpoint (hK : 2 ≤ K) (hW : 3 ≤ R / K)
    (c : ZMod (R / K)) {x : ZMod R}
    (hx : (x - axisStart K R (c - 1)).val = 0 ∨
      (x - axisStart K R (c - 1)).val = pairLength K R c) :
    axisOwner K R x ≠ c ∧ axisOffset K R x = 0 := by
  obtain ⟨h, hzero⟩ := owner_of_axis_endpoint (by omega : 0 < K) (by omega : 2 ≤ R / K) c hx
  have : Fact (1 < R / K) := ⟨by omega⟩
  refine ⟨fun he => ?_, hzero⟩
  rw [he] at h
  rcases h with h | h
  · exact one_ne_zero (by linear_combination h)
  · exact one_ne_zero (by linear_combination -h)

private theorem unchanged_on_owner_side {a₂ cK : ℝ} {cut : PassProfile 1 2}
    (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK) {z : Site (R / K) (R / K)}
    (hp : ∀ y ≠ z, p y = p' y) (x : Site R R)
    (hx : (axisOwner K R x.1 ≠ z.1 ∧ axisOffset K R x.1 = 0) ∨
      (axisOwner K R x.2 ≠ z.2 ∧ axisOffset K R x.2 = 0)) :
    output S p x = output S p' x := by
  let y := owner R K x
  change boxRead (faceOutput S p y) (axisOffset K R x.1) (axisOffset K R x.2) (corner p y) =
    boxRead (faceOutput S p' y) (axisOffset K R x.1) (axisOffset K R x.2) (corner p' y)
  rcases hx with ⟨hne,hzero⟩ | ⟨hne,hzero⟩
  · have hl : axisOffset K R x.2 ≤ sideLen y 1 := (axis_slot (by omega) x.2).1.le
    rw [hzero, face_read_left hK hS p y hl, face_read_left hK hS p' y hl]
    apply side_read_congr y 1 (hp y (fun h => hne (congrArg Prod.fst h)))
    apply hp
    intro h
    have he := congrArg Prod.fst h
    change y.1 + 0 = z.1 at he
    rw [add_zero] at he
    exact hne he
  · have hl : axisOffset K R x.1 ≤ sideLen y 0 := (axis_slot (by omega) x.1).1.le
    rw [hzero, face_read_bottom hK hS p y hl, face_read_bottom hK hS p' y hl]
    apply side_read_congr y 0 (hp y (fun h => hne (congrArg Prod.snd h)))
    apply hp
    intro h
    have he := congrArg Prod.snd h
    change y.2 + 0 = z.2 at he
    rw [add_zero] at he
    exact hne he

end GapOutputInterior

open Cal GapVertexGeometry GapOutputInterior in
theorem GapOutputInterior.proof : GapOutputInterior.Stmt := by
  classical
  intro n _ K R hK hW _ _ a₂ cut _ cK _ S hS z p p' hp x hx
  by_cases hmem : x ∈ incident (K := K) z
  · rw [incident_eq_rectangle (by omega : 2 ≤ R / K), Finset.mem_product] at hmem
    have hl₁ : pairLength K R z.1 + 2 ≤ R := axis_pair_length hK hW z.1
    have hl₂ : pairLength K R z.2 + 2 ≤ R := axis_pair_length hK hW z.2
    have hb₁ := (mem_cyclicInterval_iff_val (by omega : pairLength K R z.1 < R)).1 hmem.1
    have hb₂ := (mem_cyclicInterval_iff_val (by omega : pairLength K R z.2 < R)).1 hmem.2
    rw [mem_incident_interior hK hW] at hx
    apply unchanged_on_owner_side hK hS hp x
    by_cases he : (x.1 - axisStart K R (z.1 - 1)).val = 0 ∨
        (x.1 - axisStart K R (z.1 - 1)).val = pairLength K R z.1
    · exact Or.inl (owner_ne_of_endpoint hK hW z.1 he)
    · exact Or.inr (owner_ne_of_endpoint hK hW z.2 (by omega))
  · exact unaffected_outside_faces (by omega) (by omega) hp hmem

end SigmaModel
