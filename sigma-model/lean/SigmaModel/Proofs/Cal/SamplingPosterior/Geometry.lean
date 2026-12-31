module

public import SigmaModel.Proofs.Gap.VertexGeometry.SamplingBoundary

/-!
# Reading the sampled pieces, P2:L4565–4567, P2:L4604

A half-open cell is read directly from the output. Its closed lower sides and the
boundary of its closed face are read using the neighbouring half-open cells.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.CalSamplingPosterior

open Cal Compact GapVertexGeometry GapOutputInterior

variable {K R n : ℕ} {a₂ cK : ℝ} {cut : PassProfile 1 2} {S : Samplers n}
variable [NeZero (R / K)]

abbrev Grid (R K : ℕ) := Site (R / K) (R / K)
abbrev Field (R n : ℕ) := Config (Site R R) n
abbrev SideData {R K : ℕ} (n : ℕ) (y : Grid R K) :=
  (i : Fin 2) → Config (Box (sideLen y i) 0) n
abbrev SideBd {R K : ℕ} (n : ℕ) (y : Grid R K) :=
  (i : Fin 2) → Config (Cal.boundary (sideLen y i) 0) n
abbrev FaceData {R K : ℕ} (n : ℕ) (y : Grid R K) :=
  Config (Fin (sideLen y 0) × Fin (sideLen y 1)) n
abbrev FaceBd {R K : ℕ} (n : ℕ) (y : Grid R K) :=
  Config (Cal.boundary (sideLen y 0) (sideLen y 1)) n

@[expose] def cellSite (y : Grid R K) (a b : ℕ) : Site R R :=
  spinSite R K y + ((a : ZMod R), (b : ZMod R))

@[expose] def sideSite (y : Grid R K) (i : Fin 2) (a : ℕ) : Site R R :=
  cellSite y (if i = 0 then a else 0) (if i = 0 then 0 else a)

private theorem cell_right (hW : 2 ≤ R / K) (y : Grid R K) (b : ℕ) :
    cellSite y (sideLen y 0) b = cellSite (y + step (R/K) (R/K) 0) 0 b := by
  apply Prod.ext
  · change (terminalStart K R y.1.val : ZMod R) + (axisWidth K R y.1.val : ZMod R) =
      (terminalStart K R (y.1 + 1).val : ZMod R) + ((0 : ℕ) : ZMod R)
    rw [axis_start_succ hW, Nat.cast_zero, add_zero]
  · change (terminalStart K R y.2.val : ZMod R) + (b : ZMod R) =
      (terminalStart K R (y.2 + 0).val : ZMod R) + (b : ZMod R)
    rw [add_zero]

private theorem cell_up (hW : 2 ≤ R / K) (y : Grid R K) (a : ℕ) :
    cellSite y a (sideLen y 1) = cellSite (y + step (R/K) (R/K) 1) a 0 := by
  apply Prod.ext
  · change (terminalStart K R y.1.val : ZMod R) + (a : ZMod R) =
      (terminalStart K R (y.1 + 0).val : ZMod R) + (a : ZMod R)
    rw [add_zero]
  · change (terminalStart K R y.2.val : ZMod R) + (axisWidth K R y.2.val : ZMod R) =
      (terminalStart K R (y.2 + 1).val : ZMod R) + ((0 : ℕ) : ZMod R)
    rw [axis_start_succ hW, Nat.cast_zero, add_zero]

private theorem output_cell (hK : 0 < K) (ω : Vertices R K n) (y : Grid R K)
    {a b : ℕ} (ha : a < sideLen y 0) (hb : b < sideLen y 1) :
    output S ω (cellSite y a b) = boxRead (faceOutput S ω y) a b (corner ω y) := by
  obtain ⟨h₁, h₂⟩ := axis_owner_slot (R := R) hK y.1 ha
  obtain ⟨h₃, h₄⟩ := axis_owner_slot (R := R) hK y.2 hb
  have ho : owner R K (cellSite y a b) = y := Prod.ext h₁ h₃
  have ha' : (cellSite y a b).1.val - terminalStart K R y.1.val = a := by
    simpa only [axisOffset, h₁, cellSite, spinSite, Prod.fst_add] using h₂
  have hb' : (cellSite y a b).2.val - terminalStart K R y.2.val = b := by
    simpa only [axisOffset, h₃, cellSite, spinSite, Prod.snd_add] using h₄
  unfold output
  dsimp only
  erw [ho, ha', hb']

theorem output_corner (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (ω : Vertices R K n) (y : Grid R K) :
    output S ω (spinSite R K y) = corner ω y := by
  have hh := (side_len_bounds (by omega : 0 < K) y 0).1
  have hv := (side_len_bounds (by omega : 0 < K) y 1).1
  rw [← show cellSite y 0 0 = spinSite R K y by simp [cellSite],
    output_cell (by omega) ω y (by omega) (by omega),
    face_read_bottom hK hS ω y (by omega), side_read_start hK hS]

theorem output_side (hK : 2 ≤ K) (hW : 2 ≤ R / K) (hS : S.PiecesValid K a₂ cut cK)
    (ω : Vertices R K n) (y : Grid R K) (i : Fin 2) {t : ℕ} (ht : t ≤ sideLen y i) :
    output S ω (sideSite y i t) = sideRead S ω y i t := by
  have hh := (side_len_bounds (by omega : 0 < K) y 0).1
  have hv := (side_len_bounds (by omega : 0 < K) y 1).1
  rcases lt_or_eq_of_le ht with h | rfl
  · match i with
    | 0 =>
      change output S ω (cellSite y t 0) = _
      rw [output_cell (by omega) ω y h (by omega), face_read_bottom hK hS ω y h.le]
    | 1 =>
      change output S ω (cellSite y 0 t) = _
      rw [output_cell (by omega) ω y (by omega) h, face_read_left hK hS ω y h.le]
  · rw [side_read_end hK hS]
    have he : sideSite y i (sideLen y i) = cellSite (y + step (R/K) (R/K) i) 0 0 := by
      match i with
      | 0 => exact cell_right hW y 0
      | 1 => exact cell_up hW y 0
    rw [he]
    have hzero (z : Grid R K) : cellSite z 0 0 = spinSite R K z := by simp [cellSite]
    rw [hzero, output_corner hK hS]

@[expose] def readSide (q : Field R n) (y : Grid R K) : SideData n y :=
  fun i z => q (sideSite y i z.1.val)

@[expose] def readSideBd (q : Field R n) (y : Grid R K) : SideBd n y :=
  fun i z => q (sideSite y i z.val.1.val)

@[expose] def readFaceBd (q : Field R n) (y : Grid R K) : FaceBd n y :=
  fun z => q (cellSite y z.val.1.val z.val.2.val)

@[expose] def readFace (q : Field R n) (y : Grid R K) : FaceData n y :=
  fun z => q (cellSite y z.1.val z.2.val)

theorem readSide_output (hK : 2 ≤ K) (hW : 2 ≤ R / K) (hS : S.PiecesValid K a₂ cut cK)
    (ω : Vertices R K n) (y : Grid R K) : readSide (output S ω) y = sideOutput S ω y := by
  funext i z
  rw [readSide, output_side hK hW hS ω y i (Nat.le_of_lt_succ z.1.isLt),
    sideRead, boxRead, dite_eq_left z.1.isLt, dite_eq_left Nat.zero_lt_one]
  apply congrArg (sideOutput S ω y i)
  have h := z.2.isLt
  exact Prod.ext (Fin.ext rfl) (Fin.ext (by change 0 = z.2.val; omega))

theorem readSideBd_output (hK : 2 ≤ K) (hW : 2 ≤ R / K) (hS : S.PiecesValid K a₂ cut cK)
    (ω : Vertices R K n) (y : Grid R K) : readSideBd (output S ω) y = sideBoundary ω y := by
  funext i z
  have hlen := (side_len_bounds (by omega : 0 < K) y i).1
  have hz : z.val.1.val = 0 ∨ z.val.1.val = sideLen y i := by
    simpa [Cal.boundary] using z.prop
  rw [readSideBd, output_side hK hW hS ω y i (Nat.le_of_lt_succ z.val.1.isLt)]
  rcases hz with h | h
  · simp [sideBoundary, h, side_read_start hK hS]
  · simp [sideBoundary, h, show sideLen y i ≠ 0 by omega, side_read_end hK hS]

theorem readFaceBd_output (hK : 2 ≤ K) (hW : 2 ≤ R / K) (hS : S.PiecesValid K a₂ cut cK)
    (ω : Vertices R K n) (y : Grid R K) : readFaceBd (output S ω) y = faceBoundary S ω y := by
  funext z
  have hv := (side_len_bounds (by omega : 0 < K) y 1).1
  have hz : z.val.1.val = 0 ∨ z.val.1.val = sideLen y 0 ∨
      z.val.2.val = 0 ∨ z.val.2.val = sideLen y 1 := by
    simpa [Cal.boundary, show 0 < sideLen y 1 by omega] using z.prop
  have ha := Nat.le_of_lt_succ z.val.1.isLt
  have hb := Nat.le_of_lt_succ z.val.2.isLt
  unfold readFaceBd faceBoundary
  split_ifs with h₀ h₁ h₂
  · rw [h₀]
    exact output_side hK hW hS ω y 0 ha
  · rw [h₁, cell_up hW]
    have he : sideLen (y + step (R/K) (R/K) 1) 0 = sideLen y 0 := by
      simp [sideLen, show (step (R/K) (R/K) 1).1 = 0 from rfl]
    exact output_side hK hW hS ω _ 0 (he.symm ▸ ha)
  · rw [h₂]
    exact output_side hK hW hS ω y 1 hb
  · rw [show z.val.1.val = sideLen y 0 by omega, cell_right hW]
    have he : sideLen (y + step (R/K) (R/K) 0) 1 = sideLen y 1 := by
      simp [sideLen, show (step (R/K) (R/K) 0).2 = 0 from rfl]
    exact output_side hK hW hS ω _ 1 (he.symm ▸ hb)

/-- Restrict a closed face value to the half-open cell. -/
@[expose] def restrictFace (y : Grid R K)
    (v : Config (Box (sideLen y 0) (sideLen y 1)) n) : FaceData n y :=
  fun z => v (z.1.castSucc,z.2.castSucc)

theorem readFace_output (hK : 0 < K) (ω : Vertices R K n) (y : Grid R K) :
    readFace (output S ω) y = restrictFace y (faceOutput S ω y) := by
  funext z
  rw [readFace, output_cell hK ω y z.1.isLt z.2.isLt]
  rw [boxRead, dite_eq_left (Nat.lt_succ_of_lt z.1.isLt),
    dite_eq_left (Nat.lt_succ_of_lt z.2.isLt), restrictFace]
  congr 1

omit [NeZero (R / K)] in
theorem cellSite_mem_incident (y : Grid R K) (z : Box (sideLen y 0) (sideLen y 1)) :
    cellSite y z.1.val z.2.val ∈ incident (R := R) (K := K) y := by
  have h : cellSite y z.1.val z.2.val ∈ faceSites y :=
    Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))

omit [NeZero (R / K)] in
theorem sideSite_mem_incident (y : Grid R K) (i : Fin 2) {t : ℕ} (ht : t ≤ sideLen y i) :
    sideSite y i t ∈ incident (R := R) (K := K) y := by
  match i with
  | 0 => exact cellSite_mem_incident y (⟨t, Nat.lt_succ_of_le ht⟩,0)
  | 1 => exact cellSite_mem_incident y (0,⟨t, Nat.lt_succ_of_le ht⟩)

omit [NeZero (R / K)] in
theorem spinSite_mem_incident (y : Grid R K) :
    spinSite R K y ∈ incident (R := R) (K := K) y := by
  have h : cellSite y 0 0 = spinSite R K y := by simp [cellSite]
  rw [← h]
  exact cellSite_mem_incident y (0,0)

variable [NeZero R]

/-- Assemble disjoint half-open faces into the terminal field. -/
@[expose] def paint (hK : 0 < K) (v : ∀ y : Grid R K, FaceData n y) : Field R n :=
  fun x => v (owner R K x)
    (⟨axisOffset K R x.1, (axis_slot hK x.1).1⟩, ⟨axisOffset K R x.2, (axis_slot hK x.2).1⟩)

theorem measurable_paint (hK : 0 < K) :
    Measurable (paint (R := R) (n := n) hK) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem paint_output (hK : 0 < K) (ω : Vertices R K n) :
    paint hK (fun y => restrictFace y (faceOutput S ω y)) = output S ω := by
  funext x
  have ha : axisOffset K R x.1 < sideLen (owner R K x) 0 + 1 :=
    Nat.lt_succ_of_lt (axis_slot hK x.1).1
  have hb : axisOffset K R x.2 < sideLen (owner R K x) 1 + 1 :=
    Nat.lt_succ_of_lt (axis_slot hK x.2).1
  change _ = boxRead (faceOutput S ω (owner R K x)) (axisOffset K R x.1)
    (axisOffset K R x.2) (corner ω (owner R K x))
  rw [boxRead, dite_eq_left ha, dite_eq_left hb]
  unfold paint restrictFace
  congr 1

end SigmaModel.CalSamplingPosterior
