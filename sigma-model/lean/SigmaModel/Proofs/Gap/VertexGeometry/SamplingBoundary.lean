module

public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Proofs.Gap.VertexGeometry.Axis

/-!
# Side and face values for GapOutputInterior, P2:L4564–4567, L6187

At every seed, a side sampler fixes its endpoints. The side chord bounds make
the resulting face boundary admissible, so face samplers fix those values.
-/

public section

namespace SigmaModel.GapOutputInterior

open Cal Compact

variable {K R n : ℕ} {a₂ cK : ℝ} {cut : PassProfile 1 2} {S : Samplers n}

theorem side_len_bounds (hK : 0 < K) (y : Site (R / K) (R / K)) (i : Fin 2) :
    K ≤ sideLen y i ∧ sideLen y i < 2 * K :=
  GapVertexGeometry.axis_width hK _

private theorem side_data (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (p : Vertices R K n) (y : Site (R / K) (R / K)) (i : Fin 2) :
    (∀ x : Cal.boundary (sideLen y i) 0, sideOutput S p y i x.val = sideBoundary p y i x) ∧
      0 < pieceWeight K a₂ cut (sideOutput S p y i) := by
  have hl := side_len_bounds (by omega : 0 < K) y i
  have ha : boundaryAdmissible K (sideBoundary p y i) := by
    intro x x' he
    have endpts (t : Cal.boundary (sideLen y i) 0) : t.val.1.val = 0 ∨
        t.val.1.val = sideLen y i := by
      simpa [Cal.boundary] using t.property
    rcases he with ⟨hh,-⟩ | ⟨-,hv⟩
    · rcases endpts x with h | h <;> rcases endpts x' with h' | h' <;> omega
    · have := x.val.2.isLt
      have := x'.val.2.isLt
      omega
  exact ((hS _ _ hl.1 hl.2.le (Or.inl rfl)).2 _ ha).2.2.2 _

theorem side_read_start (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (p : Vertices R K n) (y : Site (R / K) (R / K)) (i : Fin 2) :
    sideRead S p y i 0 = corner p y := by
  let x : Cal.boundary (sideLen y i) 0 := ⟨(0,0), by simp [Cal.boundary]⟩
  have h := (side_data hK hS p y i).1 x
  simpa [x, sideRead, boxRead, sideBoundary] using h

theorem side_read_end (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (p : Vertices R K n) (y : Site (R / K) (R / K)) (i : Fin 2) :
    sideRead S p y i (sideLen y i) = corner p (y + step (R / K) (R / K) i) := by
  let x : Cal.boundary (sideLen y i) 0 :=
    ⟨(⟨sideLen y i, Nat.lt_succ_self _⟩, 0), by simp [Cal.boundary]⟩
  have h := (side_data hK hS p y i).1 x
  have hp : sideLen y i ≠ 0 := by have := (side_len_bounds (by omega : 0 < K) y i).1; omega
  simpa [x, sideRead, boxRead, sideBoundary, hp] using h

private theorem side_read_chord (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (p : Vertices R K n) (y : Site (R / K) (R / K)) (i : Fin 2) {j : ℕ}
    (hj : j + 1 ≤ sideLen y i) :
    ‖(sideRead S p y i j : Amb n) - (sideRead S p y i (j + 1) : Amb n)‖ ≤ 16 / (K : ℝ) := by
  let x : Box (sideLen y i) 0 := (⟨j, by omega⟩, 0)
  let x' : Box (sideLen y i) 0 := (⟨j+1, by omega⟩, 0)
  have he : (x, x') ∈ pieceBonds (sideLen y i) 0 := by simp [pieceBonds, x, x']
  have hp := (side_data hK hS p y i).2
  have hf : cut.f (K * ‖(sideOutput S p y i x : Amb n) -
      (sideOutput S p y i x' : Amb n)‖ / 8) ≠ 0 := by
    intro hz
    apply hp.ne'
    unfold pieceWeight
    exact Finset.prod_eq_zero he (by simpa using hz)
  have ht := lt_of_not_ge fun h => hf (cut.zero _ h)
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hnorm : ‖(sideOutput S p y i x : Amb n) - (sideOutput S p y i x' : Amb n)‖ ≤
      16 / (K : ℝ) := by
    apply (le_div_iff₀ hKR).2
    linarith [show (K : ℝ) * ‖(sideOutput S p y i x : Amb n) -
      (sideOutput S p y i x' : Amb n)‖ / 8 < 2 from ht]
  simpa [sideRead, boxRead, x, x', show j < sideLen y i + 1 by omega,
    show j + 1 < sideLen y i + 1 by omega] using hnorm

private theorem width_shift (y : Site (R / K) (R / K)) :
    sideLen (y + step (R / K) (R / K) 1) 0 = sideLen y 0 := by
  simp [sideLen, show (step (R / K) (R / K) 1).1 = 0 from rfl]

private theorem height_shift (y : Site (R / K) (R / K)) :
    sideLen (y + step (R / K) (R / K) 0) 1 = sideLen y 1 := by
  simp [sideLen, show (step (R / K) (R / K) 0).2 = 0 from rfl]

private theorem face_side_values (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (p : Vertices R K n) (y : Site (R / K) (R / K))
    (t : Cal.boundary (sideLen y 0) (sideLen y 1)) :
    (t.val.2.val = 0 → faceBoundary S p y t = sideRead S p y 0 t.val.1.val) ∧
    (t.val.2.val = sideLen y 1 →
      faceBoundary S p y t = sideRead S p (y + step (R / K) (R / K) 1) 0 t.val.1.val) ∧
    (t.val.1.val = 0 → faceBoundary S p y t = sideRead S p y 1 t.val.2.val) ∧
    (t.val.1.val = sideLen y 0 →
      faceBoundary S p y t = sideRead S p (y + step (R / K) (R / K) 0) 1 t.val.2.val) := by
  have hw : sideLen y 0 ≠ 0 := by have := (side_len_bounds (by omega : 0 < K) y 0).1; omega
  have hh : sideLen y 1 ≠ 0 := by have := (side_len_bounds (by omega : 0 < K) y 1).1; omega
  refine ⟨fun h => by simp [faceBoundary, h], fun h => by simp [faceBoundary, h, hh], ?_, ?_⟩
  · intro hx
    by_cases hlo : t.val.2.val = 0
    · simp [faceBoundary, hx, hlo, side_read_start hK hS]
    by_cases hhi : t.val.2.val = sideLen y 1
    · simp [faceBoundary, hx, hhi, hh, side_read_start hK hS, side_read_end hK hS]
    · simp [faceBoundary, hx, hlo, hhi]
  · intro hx
    by_cases hlo : t.val.2.val = 0
    · simp [faceBoundary, hx, hlo, side_read_start hK hS, side_read_end hK hS]
    by_cases hhi : t.val.2.val = sideLen y 1
    · have ex := hx.trans (width_shift y).symm
      simp only [faceBoundary, hhi, hh, ite_false, ite_true]
      rw [ex, ← height_shift y, side_read_end hK hS, side_read_end hK hS, add_right_comm]
    · simp [faceBoundary, hx, hlo, hhi, hw]

private theorem face_boundary_admissible (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (p : Vertices R K n) (y : Site (R / K) (R / K)) :
    boundaryAdmissible K (faceBoundary S p y) := by
  have hw := (side_len_bounds (by omega : 0 < K) y 0).1
  have hh := (side_len_bounds (by omega : 0 < K) y 1).1
  intro t u h
  have ht := face_side_values hK hS p y t
  have hu := face_side_values hK hS p y u
  have bt (v : Cal.boundary (sideLen y 0) (sideLen y 1)) :
      v.val.1.val = 0 ∨ v.val.1.val = sideLen y 0 ∨
        v.val.2.val = 0 ∨ v.val.2.val = sideLen y 1 := by
    simpa [Cal.boundary, show 0 < sideLen y 1 by omega] using v.property
  rcases h with ⟨he, hj⟩ | ⟨hi, he⟩
  · have h := congrArg Fin.val hj
    have hr : t.val.2.val = 0 ∨ t.val.2.val = sideLen y 1 := by
      have := bt t
      have := bt u
      omega
    have huLt := u.val.1.isLt
    rcases hr with hlo | hhi
    · rw [ht.1 hlo, hu.1 (by omega), ← he]
      exact side_read_chord hK hS p y 0 (by omega)
    · rw [ht.2.1 hhi, hu.2.1 (by omega), ← he]
      exact side_read_chord hK hS p _ 0 (by rw [width_shift]; omega)
  · have h := congrArg Fin.val hi
    have hc : t.val.1.val = 0 ∨ t.val.1.val = sideLen y 0 := by
      have := bt t
      have := bt u
      omega
    have huLt := u.val.2.isLt
    rcases hc with hlo | hhi
    · rw [ht.2.2.1 hlo, hu.2.2.1 (by omega), ← he]
      exact side_read_chord hK hS p y 1 (by omega)
    · rw [ht.2.2.2 hhi, hu.2.2.2 (by omega), ← he]
      exact side_read_chord hK hS p _ 1 (by rw [height_shift]; omega)

theorem face_read_left (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (p : Vertices R K n) (y : Site (R / K) (R / K)) {j : ℕ} (hj : j ≤ sideLen y 1) :
    boxRead (faceOutput S p y) 0 j (corner p y) = sideRead S p y 1 j := by
  have hw := side_len_bounds (by omega : 0 < K) y 0
  have hh := side_len_bounds (by omega : 0 < K) y 1
  let t : Cal.boundary (sideLen y 0) (sideLen y 1) :=
    ⟨(0, ⟨j, by omega⟩), by simp [Cal.boundary]⟩
  have h := ((hS _ _ hw.1 hw.2.le (Or.inr ⟨hh.1, hh.2.le⟩)).2 _
    (face_boundary_admissible hK hS p y)).2.2.2 ((p y).2 2)
  have hval : faceOutput S p y t.val = faceBoundary S p y t := h.1 t
  have he := (face_side_values hK hS p y t).2.2.1 rfl
  simpa [t, boxRead, show j < sideLen y 1 + 1 by omega] using hval.trans he

theorem face_read_bottom (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK)
    (p : Vertices R K n) (y : Site (R / K) (R / K)) {j : ℕ} (hj : j ≤ sideLen y 0) :
    boxRead (faceOutput S p y) j 0 (corner p y) = sideRead S p y 0 j := by
  have hw := side_len_bounds (by omega : 0 < K) y 0
  have hh := side_len_bounds (by omega : 0 < K) y 1
  let t : Cal.boundary (sideLen y 0) (sideLen y 1) :=
    ⟨(⟨j, by omega⟩, 0), by simp [Cal.boundary, show 0 < sideLen y 1 by omega]⟩
  have h := ((hS _ _ hw.1 hw.2.le (Or.inr ⟨hh.1, hh.2.le⟩)).2 _
    (face_boundary_admissible hK hS p y)).2.2.2 ((p y).2 2)
  have hval : faceOutput S p y t.val = faceBoundary S p y t := h.1 t
  have he := (face_side_values hK hS p y t).1 rfl
  simpa [t, boxRead, show j < sideLen y 0 + 1 by omega] using hval.trans he
