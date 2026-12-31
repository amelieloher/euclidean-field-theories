module

public import SigmaModel.Proofs.Cal.SamplingLaw.Weights

/-!
# Every seed of the vertex draws, P2:L4567, L4586–4592

The sides keep their corner values, so every face boundary is admissible. The output is the
glued field, and every terminal test passes strictly.
-/

public section

namespace SigmaModel.CalSamplingLaw

open Cal Compact GapVertexGeometry

variable {K R n : ℕ} {a₂ cK : ℝ} {cut : PassProfile 1 2} {S : Samplers n}

/-- The corner values of the vertex draws. -/
@[expose] def corners (ω : Vertices R K n) : Site (R / K) (R / K) → Sph n := fun y => (ω y).1

theorem width_bounds (hK : 0 < K) (y : Site (R / K) (R / K)) (i : Fin 2) :
    K ≤ sideLen y i ∧ sideLen y i ≤ 2 * K :=
  ⟨(axis_width hK _).1, (axis_width hK _).2.le⟩

theorem side_admissible (hK : 2 ≤ K) (c : Site (R / K) (R / K) → Sph n)
    (y : Site (R / K) (R / K)) (i : Fin 2) : boundaryAdmissible K (sideBd c y i) := by
  intro x x' he
  have len := width_two hK y i
  have ends (t : Cal.boundary (sideLen y i) 0) : t.val.1.val = 0 ∨
      t.val.1.val = sideLen y i := by
    simpa [Cal.boundary] using t.property
  rcases he with ⟨h, -⟩ | ⟨-, h⟩
  · rcases ends x with e | e <;> rcases ends x' with e' | e' <;> omega
  · have := x.val.2.isLt
    have := x'.val.2.isLt
    omega

/-- The side values are the filled sides, of positive weight, with a normaliser in
`[cK, 1]`. -/
theorem side_facts (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK) (ω : Vertices R K n)
    (y : Site (R / K) (R / K)) (i : Fin 2) :
    fill (sideBd (corners ω) y i) (sideOutput S ω y i) = sideOutput S ω y i ∧
      0 < pieceWeight K a₂ cut (sideOutput S ω y i) ∧
      cK ≤ pieceZ K a₂ cut (sideBoundary ω y i) ∧
      pieceZ K a₂ cut (sideBoundary ω y i) ≤ 1 := by
  have hl := width_bounds (by omega : 0 < K) y i
  have h := (hS _ _ hl.1 hl.2 (Or.inl rfl)).2 _ (side_admissible hK (corners ω) y i)
  have hu := h.2.2.2 ((ω y).2 ⟨i.val, by omega⟩)
  refine ⟨?_, hu.2, h.1, h.2.1⟩
  funext k
  unfold fill
  split_ifs with hk
  · exact (hu.1 ⟨k, hk⟩).symm
  · rfl

theorem sideFill_output (hK : 2 ≤ K) (hS : S.PiecesValid K a₂ cut cK) (ω : Vertices R K n) :
    sideFill (corners ω) (sideOutput S ω) = sideOutput S ω :=
  funext fun y => funext fun i => (side_facts hK hS ω y i).1

private theorem side_chord [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (hS : S.PiecesValid K a₂ cut cK) (ω : Vertices R K n) (uf : Faces R K n)
    (y : Site (R / K) (R / K)) (i : Fin 2) {t : ℕ} (ht : t < sideLen y i) :
    ‖(glue (corners ω) (sideOutput S ω) uf (sideSite y i t) : Amb n) -
      (glue (corners ω) (sideOutput S ω) uf (sideSite y i (t+1)) : Amb n)‖ ≤ 16 / (K : ℝ) := by
  have hp := (side_facts hK hS ω y i).2.1
  rw [← (side_facts hK hS ω y i).1,
    side_weight (uf := uf) hK hW y i] at hp
  have hf : factor K cut (glue (corners ω) (sideOutput S ω) uf) 8 (sideSite y i t)
      (sideSite y i (t+1)) ≠ 0 := fun h =>
    hp.ne' (Finset.prod_eq_zero (Finset.mem_range.2 ht) h)
  have h2 := lt_of_not_ge fun h => hf (cut.zero _ h)
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  rw [le_div_iff₀ hKR, mul_comm]
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 8)] at h2
  linarith

theorem face_admissible [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (hS : S.PiecesValid K a₂ cut cK) (ω : Vertices R K n) (y : Site (R / K) (R / K)) :
    boundaryAdmissible K (faceBd (corners ω) (sideOutput S ω) y) := by
  intro t u h
  set uf : Faces R K n := faceOutput S ω with huf
  have glued (z : Cal.boundary (sideLen y 0) (sideLen y 1)) :
      faceBd (corners ω) (sideOutput S ω) y z =
        glue (corners ω) (sideOutput S ω) uf (at_ y z.val.1.val z.val.2.val) := by
    conv_lhs => rw [← sideFill_output hK hS ω]
    exact faceBd_glue hK hW y z
  rw [glued t, glued u]
  have h0 := width_two hK y 0
  have h1 := width_two hK y 1
  have bd (v : Cal.boundary (sideLen y 0) (sideLen y 1)) :
      v.val.1.val = 0 ∨ v.val.1.val = sideLen y 0 ∨
        v.val.2.val = 0 ∨ v.val.2.val = sideLen y 1 := by
    simpa [Cal.boundary, show 0 < sideLen y 1 by omega] using v.property
  have bt := bd t
  have bu := bd u
  have ua := u.val.1.isLt
  have ub := u.val.2.isLt
  rcases h with ⟨he, hj⟩ | ⟨hi, he⟩
  · have hj := congrArg Fin.val hj
    rw [← hj, ← he]
    have : t.val.2.val = 0 ∨ t.val.2.val = sideLen y 1 := by omega
    rcases this with hlo | hhi
    · rw [hlo]
      exact side_chord hK hW hS ω uf y 0 (t := t.val.1.val) (by omega)
    · rw [hhi, at_up hW, at_up hW]
      refine side_chord hK hW hS ω uf (y + step (R / K) (R / K) 1) 0 (t := t.val.1.val) ?_
      rw [sideLen_up]
      omega
  · have hi := congrArg Fin.val hi
    rw [← hi, ← he]
    have : t.val.1.val = 0 ∨ t.val.1.val = sideLen y 0 := by omega
    rcases this with hlo | hhi
    · rw [hlo]
      exact side_chord hK hW hS ω uf y 1 (t := t.val.2.val) (by omega)
    · rw [hhi, at_right hW, at_right hW]
      refine side_chord hK hW hS ω uf (y + step (R / K) (R / K) 0) 1 (t := t.val.2.val) ?_
      rw [sideLen_right]
      omega

/-- The face values are the filled faces, of positive weight, with a normaliser in
`[cK, 1]`. -/
theorem face_facts [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (hS : S.PiecesValid K a₂ cut cK) (ω : Vertices R K n) (y : Site (R / K) (R / K)) :
    fill (faceBd (corners ω) (sideOutput S ω) y) (faceOutput S ω y) = faceOutput S ω y ∧
      0 < pieceWeight K a₂ cut (faceOutput S ω y) ∧
      cK ≤ pieceZ K a₂ cut (faceBoundary S ω y) ∧
      pieceZ K a₂ cut (faceBoundary S ω y) ≤ 1 := by
  have hw := width_bounds (by omega : 0 < K) y 0
  have hh := width_bounds (by omega : 0 < K) y 1
  have h := (hS _ _ hw.1 hw.2 (Or.inr hh)).2 _ (face_admissible hK hW hS ω y)
  have hu := h.2.2.2 ((ω y).2 2)
  refine ⟨?_, hu.2, h.1, h.2.1⟩
  funext k
  unfold fill
  split_ifs with hk
  · exact (hu.1 ⟨k, hk⟩).symm
  · rfl

theorem output_glue [NeZero R] [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (hS : S.PiecesValid K a₂ cut cK) (ω : Vertices R K n) :
    output S ω = glue (corners ω) (sideOutput S ω) (faceOutput S ω) := by
  refine outF_glue (c := corners ω) (by omega) (faceOutput S ω) fun y k => ?_
  have h := face_glue (c := corners ω) (us := sideOutput S ω) (uf := faceOutput S ω) hK hW y k
  rw [sideFill_output hK hS, (face_facts hK hW hS ω y).1] at h
  exact h

theorem pass_pos [NeZero R] [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (hS : S.PiecesValid K a₂ cut cK) (ω : Vertices R K n) (e : Bond R) :
    0 < terminalPass K 8 a₂ cut (output S ω) e := by
  have nonneg (e : Bond R) : 0 ≤ terminalPass K 8 a₂ cut (output S ω) e := (cut.bounds _).1
  have hp : 0 < ∏ e : Bond R, terminalPass K 8 a₂ cut (output S ω) e := by
    rw [output_glue hK hW hS, prod_pass hK hW]
    refine mul_pos (Finset.prod_pos fun y _ => Finset.prod_pos fun i _ => ?_)
      (Finset.prod_pos fun y _ => ?_)
    · rw [(side_facts hK hS ω y i).1]
      exact (side_facts hK hS ω y i).2.1
    · rw [sideFill_output hK hS, (face_facts hK hW hS ω y).1]
      exact (face_facts hK hW hS ω y).2.1
  exact (nonneg e).lt_of_ne fun h => hp.ne' (Finset.prod_eq_zero (Finset.mem_univ e) h.symm)

/-- Passing every terminal test gives the closed chord bounds. -/
theorem admissible_of_pass (hK : 0 < K) (ha : 8 ≤ a₂) (q : Config (Site R R) n)
    (h : ∀ e : Bond R, terminalPass K 8 a₂ cut q e ≠ 0) :
    outputAdmissible (K := K) a₂ q := by
  intro e
  have he := h e
  unfold terminalPass at he
  dsimp only at he
  set s : ℝ := if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis K R then 8 else a₂
    with hs
  have hs0 : 0 < s := by rw [hs]; split_ifs <;> linarith
  have h2 := lt_of_not_ge fun h => he (cut.zero _ h)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [le_div_iff₀ hKR, mul_comm]
  exact ((div_lt_iff₀ hs0).1 h2).le

/-- The output changes only on the closed faces around the changed vertices. -/
theorem output_local [NeZero R] [NeZero (R / K)] (hK : 0 < K)
    (D : Finset (Site (R / K) (R / K))) (ω ω' : Vertices R K n) (h : ∀ y ∉ D, ω y = ω' y)
    (x : Site R R) (hx : x ∉ incidentSet (R := R) (K := K) D) :
    output S ω x = output S ω' x := by
  set y := owner R K x with hy
  have mem : x ∈ faceSites (R := R) (K := K) y := by
    obtain ⟨h1, h2, h3⟩ := at_decomp hK x
    exact Finset.mem_image.2 ⟨(⟨_, Nat.lt_succ_of_lt h1⟩, ⟨_, Nat.lt_succ_of_lt h2⟩),
      Finset.mem_univ _, h3⟩
  have agree (v : Site (R / K) (R / K))
      (hv : faceSites (R := R) (K := K) y ⊆ incident v) : ω v = ω' v :=
    h v fun hvD => hx (Finset.mem_biUnion.2 ⟨v, hvD, hv mem⟩)
  have h0 : ω y = ω' y := agree y fun z hz => by
    simp only [incident, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hz))
  have h1 : ω (y + step (R / K) (R / K) 0) = ω' (y + step (R / K) (R / K) 0) :=
    agree _ fun z hz => by
      simp only [incident, Finset.mem_union, add_sub_cancel_right]
      exact Or.inl (Or.inl (Or.inr hz))
  have h2 : ω (y + step (R / K) (R / K) 1) = ω' (y + step (R / K) (R / K) 1) :=
    agree _ fun z hz => by
      simp only [incident, Finset.mem_union, add_sub_cancel_right]
      exact Or.inl (Or.inr hz)
  have h3 : ω (y + step (R / K) (R / K) 0 + step (R / K) (R / K) 1) =
      ω' (y + step (R / K) (R / K) 0 + step (R / K) (R / K) 1) := agree _ fun z hz => by
    have e : y + step (R / K) (R / K) 0 + step (R / K) (R / K) 1 -
        step (R / K) (R / K) 0 - step (R / K) (R / K) 1 = y := by abel
    simp only [incident, Finset.mem_union, e]
    exact Or.inr hz
  have h3' : ω (y + step (R / K) (R / K) 1 + step (R / K) (R / K) 0) =
      ω' (y + step (R / K) (R / K) 1 + step (R / K) (R / K) 0) := by
    rw [add_right_comm y]
    exact h3
  have side (v : Site (R / K) (R / K)) (i : Fin 2) (a : ω v = ω' v)
      (b : ω (v + step (R / K) (R / K) i) = ω' (v + step (R / K) (R / K) i)) (t : ℕ) :
      sideRead S ω v i t = sideRead S ω' v i t := by
    have hb : sideBoundary ω v i = sideBoundary ω' v i := by
      funext z
      simp only [sideBoundary, corner, a, b]
    simp only [sideRead, sideOutput, corner, hb, a]
  have hface : faceBoundary S ω y = faceBoundary S ω' y := by
    funext z
    simp only [faceBoundary, side y 0 h0 h1, side y 1 h0 h2, side _ 0 h2 h3',
      side _ 1 h1 h3]
  change boxRead (faceOutput S ω y) _ _ (corner ω y) = boxRead (faceOutput S ω' y) _ _ (corner ω' y)
  simp only [faceOutput, corner, hface, h0]

end SigmaModel.CalSamplingLaw
