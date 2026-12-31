module

public import SigmaModel.Proofs.Cal.SamplingLaw.Cells

/-!
# The glued spin field for CalSamplingLaw, P2:L4564–4567

The spin field is read from one corner value, two open sides and one open face per cell. The
side and face pieces with their boundary values filled in are the restrictions of this field.
The identities hold for all values of the draws.
-/

public section

namespace SigmaModel.CalSamplingLaw

open Cal Compact GapVertexGeometry

variable {K R n : ℕ}

/-- The values on the sides of all cells. -/
abbrev Sides (R K n : ℕ) :=
  (y : Site (R / K) (R / K)) → (i : Fin 2) → Config (Box (sideLen y i) 0) n

/-- The values on the faces of all cells. -/
abbrev Faces (R K n : ℕ) :=
  (y : Site (R / K) (R / K)) → Config (Box (sideLen y 0) (sideLen y 1)) n

/-- The boundary values of a side, from the corners. -/
@[expose] def sideBd (c : Site (R / K) (R / K) → Sph n) (y : Site (R / K) (R / K)) (i : Fin 2) :
    Config (Cal.boundary (sideLen y i) 0) n :=
  fun z => if z.val.1.val = 0 then c y else c (y + step (R / K) (R / K) i)

/-- The boundary values of a face, from the sides. -/
@[expose] def faceBd (c : Site (R / K) (R / K) → Sph n) (a : Sides R K n)
    (y : Site (R / K) (R / K)) : Config (Cal.boundary (sideLen y 0) (sideLen y 1)) n :=
  fun z =>
    if z.val.2.val = 0 then boxRead (a y 0) z.val.1.val 0 (c y)
    else if z.val.2.val = sideLen y 1 then
      boxRead (a (y + step (R / K) (R / K) 1) 0) z.val.1.val 0 (c (y + step (R / K) (R / K) 1))
    else if z.val.1.val = 0 then boxRead (a y 1) z.val.2.val 0 (c y)
    else boxRead (a (y + step (R / K) (R / K) 0) 1) z.val.2.val 0
      (c (y + step (R / K) (R / K) 0))

/-- The spin field made of the corners, the side interiors and the face interiors. -/
@[expose] def glue (c : Site (R / K) (R / K) → Sph n) (us : Sides R K n) (uf : Faces R K n) :
    Config (Site R R) n :=
  fun x =>
    if off2 R K x = 0 then
      if off1 R K x = 0 then c (owner R K x)
      else boxRead (us (owner R K x) 0) (off1 R K x) 0 (c (owner R K x))
    else if off1 R K x = 0 then boxRead (us (owner R K x) 1) (off2 R K x) 0 (c (owner R K x))
    else boxRead (uf (owner R K x)) (off1 R K x) (off2 R K x) (c (owner R K x))

/-- The output of given face values. -/
@[expose] def outF (c : Site (R / K) (R / K) → Sph n) (b : Faces R K n) : Config (Site R R) n :=
  fun x => boxRead (b (owner R K x)) (off1 R K x) (off2 R K x) (c (owner R K x))

/-- The site at distance `k` along the side `(y, i)`. -/
@[expose] def sideSite (y : Site (R / K) (R / K)) (i : Fin 2) (k : ℕ) : Site R R :=
  at_ y (if i = 0 then k else 0) (if i = 0 then 0 else k)

theorem sideLen_up (y : Site (R / K) (R / K)) :
    sideLen (y + step (R / K) (R / K) 1) 0 = sideLen y 0 := by
  simp [sideLen, show (step (R / K) (R / K) 1).1 = 0 from rfl]

theorem sideLen_right (y : Site (R / K) (R / K)) :
    sideLen (y + step (R / K) (R / K) 0) 1 = sideLen y 1 := by
  simp [sideLen, show (step (R / K) (R / K) 0).2 = 0 from rfl]

theorem at_right [NeZero (R / K)] (hW : 2 ≤ R / K) (y : Site (R / K) (R / K)) (b : ℕ) :
    at_ y (sideLen y 0) b = at_ (y + step (R / K) (R / K) 0) 0 b := by
  refine Prod.ext ?_ ?_
  · change (terminalStart K R y.1.val : ZMod R) + (axisWidth K R y.1.val : ZMod R) =
      (terminalStart K R (y.1 + 1).val : ZMod R) + ((0 : ℕ) : ZMod R)
    rw [axis_start_succ hW, Nat.cast_zero, add_zero]
  · change (terminalStart K R y.2.val : ZMod R) + (b : ZMod R) =
      (terminalStart K R (y.2 + 0).val : ZMod R) + (b : ZMod R)
    rw [add_zero]

theorem at_up [NeZero (R / K)] (hW : 2 ≤ R / K) (y : Site (R / K) (R / K)) (a : ℕ) :
    at_ y a (sideLen y 1) = at_ (y + step (R / K) (R / K) 1) a 0 := by
  refine Prod.ext ?_ ?_
  · change (terminalStart K R y.1.val : ZMod R) + (a : ZMod R) =
      (terminalStart K R (y.1 + 0).val : ZMod R) + (a : ZMod R)
    rw [add_zero]
  · change (terminalStart K R y.2.val : ZMod R) + (axisWidth K R y.2.val : ZMod R) =
      (terminalStart K R (y.2 + 1).val : ZMod R) + ((0 : ℕ) : ZMod R)
    rw [axis_start_succ hW, Nat.cast_zero, add_zero]

variable {c : Site (R / K) (R / K) → Sph n} {us : Sides R K n} {uf : Faces R K n}

theorem glue_at [NeZero (R / K)] (hK : 0 < K) (y : Site (R / K) (R / K)) {a b : ℕ}
    (ha : a < sideLen y 0) (hb : b < sideLen y 1) :
    glue c us uf (at_ y a b) =
      if b = 0 then if a = 0 then c y else boxRead (us y 0) a 0 (c y)
      else if a = 0 then boxRead (us y 1) b 0 (c y) else boxRead (uf y) a b (c y) := by
  obtain ⟨h1, h2, h3⟩ := decomp_at hK y ha hb
  unfold glue
  rw [h1, h2, h3]

theorem outF_glue [NeZero R] [NeZero (R / K)] (hK : 0 < K) (b : Faces R K n)
    (h : ∀ y (k : Box (sideLen y 0) (sideLen y 1)),
      b y k = glue c us uf (at_ y k.1.val k.2.val)) :
    outF c b = glue c us uf := by
  funext x
  obtain ⟨h1, h2, h3⟩ := at_decomp hK x
  unfold outF boxRead
  rw [dite_eq_left (Nat.lt_succ_of_lt h1), dite_eq_left (Nat.lt_succ_of_lt h2), h]
  exact congrArg _ h3

theorem side_glue [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K) (y : Site (R / K) (R / K))
    (i : Fin 2) (k : Box (sideLen y i) 0) :
    fill (sideBd c y i) (us y i) k = glue c us uf (sideSite y i k.1.val) := by
  have hK0 : 0 < K := by omega
  have h0 := width_two hK y 0
  have h1 := width_two hK y 1
  obtain ⟨⟨t, ht⟩, ⟨z, hz⟩⟩ := k
  have hz0 : z = 0 := by omega
  subst hz0
  have hbd : ((⟨t, ht⟩, 0) : Box (sideLen y i) 0) ∈ Cal.boundary (sideLen y i) 0 ↔
      t = 0 ∨ t = sideLen y i := by simp [Cal.boundary]
  change _ = glue c us uf (sideSite y i t)
  rw [show ((⟨t, ht⟩, ⟨0, hz⟩) : Box (sideLen y i) 0) = (⟨t, ht⟩, 0) from rfl]
  by_cases hlo : t = 0
  · subst hlo
    have e : sideSite y i 0 = at_ (R := R) y 0 0 := by simp [sideSite]
    rw [e, glue_at hK0 y (by omega) (by omega), fill, dite_eq_left (hbd.2 (Or.inl rfl))]
    simp [sideBd]
  by_cases hhi : t = sideLen y i
  · rw [fill, dite_eq_left (hbd.2 (Or.inr hhi))]
    have e : sideSite y i t = at_ (R := R) (y + step (R / K) (R / K) i) 0 0 := by
      rw [hhi]
      match i with
      | 0 => exact at_right hW y 0
      | 1 => exact at_up hW y 0
    have g0 := width_two (R := R) hK (y + step (R / K) (R / K) i) 0
    have g1 := width_two (R := R) hK (y + step (R / K) (R / K) i) 1
    rw [e, glue_at hK0 _ (by omega) (by omega)]
    simp [sideBd, hlo]
  · rw [fill, dite_eq_right (fun h => (hbd.1 h).elim hlo hhi)]
    match i with
    | 0 =>
      have ht' : t < sideLen y 0 := by omega
      change _ = glue c us uf (at_ y t 0)
      rw [glue_at hK0 y ht' (by omega)]
      simp [hlo, boxRead, ht]
    | 1 =>
      have ht' : t < sideLen y 1 := by omega
      change _ = glue c us uf (at_ y 0 t)
      rw [glue_at hK0 y (by omega) ht']
      simp [hlo, boxRead, ht]

/-- The filled sides, from the corners and the side interiors. -/
@[expose] def sideFill (c : Site (R / K) (R / K) → Sph n) (us : Sides R K n) : Sides R K n :=
  fun y i => fill (sideBd c y i) (us y i)

private theorem read_side [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (y : Site (R / K) (R / K)) (i : Fin 2) {t : ℕ} (ht : t ≤ sideLen y i) (e : Sph n) :
    boxRead (sideFill c us y i) t 0 e = glue c us uf (sideSite y i t) := by
  unfold boxRead
  rw [dite_eq_left (Nat.lt_succ_of_le ht), dite_eq_left Nat.zero_lt_one]
  exact side_glue hK hW y i _

theorem faceBd_glue [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K) (y : Site (R / K) (R / K))
    (k : Cal.boundary (sideLen y 0) (sideLen y 1)) :
    faceBd c (sideFill c us) y k = glue c us uf (at_ y k.val.1.val k.val.2.val) := by
  have h0 := width_two hK y 0
  have h1 := width_two hK y 1
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hk⟩ := k
  have hk' : a = 0 ∨ a = sideLen y 0 ∨ b = 0 ∨ b = sideLen y 1 := by
    simpa [Cal.boundary, show 0 < sideLen y 1 by omega] using hk
  change faceBd c (sideFill c us) y ⟨(⟨a, ha⟩, ⟨b, hb⟩), hk⟩ = glue c us uf (at_ y a b)
  unfold faceBd
  dsimp only
  split_ifs with c1 c2 c3
  · rw [read_side (uf := uf) hK hW y 0 (by omega), c1]
    rfl
  · have := sideLen_up (R := R) y
    rw [read_side (uf := uf) hK hW _ 0 (by omega), c2]
    exact congrArg _ (at_up hW y a).symm
  · rw [read_side (uf := uf) hK hW y 1 (by omega), c3]
    rfl
  · have ea : a = sideLen y 0 := by omega
    have := sideLen_right (R := R) y
    rw [read_side (uf := uf) hK hW _ 1 (by omega), ea]
    exact congrArg _ (at_right hW y b).symm

theorem face_glue [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K) (y : Site (R / K) (R / K))
    (k : Box (sideLen y 0) (sideLen y 1)) :
    fill (faceBd c (sideFill c us) y) (uf y) k = glue c us uf (at_ y k.1.val k.2.val) := by
  by_cases hk : k ∈ Cal.boundary (sideLen y 0) (sideLen y 1)
  · rw [fill, dite_eq_left hk]
    exact faceBd_glue hK hW y ⟨k, hk⟩
  · rw [fill, dite_eq_right hk]
    have h1 := width_two hK y 1
    have h := hk
    simp only [Cal.boundary, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h
    have ha := k.1.isLt
    have hb := k.2.isLt
    have hb0 : k.2.val ≠ 0 := fun e => h.2.2 ⟨by omega, Or.inl e⟩
    have hbh : k.2.val ≠ sideLen y 1 := fun e => h.2.2 ⟨by omega, Or.inr e⟩
    rw [glue_at (by omega) y (by omega) (by omega), ite_eq_right hb0, ite_eq_right h.1, boxRead,
      dite_eq_left ha, dite_eq_left hb]

end SigmaModel.CalSamplingLaw
