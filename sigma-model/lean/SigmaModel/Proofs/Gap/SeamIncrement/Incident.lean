module

public import SigmaModel.Proofs.Gap.SeamIncrement.GridMap

/-! # Incident faces and their images under the seam match, P2:L5821–5823. -/

public section

namespace SigmaModel.GapSeamIncrement

open Cal Compact CompactInitialGrid

variable {K R R' : ℕ}

/-- A square of vertices around a regular source vertex, compared to a full reference mesh. -/
structure MeshPatch (K R R' : ℕ) where
  a : ℕ
  c : ℕ
  offset : ℕ × ℕ
  depth : ℕ
  mesh : 2 ≤ K
  full : R' = K * (R'/K)
  larger : R ≤ R'
  deep : 4 ≤ depth
  left : depth ≤ a
  right : a + depth < R/K
  bottom : depth ≤ c
  top : c + depth < R/K

variable (P : MeshPatch K R R')

@[expose] def MeshPatch.center : Site (R/K) (R/K) := gridPoint _ P.a P.c

@[expose] def MeshPatch.target : Site (R'/K) (R'/K) := gridPoint _ (P.a+P.offset.1) (P.c+P.offset.2)

/-- Comparison radius in graph distance. -/
@[expose] def MeshPatch.radius : ℕ := P.depth - 3

@[expose] def MeshPatch.changed : Finset (Site R R) := incident (K := K) P.center

@[expose] def MeshPatch.changed' : Finset (Site R' R') := incident (K := K) P.target

theorem MeshPatch.width (P : MeshPatch K R R') : R/K ≤ R'/K := Nat.div_le_div_right P.larger

theorem gridPoint_pred_zero (w a c : ℕ) (ha : 0 < a) :
    gridPoint w a c - step w w 0 = gridPoint w (a-1) c := by
  have ha' : a - 1 + 1 = a := by omega
  apply sub_eq_of_eq_add
  rw [gridPoint_step_zero, ha']

theorem gridPoint_pred_one (w a c : ℕ) (hc : 0 < c) :
    gridPoint w a c - step w w 1 = gridPoint w a (c-1) := by
  have hc' : c - 1 + 1 = c := by omega
  apply sub_eq_of_eq_add
  rw [gridPoint_step_one, hc']

private theorem faceSites_rect_of {y : Site (R/K) (R/K)} {a c : ℕ}
    (h₀ : sideLen (R := R) (K := K) y 0 = K)
    (h₁ : sideLen (R := R) (K := K) y 1 = K) (hs : spinSite R K y = gridPoint _ a c) :
    faceSites (R := R) (K := K) y =
      ((Finset.range (K+1)) ×ˢ (Finset.range (K+1))).image
        (fun p => gridPoint _ (a+p.1) (c+p.2)) := by
  classical
  unfold faceSites
  generalize sideLen (R := R) (K := K) y 0 = m at *
  generalize sideLen (R := R) (K := K) y 1 = l at *
  subst m; subst l
  rw [hs]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨p,q⟩, rfl⟩
    exact ⟨(p.val, q.val), ⟨p.isLt, q.isLt⟩, gridPoint_add ..⟩
  · rintro ⟨⟨p,q⟩, ⟨hp,hq⟩, rfl⟩
    exact ⟨(⟨p,hp⟩, ⟨q,hq⟩), (gridPoint_add ..).symm⟩

theorem faceSites_rect {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (ha' : a < R/K) (hc' : c < R/K) :
    faceSites (R := R) (K := K) (gridPoint _ a c) =
      ((Finset.range (K+1)) ×ˢ (Finset.range (K+1))).image
        (fun p => gridPoint _ (K*a+R%K+p.1) (K*c+R%K+p.2)) := by
  refine faceSites_rect_of (sideLen_regular ha hc ha' hc' 0)
    (sideLen_regular ha hc ha' hc' 1) ?_
  simp [spinSite, gridPoint, terminalStart, ZMod.val_natCast_of_lt ha',
    ZMod.val_natCast_of_lt hc', ha.ne', hc.ne']

theorem full_spinSite [NeZero R'] (hK : 0 < K) (hR' : R' = K * (R'/K)) [NeZero (R'/K)] (a c : ℕ) :
    spinSite R' K (gridPoint _ a c) = gridPoint _ (K*a) (K*c) := by
  simp only [spinSite, gridPoint, terminalStart, full_mod hR', ite_self, add_zero,
    ZMod.val_natCast]
  have key (j : ℕ) :
      ((K*(j % (R'/K)) : ℕ) : ZMod R') = ((K*j : ℕ) : ZMod R') := by
    have h := congrArg (fun x : ℕ => (x : ZMod R'))
      (full_val hR' (j := j) (t := 0) hK)
    rw [add_zero, ZMod.natCast_zmod_val] at h
    exact h.symm
  exact Prod.ext (key a) (key c)

theorem full_faceSites_rect [NeZero R'] [NeZero (R'/K)] (hK : 0 < K)
    (hR' : R' = K*(R'/K)) (a c : ℕ) :
    faceSites (R := R') (K := K) (gridPoint _ a c) =
      ((Finset.range (K+1)) ×ˢ (Finset.range (K+1))).image
        (fun p => gridPoint _ (K*a+p.1) (K*c+p.2)) :=
  faceSites_rect_of (sideLen_full hR' _ 0) (sideLen_full hR' _ 1) (full_spinSite hK hR' a c)

theorem regular_upper (hK : 0 < K) {a p : ℕ} (ha : a+1 < R/K) (hp : p ≤ K) :
    K*a+R%K+p < R := by
  have h := Nat.mul_lt_mul_of_pos_left ha hK
  rw [Nat.mul_add, Nat.mul_one] at h
  have he := Nat.div_add_mod R K
  omega

theorem faceSites_image [NeZero R'] [NeZero (R'/K)] (hK : 0 < K) (hR' : R' = K*(R'/K))
    (b : ℕ × ℕ) {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (ha' : a+1 < R/K) (hc' : c+1 < R/K) :
    (faceSites (R := R) (K := K) (gridPoint _ a c)).image (spinMap K R R' b) =
      faceSites (K := K) (gridPoint (R'/K) (a+b.1) (c+b.2)) := by
  rw [faceSites_rect ha hc (by omega) (by omega), full_faceSites_rect hK hR', Finset.image_image]
  apply Finset.image_congr
  intro ⟨p,q⟩ hpq
  change (p,q) ∈ Finset.range (K+1) ×ˢ Finset.range (K+1) at hpq
  simp only [Finset.mem_product, Finset.mem_range] at hpq
  exact spinMap_gridPoint b (regular_upper hK ha' (by omega)) (regular_upper hK hc' (by omega))

theorem MeshPatch.changed_image [NeZero R'] [NeZero (R'/K)] :
    P.changed.image (spinMap K R R' P.offset) = P.changed' := by
  have hk : 0 < K := by have := P.mesh; omega
  have hd := P.deep
  have ha := P.left
  have ha' := P.right
  have hc := P.bottom
  have hc' := P.top
  have ea : P.a + P.offset.1 - 1 = P.a - 1 + P.offset.1 := by omega
  have ec : P.c + P.offset.2 - 1 = P.c - 1 + P.offset.2 := by omega
  simp only [MeshPatch.changed, MeshPatch.changed', MeshPatch.center, MeshPatch.target,
    incident, gridPoint_pred_zero _ _ _ (show 0 < P.a by omega),
    gridPoint_pred_one _ _ _ (show 0 < P.c by omega),
    gridPoint_pred_zero _ _ _ (show 0 < P.a + P.offset.1 by omega),
    gridPoint_pred_one _ _ _ (show 0 < P.c + P.offset.2 by omega),
    ea, ec, Finset.image_union]
  rw [faceSites_image hk P.full _ (by omega) (by omega) (by omega) (by omega),
    faceSites_image hk P.full _ (by omega) (by omega) (by omega) (by omega),
    faceSites_image hk P.full _ (by omega) (by omega) (by omega) (by omega),
    faceSites_image hk P.full _ (by omega) (by omega) (by omega) (by omega)]

theorem MeshPatch.changed_nonempty : P.changed.Nonempty := by
  have h₀ : (0 : ℕ) < 2 := by decide
  have hK : 0 < K := h₀.trans_le P.mesh
  have ha := P.left
  have hc := P.bottom
  have hd := P.deep
  have ha' := P.right
  have hc' := P.top
  refine ⟨gridPoint _ (K*P.a+R%K) (K*P.c+R%K), ?_⟩
  unfold MeshPatch.changed incident MeshPatch.center
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  rw [faceSites_rect (by omega) (by omega) (by omega) (by omega)]
  exact Finset.mem_image.mpr ⟨(0,0), by simp, by simp⟩

theorem MeshPatch.changed_faces {z : Site R R} (hz : z ∈ P.changed) :
    ∃ a c, P.a-1 ≤ a ∧ a ≤ P.a ∧ P.c-1 ≤ c ∧ c ≤ P.c ∧
      z ∈ faceSites (K := K) (gridPoint (R/K) a c) := by
  have hd := P.deep
  have ha := P.left
  have hc := P.bottom
  simp only [MeshPatch.changed, MeshPatch.center, incident,
    gridPoint_pred_zero _ _ _ (show 0 < P.a by omega),
    gridPoint_pred_one _ _ _ (show 0 < P.c by omega), Finset.mem_union] at hz
  rcases hz with ((hz | hz) | hz) | hz
  · exact ⟨P.a, P.c, by omega, le_rfl, by omega, le_rfl, hz⟩
  · exact ⟨P.a-1, P.c, le_rfl, by omega, by omega, le_rfl, hz⟩
  · exact ⟨P.a, P.c-1, by omega, le_rfl, le_rfl, by omega, hz⟩
  · exact ⟨P.a-1, P.c-1, le_rfl, by omega, le_rfl, by omega, hz⟩

theorem MeshPatch.changed_coords {z : Site R R} (hz : z ∈ P.changed) :
    K*(P.a-1)+R%K ≤ z.1.val ∧ z.1.val ≤ K*(P.a+1)+R%K ∧
    K*(P.c-1)+R%K ≤ z.2.val ∧ z.2.val ≤ K*(P.c+1)+R%K := by
  obtain ⟨a,c,h₁,h₂,h₃,h₄,hz⟩ := P.changed_faces hz
  have hd := P.deep
  have ha := P.left
  have ha' := P.right
  have hc := P.bottom
  have hc' := P.top
  have hk : 0 < K := Nat.zero_lt_of_lt P.mesh
  rw [faceSites_rect (by omega) (by omega) (by omega) (by omega)] at hz
  obtain ⟨⟨p,q⟩, hpq, rfl⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_product, Finset.mem_range] at hpq
  simp only [gridPoint, ZMod.val_natCast_of_lt (regular_upper hk (show a+1 < R/K by omega)
    (show p ≤ K by omega)), ZMod.val_natCast_of_lt (regular_upper hk (show c+1 < R/K by omega)
    (show q ≤ K by omega))]
  have h₁ := Nat.mul_le_mul_left K h₁
  have h₂ := Nat.mul_le_mul_left K h₂
  have h₃ := Nat.mul_le_mul_left K h₃
  have h₄ := Nat.mul_le_mul_left K h₄
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem axis_margin {a d x : ℕ} (hK : 2 ≤ K) (hd : 4 ≤ d) (ha : d ≤ a)
    (ha' : a+d < R/K) (hx : K*(a-1)+R%K ≤ x) (hx' : x ≤ K*(a+1)+R%K) :
    (d-3)+1 ≤ x ∧ x+(d-3)+2 ≤ R := by
  have hlo := Nat.le_mul_of_pos_left (a-1) (show 0 < K by omega)
  have hhi := Nat.mul_le_mul_left K (show (a+1)+(d-1) ≤ R/K by omega)
  rw [Nat.mul_add K] at hhi
  have hdK := Nat.le_mul_of_pos_left (d-1) (show 0 < K by omega)
  have hR := Nat.div_add_mod R K
  omega

theorem MeshPatch.changed_margin {z : Site R R} (hz : z ∈ P.changed) : Margin P.radius z := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.changed_coords hz
  exact ⟨(axis_margin P.mesh P.deep P.left P.right h₁ h₂).1,
    (axis_margin P.mesh P.deep P.left P.right h₁ h₂).2,
    (axis_margin P.mesh P.deep P.bottom P.top h₃ h₄).1,
    (axis_margin P.mesh P.deep P.bottom P.top h₃ h₄).2⟩

private theorem axis_near {a d x y : ℕ} (hK : 2 ≤ K) (hd : 4 ≤ d) (ha : d ≤ a)
    (hx : K*(a-1)+R%K ≤ x) (hx' : x ≤ K*(a+1)+R%K)
    (hy : y ≤ x+(d-3)) (hy' : x ≤ y+(d-3)) :
    K*(a-d+1)+R%K ≤ y ∧ y < K*(a+d)+R%K := by
  have he₁ : (a-d+1)+(d-2) = a-1 := by omega
  have he₂ : (a+1)+(d-1) = a+d := by omega
  have he₁ := congrArg (K * ·) he₁
  have he₂ := congrArg (K * ·) he₂
  rw [Nat.mul_add K] at he₁ he₂
  have hl := Nat.le_mul_of_pos_left (d-2) (show 0 < K by omega)
  have hh := Nat.le_mul_of_pos_left (d-1) (show 0 < K by omega)
  omega

theorem MeshPatch.near_coords [NeZero R] {z : Site R R}
    (hz : z ∈ neighbourhood P.changed P.radius) :
    K*(P.a-P.depth+1)+R%K ≤ z.1.val ∧ z.1.val < K*(P.a+P.depth)+R%K ∧
    K*(P.c-P.depth+1)+R%K ≤ z.2.val ∧ z.2.val < K*(P.c+P.depth)+R%K := by
  obtain ⟨x,hx,h₁,h₂,h₃,h₄⟩ := neighbour_coord (fun _ => P.changed_margin) hz
  obtain ⟨g₁,g₂,g₃,g₄⟩ := P.changed_coords hx
  exact ⟨(axis_near P.mesh P.deep P.left g₁ g₂ h₁ h₂).1,
    (axis_near P.mesh P.deep P.left g₁ g₂ h₁ h₂).2,
    (axis_near P.mesh P.deep P.bottom g₃ g₄ h₃ h₄).1,
    (axis_near P.mesh P.deep P.bottom g₃ g₄ h₃ h₄).2⟩

theorem MeshPatch.changed_card : P.changed.card ≤ 4*(K+1)^2 := by
  have hd := P.deep
  have ha := P.left
  have ha' := P.right
  have hc := P.bottom
  have hc' := P.top
  have hb {a c : ℕ} (h₁ : P.a-1 ≤ a) (h₂ : a ≤ P.a) (h₃ : P.c-1 ≤ c) (h₄ : c ≤ P.c) :
      (faceSites (K := K) (gridPoint (R/K) a c)).card ≤ (K+1)^2 := by
    rw [faceSites_rect (by omega) (by omega) (by omega) (by omega)]
    exact Finset.card_image_le.trans (by simp [pow_two])
  simp only [MeshPatch.changed, MeshPatch.center, incident,
    gridPoint_pred_zero _ _ _ (show 0 < P.a by omega),
    gridPoint_pred_one _ _ _ (show 0 < P.c by omega)]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hb (by omega) le_rfl (by omega) le_rfl)
        (hb le_rfl (by omega) (by omega) le_rfl))) (hb (by omega) le_rfl le_rfl (by omega))))
    (hb le_rfl (by omega) le_rfl (by omega)) |>.trans ?_)
  omega

end SigmaModel.GapSeamIncrement
