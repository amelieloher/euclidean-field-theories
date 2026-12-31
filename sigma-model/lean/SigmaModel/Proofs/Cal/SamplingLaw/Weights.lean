module

public import SigmaModel.Proofs.Cal.SamplingLaw.Glue
public import SigmaModel.Proofs.Cal.SamplingLaw.Pieces

/-!
# The terminal cuts are the product of the piece weights, P2:L4586–4592

Every bond of the spin torus belongs to one side or to the interior of one face.
-/

public section

namespace SigmaModel.CalSamplingLaw

open Cal Compact GapVertexGeometry

variable {K R n : ℕ} {a₂ : ℝ} {cut : PassProfile 1 2}
  {c : Site (R / K) (R / K) → Sph n} {us : Sides R K n} {uf : Faces R K n}

/-- The cut factor of the pair of sites `x, x'` at the scale `s`. -/
@[expose] noncomputable def factor (K : ℕ) (cut : PassProfile 1 2) (g : Config (Site R R) n) (s : ℝ)
    (x x' : Site R R) : ℝ :=
  cut.f (K * ‖(g x : Amb n) - (g x' : Amb n)‖ / s)

theorem side_weight [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (y : Site (R / K) (R / K)) (i : Fin 2) :
    pieceWeight K a₂ cut (fill (sideBd c y i) (us y i)) =
      ∏ t ∈ Finset.range (sideLen y i),
        factor K cut (glue c us uf) 8 (sideSite y i t) (sideSite y i (t+1)) := by
  set q := fill (sideBd c y i) (us y i) with hq
  have read : ∀ t ≤ sideLen y i, boxRead q t 0 (c y) = glue c us uf (sideSite y i t) := by
    intro t ht
    unfold boxRead
    rw [dite_eq_left (Nat.lt_succ_of_le ht), dite_eq_left Nat.zero_lt_one]
    exact side_glue hK hW y i _
  have hread : ∀ z, boxRead q z.1.val z.2.val (c y) = q z := fun z => by
    unfold boxRead
    rw [dite_eq_left z.1.isLt, dite_eq_left z.2.isLt]
  have h := prod_bonds_side (a := sideLen y i) (fun p p' r r' =>
    cut.f (K * ‖(boxRead q p p' (c y) : Amb n) - (boxRead q r r' (c y) : Amb n)‖ / 8))
  simp only [hread] at h
  unfold pieceWeight
  simp only [ite_true]
  refine h.trans (Finset.prod_congr rfl fun t ht => ?_)
  have ht' := Finset.mem_range.1 ht
  rw [read t ht'.le, read (t+1) ht']
  rfl

theorem face_weight [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K)
    (y : Site (R / K) (R / K)) :
    pieceWeight K a₂ cut (fill (faceBd c (sideFill c us) y) (uf y)) =
      (∏ i ∈ Finset.range (sideLen y 0), ∏ j ∈ Finset.Ico 1 (sideLen y 1),
        factor K cut (glue c us uf) a₂ (at_ y i j) (at_ y (i+1) j)) *
      ∏ i ∈ Finset.Ico 1 (sideLen y 0), ∏ j ∈ Finset.range (sideLen y 1),
        factor K cut (glue c us uf) a₂ (at_ y i j) (at_ y i (j+1)) := by
  set q := fill (faceBd c (sideFill c us) y) (uf y) with hq
  have h0 := width_two hK y 0
  have h1 := width_two hK y 1
  have read : ∀ i ≤ sideLen y 0, ∀ j ≤ sideLen y 1,
      boxRead q i j (c y) = glue c us uf (at_ y i j) := by
    intro i hi j hj
    unfold boxRead
    rw [dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_left (Nat.lt_succ_of_le hj)]
    exact face_glue hK hW y _
  have hread : ∀ z, boxRead q z.1.val z.2.val (c y) = q z := fun z => by
    unfold boxRead
    rw [dite_eq_left z.1.isLt, dite_eq_left z.2.isLt]
  have h := prod_bonds_face (a := sideLen y 0) (b := sideLen y 1) (fun p p' r r' =>
    cut.f (K * ‖(boxRead q p p' (c y) : Amb n) - (boxRead q r r' (c y) : Amb n)‖ / a₂)) h0 h1
  simp only [hread] at h
  unfold pieceWeight
  simp only [show sideLen y 1 ≠ 0 by omega, ite_false]
  refine h.trans ?_
  congr 1
  · refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j hj => ?_
    have hi' := Finset.mem_range.1 hi
    have hj' := (Finset.mem_Ico.1 hj).2
    rw [read i hi'.le j hj'.le, read (i+1) hi' j hj'.le]
    rfl
  · refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j hj => ?_
    have hi' := (Finset.mem_Ico.1 hi).2
    have hj' := Finset.mem_range.1 hj
    rw [read i hi'.le j hj'.le, read i hi'.le (j+1) hj']
    rfl

private theorem axis_mem [NeZero (R / K)] (hK : 0 < K) (d : ZMod (R / K)) {t : ℕ}
    (ht : t < axisWidth K R d.val) :
    ((terminalStart K R d.val : ZMod R) + (t : ZMod R)).val ∈ terminalAxis K R ↔ t = 0 := by
  have hd := ZMod.val_lt d
  have he := axis_end_le hd (K := K) (R := R)
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
  constructor
  · intro h
    obtain ⟨d', hd', e⟩ := Finset.mem_image.1 h
    have hd' := Finset.mem_range.1 hd'
    have s := axis_cell_of_slot (R := R) hK hd ht
    have s' := axis_cell_of_slot (R := R) (i := 0) hK hd' (by
      have := (axis_width (R := R) hK d').1
      omega)
    rw [Nat.add_zero, e, s] at s'
    rw [← s'] at e
    omega
  · rintro rfl
    exact Finset.mem_image.2 ⟨d.val, Finset.mem_range.2 hd, rfl⟩

private theorem pass_horizontal [NeZero (R / K)] (hK : 0 < K) (g : Config (Site R R) n)
    (y : Site (R / K) (R / K)) (a : ℕ) {b : ℕ} (hb : b < sideLen y 1) :
    terminalPass K 8 a₂ cut g (at_ y a b, 0) =
      factor K cut g (if b = 0 then 8 else a₂) (at_ y a b) (at_ y (a+1) b) := by
  have htip : Bond.tip (at_ (R := R) y a b, 0) = at_ y (a+1) b := by
    refine Prod.ext ?_ (add_zero _)
    change (terminalStart K R y.1.val : ZMod R) + (a : ZMod R) + 1 =
      (terminalStart K R y.1.val : ZMod R) + ((a+1 : ℕ) : ZMod R)
    rw [Nat.cast_add_one, add_assoc]
  have hax : (at_ (R := R) y a b).2.val ∈ terminalAxis K R ↔ b = 0 := axis_mem hK y.2 hb
  unfold terminalPass chord factor
  simp only [ite_true, hax, htip]

private theorem pass_vertical [NeZero (R / K)] (hK : 0 < K) (g : Config (Site R R) n)
    (y : Site (R / K) (R / K)) {a : ℕ} (b : ℕ) (ha : a < sideLen y 0) :
    terminalPass K 8 a₂ cut g (at_ y a b, 1) =
      factor K cut g (if a = 0 then 8 else a₂) (at_ y a b) (at_ y a (b+1)) := by
  have htip : Bond.tip (at_ (R := R) y a b, 1) = at_ y a (b+1) := by
    refine Prod.ext (add_zero _) ?_
    change (terminalStart K R y.2.val : ZMod R) + (b : ZMod R) + 1 =
      (terminalStart K R y.2.val : ZMod R) + ((b+1 : ℕ) : ZMod R)
    rw [Nat.cast_add_one, add_assoc]
  have hax : (at_ (R := R) y a b).1.val ∈ terminalAxis K R ↔ a = 0 := axis_mem hK y.1 ha
  unfold terminalPass chord factor
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, hax, htip]

theorem prod_pass [NeZero R] [NeZero (R / K)] (hK : 2 ≤ K) (hW : 2 ≤ R / K) :
    ∏ e : Bond R, terminalPass K 8 a₂ cut (glue c us uf) e =
      (∏ y : Site (R / K) (R / K), ∏ i : Fin 2,
        pieceWeight K a₂ cut (fill (sideBd c y i) (us y i))) *
      ∏ y : Site (R / K) (R / K),
        pieceWeight K a₂ cut (fill (faceBd c (sideFill c us) y) (uf y)) := by
  have hK0 : 0 < K := by omega
  rw [Fintype.prod_prod_type, prod_sites (K := K) hK0, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y _ => ?_
  have h0 := width_two hK y 0
  have h1 := width_two hK y 1
  set g := glue c us uf with hg
  have step1 : ∏ i ∈ Finset.range (sideLen y 0), ∏ j ∈ Finset.range (sideLen y 1),
      ∏ d : Fin 2, terminalPass K 8 a₂ cut g (at_ y i j, d) =
      ∏ i ∈ Finset.range (sideLen y 0), ∏ j ∈ Finset.range (sideLen y 1),
        factor K cut g (if j = 0 then 8 else a₂) (at_ y i j) (at_ y (i+1) j) *
        factor K cut g (if i = 0 then 8 else a₂) (at_ y i j) (at_ y i (j+1)) := by
    refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j hj => ?_
    rw [Fin.prod_univ_two, pass_horizontal hK0 g y i (Finset.mem_range.1 hj),
      pass_vertical hK0 g y j (Finset.mem_range.1 hi)]
  rw [step1, prod_cell_bonds _ _ (by omega) (by omega), Fin.prod_univ_two,
    side_weight (uf := uf) hK hW y 0, side_weight (uf := uf) hK hW y 1,
    face_weight (uf := uf) hK hW y]
  have ne : ∀ {m t : ℕ}, t ∈ Finset.Ico 1 m → t ≠ 0 := fun h => by
    have := (Finset.mem_Ico.1 h).1
    omega
  congr 1
  congr 1
  · exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => by
      rw [ite_eq_right (ne hj)]
  · exact Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j _ => by
      rw [ite_eq_right (ne hi)]

end SigmaModel.CalSamplingLaw
