module

public import SigmaModel.Statements.Cost.Higher
import Mathlib.Tactic.Abel

/-! # Squares and tile placement for `CostHigherSpatialRecurrence` (L4776–L4778). -/

public section

namespace SigmaModel.CostTuples

@[expose] def squareCorner {R : ℕ} (a : Site R R) (i j : ℕ) : Site R R :=
  a + ((i : ZMod R), (j : ZMod R))

theorem mem_square_coords {R v : ℕ} {a x : Site R R} :
    x ∈ square a v ↔ ∃ i < v, ∃ j < v, x = squareCorner a i j := by
  simp only [square, Finset.mem_image, Prod.exists, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, h⟩ => ⟨i, hi, j, hj, h.symm⟩,
    fun ⟨i, hi, j, hj, h⟩ => ⟨i, j, ⟨hi, hj⟩, h.symm⟩⟩

theorem squareCorner_add {R : ℕ} (a : Site R R) (i j x y : ℕ) :
    squareCorner (squareCorner a i j) x y = squareCorner a (i + x) (j + y) := by
  simp [squareCorner, add_assoc]

theorem squareCorner_embedding {R v : ℕ} (a : Site R R) (hv : v ≤ R) :
    Function.Injective (fun p : Fin v × Fin v => squareCorner a p.1.val p.2.val) := by
  intro p q h
  simp only [squareCorner, add_right_inj] at h
  exact Prod.ext (Fin.ext (by
    simpa only [Function.comp_apply, Prod.fst, ZMod.val_natCast_of_lt (p.1.isLt.trans_le hv),
      ZMod.val_natCast_of_lt (q.1.isLt.trans_le hv)] using congrArg (ZMod.val ∘ Prod.fst) h))
    (Fin.ext (by
      simpa only [Function.comp_apply, Prod.snd, ZMod.val_natCast_of_lt (p.2.isLt.trans_le hv),
        ZMod.val_natCast_of_lt (q.2.isLt.trans_le hv)] using congrArg (ZMod.val ∘ Prod.snd) h))

@[expose] noncomputable def squareEquiv {R v : ℕ} (a : Site R R) (hv : v ≤ R) :
    (Fin v × Fin v) ≃ (square a v : Finset (Site R R)) :=
  Equiv.ofBijective (fun p => ⟨squareCorner a p.1.val p.2.val,
    mem_square_coords.mpr ⟨_, p.1.isLt, _, p.2.isLt, rfl⟩⟩)
    ⟨fun _ _ e => squareCorner_embedding a hv (congrArg Subtype.val e),
      fun x => by
        obtain ⟨i, hi, j, hj, h⟩ := mem_square_coords.mp x.property
        exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Subtype.ext h.symm⟩⟩

theorem square_card {R v : ℕ} (a : Site R R) (hv : v ≤ R) :
    (square a v).card = v ^ 2 := by
  simpa [pow_two] using (Fintype.card_congr (squareEquiv a hv)).symm

@[expose] def childSquareCorner {R m : ℕ} (a : Site R R) (v : ℕ) (p : Fin m × Fin m) : Site R R :=
  squareCorner a (v * p.1.val) (v * p.2.val)

private theorem child_offset_lt {m v i b : ℕ} (hi : i < m) (hb : b < v) :
    v * i + b < v * m := by
  have h := Nat.mul_le_mul_left v (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at h
  omega

theorem child_squares {R m v : ℕ} (hvm : v * m ≤ R) (hv : 0 < v) (a : Site R R) :
    let E := fun p : Fin m × Fin m => square (childSquareCorner a v p) v
    (∀ p, E p ⊆ square a (v * m) ∧ (E p).Nonempty) ∧
    (∀ p q, p ≠ q → Disjoint (E p) (E q)) ∧
    (∀ x ∈ square a (v * m), ∃ p, x ∈ E p) := by
  dsimp only
  refine ⟨fun p => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
    rw [childSquareCorner, squareCorner_add]
    exact mem_square_coords.mpr
      ⟨_, child_offset_lt p.1.isLt hi, _, child_offset_lt p.2.isLt hj, rfl⟩
  · exact ⟨_, mem_square_coords.mpr ⟨0, hv, 0, hv, rfl⟩⟩
  · intro p q hne
    refine Finset.disjoint_left.mpr fun x hx hy => hne ?_
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
    obtain ⟨i', hi', j', hj', h⟩ := mem_square_coords.mp hy
    simp only [childSquareCorner, squareCorner_add] at h
    let P : Fin (v * m) × Fin (v * m) :=
      (⟨_, child_offset_lt p.1.isLt hi⟩, ⟨_, child_offset_lt p.2.isLt hj⟩)
    let Q : Fin (v * m) × Fin (v * m) :=
      (⟨_, child_offset_lt q.1.isLt hi'⟩, ⟨_, child_offset_lt q.2.isLt hj'⟩)
    have he : P = Q := squareCorner_embedding a hvm h
    have recover {z b : ℕ} (hb : b < v) : (v * z + b) / v = z := by
      rw [Nat.mul_add_div hv, Nat.div_eq_of_lt hb, add_zero]
    apply Prod.ext
    · apply Fin.ext
      have h := congrArg (fun r : Fin (v * m) × Fin (v * m) => r.1.val / v) he
      simpa only [P, Q, recover hi, recover hi'] using h
    · apply Fin.ext
      have h := congrArg (fun r : Fin (v * m) × Fin (v * m) => r.2.val / v) he
      simpa only [P, Q, recover hj, recover hj'] using h
  · intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
    let p : Fin m × Fin m :=
      (⟨i / v, (Nat.div_lt_iff_lt_mul hv).2 (by simpa [Nat.mul_comm] using hi)⟩,
       ⟨j / v, (Nat.div_lt_iff_lt_mul hv).2 (by simpa [Nat.mul_comm] using hj)⟩)
    refine ⟨p, mem_square_coords.mpr ⟨i % v, Nat.mod_lt _ hv, j % v, Nat.mod_lt _ hv, ?_⟩⟩
    simp only [childSquareCorner, squareCorner_add, p]
    rw [add_comm (v * (i / v)), Nat.mod_add_div, add_comm (v * (j / v)), Nat.mod_add_div]

private theorem good_residue {v W : ℕ} [NeZero W] (x k : ZMod W)
    (hk : ∀ l : Fin (v + 1), k ≠ x + (l.val : ZMod W)) :
    0 < (x - k).val ∧ (x - k).val + v < W := by
  let d := (x - k).val
  have hd : (d : ZMod W) = x - k := ZMod.natCast_zmod_val _
  have hdW : d < W := ZMod.val_lt _
  have hd0 : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    have he : k = x + ((⟨0, by omega⟩ : Fin (v + 1)).val : ZMod W) := by
      rw [hz, Nat.cast_zero] at hd
      simp [sub_eq_zero.mp hd.symm]
    exact hk ⟨0, by omega⟩ he
  refine ⟨hd0, ?_⟩
  by_contra! h
  let l : Fin (v + 1) := ⟨W - d, by omega⟩
  have he : (d : ZMod W) + (l.val : ZMod W) = 0 := by
    rw [← Nat.cast_add, show d + l.val = W by dsimp [l]; omega, ZMod.natCast_self]
  rw [hd] at he
  exact hk l (by linear_combination -he)

private theorem exists_good_shift {R s v W : ℕ} [NeZero R] [NeZero W] (hWR : W ∣ R)
    (hsize : 2 * s * (v + 1) < W) (c : Fin s → Site R R) :
    ∃ k : ZMod W, let o : Site R R := ((k.val : ZMod R), (k.val : ZMod R))
      ∀ i, (0 < (c i - o).1.val % W ∧ (c i - o).1.val % W + v < W) ∧
        (0 < (c i - o).2.val % W ∧ (c i - o).2.val % W + v < W) := by
  let red := ZMod.castHom hWR (ZMod W)
  let bad (p : Fin s × Fin 2 × Fin (v + 1)) :=
    red (if p.2.1 = 0 then (c p.1).1 else (c p.1).2) + (p.2.2.val : ZMod W)
  have hex : ¬Function.Surjective bad := by
    intro h
    have hc := Fintype.card_le_of_surjective _ h
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hc
    exact (not_le_of_gt hsize) (by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hc)
  unfold Function.Surjective at hex
  push Not at hex
  obtain ⟨k, hk⟩ := hex
  have hmod (u : ZMod R) : (red u).val = u.val % W := by
    rw [ZMod.castHom_apply]
    cases R with
    | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
    | succ R => exact ZMod.val_natCast W _
  have he (u : ZMod R) : (red u - k).val = (u - (k.val : ZMod R)).val % W := by
    rw [← hmod, map_sub, map_natCast, ZMod.natCast_zmod_val]
  refine ⟨k, fun i => ⟨?_, ?_⟩⟩
  · change 0 < ((c i).1 - (k.val : ZMod R)).val % W ∧
      ((c i).1 - (k.val : ZMod R)).val % W + v < W
    rw [← he]
    apply good_residue (red (c i).1) k
    intro l h
    exact hk (i, 0, l) (by simpa [bad] using h.symm)
  · change 0 < ((c i).2 - (k.val : ZMod R)).val % W ∧
      ((c i).2 - (k.val : ZMod R)).val % W + v < W
    rw [← he]
    apply good_residue (red (c i).2) k
    intro l h
    exact hk (i, 1, l) (by simpa [bad] using h.symm)

private theorem offset_coord {b W : ℕ} [NeZero (b * W)] (hW : 0 < W)
    (x o : ZMod (b * W)) :
    let k := (x - o).val / W
    let r := (x - o).val % W
    k < b ∧ x = o + (W * k : ℕ) + (r : ℕ) := by
  dsimp only
  refine ⟨(Nat.div_lt_iff_lt_mul hW).2 (ZMod.val_lt _), ?_⟩
  rw [add_assoc, ← Nat.cast_add, Nat.add_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]
  abel

theorem separated_tile_placement {b s v W : ℕ} [NeZero b] [NeZero W] [NeZero (b * W)]
    (hsize : 2 * s * (v + 1) < W) (c : Fin s → Site (b * W) (b * W))
    (hfar : ∀ i j, i ≠ j → 4 * W < siteMaxDist (c i) (c j)) :
    ∃ (o : Site (b * W) (b * W)) (tile : Fin s → Site b b) (r : Fin s → ℕ × ℕ),
      Function.Injective tile ∧ ∀ i,
        (0 < (r i).1 ∧ (r i).1 + v < W) ∧ (0 < (r i).2 ∧ (r i).2 + v < W) ∧
        c i = squareCorner (squareCorner o (W * (tile i).1.val) (W * (tile i).2.val))
          (r i).1 (r i).2 := by
  obtain ⟨k, hk⟩ := exists_good_shift (Nat.dvd_mul_left W b) hsize c
  let o : Site (b * W) (b * W) := ((k.val : ZMod (b * W)), (k.val : ZMod (b * W)))
  let t (i : Fin s) : Site b b := (↑((c i - o).1.val / W), ↑((c i - o).2.val / W))
  let r (i : Fin s) := ((c i - o).1.val % W, (c i - o).2.val % W)
  have hW := NeZero.pos W
  have he (i : Fin s) :
      c i = squareCorner (squareCorner o (W * (t i).1.val) (W * (t i).2.val))
        (r i).1 (r i).2 := by
    obtain ⟨h₁, he₁⟩ := offset_coord hW (c i).1 o.1
    obtain ⟨h₂, he₂⟩ := offset_coord hW (c i).2 o.2
    apply Prod.ext
    · simpa [squareCorner, t, r, ZMod.val_natCast_of_lt h₁] using he₁
    · simpa [squareCorner, t, r, ZMod.val_natCast_of_lt h₂] using he₂
  refine ⟨o, t, r, ?_, fun i => ⟨(hk i).1, (hk i).2, he i⟩⟩
  intro i j hij
  by_contra hne
  have hdist := hfar i j hne
  rw [he i, he j, hij, siteMaxDist] at hdist
  have coord (x : ZMod (b * W)) (p q : ℕ) (hp : p < W) (hq : q < W) :
      (x + (p : ZMod (b * W)) - (x + (q : ZMod (b * W)))).valMinAbs.natAbs < W := by
    let d := x + (p : ZMod (b * W)) - (x + (q : ZMod (b * W)))
    have hd : (d.valMinAbs : ZMod (b * W)) = ((p : ℤ) - q : ℤ) := by
      rw [ZMod.coe_valMinAbs]
      dsimp [d]
      push_cast
      abel
    exact (ZMod.natAbs_min_of_le_div_two _ _ _ hd (ZMod.natAbs_valMinAbs_le _)).trans_lt
      (by omega)
  have h₁ := coord (squareCorner o (W * (t j).1.val) (W * (t j).2.val)).1
    (r i).1 (r j).1 (by have := (hk i).1.2; exact Nat.lt_of_add_right_lt this)
    (by have := (hk j).1.2; exact Nat.lt_of_add_right_lt this)
  have h₂ := coord (squareCorner o (W * (t j).1.val) (W * (t j).2.val)).2
    (r i).2 (r j).2 (by have := (hk i).2.2; exact Nat.lt_of_add_right_lt this)
    (by have := (hk j).2.2; exact Nat.lt_of_add_right_lt this)
  exact (not_lt_of_ge ((max_le_iff.mpr ⟨h₁.le, h₂.le⟩).trans (by omega))) hdist

end SigmaModel.CostTuples
