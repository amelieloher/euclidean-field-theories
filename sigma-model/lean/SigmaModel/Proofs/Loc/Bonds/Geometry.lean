module

public import SigmaModel.Statements.Loc.Bonds

/-! The diagonal two-by-two tilings for `LocBondMoment` (L2805). -/

public section

namespace SigmaModel.LocBonds

private theorem tileCoord_injective {m : ℕ} [NeZero m] (o : ZMod (m * 2)) :
    Function.Injective (fun p : ZMod m × Fin 2 =>
      o + ((2 * p.1.val + p.2.val : ℕ) : ZMod (m * 2))) := by
  intro p q h
  have h₁ := ZMod.val_lt p.1
  have h₂ := ZMod.val_lt q.1
  have hp : 2 * p.1.val + p.2.val < m * 2 := by omega
  have hq : 2 * q.1.val + q.2.val < m * 2 := by omega
  have he := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at he
  exact Prod.ext (ZMod.val_injective _ (by omega)) (Fin.ext (by omega))

private theorem tileCoord_surjective {m : ℕ} [NeZero m] (o : ZMod (m * 2)) :
    Function.Surjective (fun p : ZMod m × Fin 2 =>
      o + ((2 * p.1.val + p.2.val : ℕ) : ZMod (m * 2))) := by
  intro x
  let k := (x - o).val
  have hk : k < m * 2 := ZMod.val_lt _
  have hdiv : k / 2 < m := by omega
  refine ⟨((k / 2 : ℕ), ⟨k % 2, Nat.mod_lt _ (by decide)⟩), ?_⟩
  dsimp only
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv, Nat.div_add_mod, ZMod.natCast_zmod_val]
  abel

/-- The base site in one of the two diagonal tilings. -/
def diagonalOrigin {m n : ℕ} (j : Fin 2) : Site (m * 2) (n * 2) :=
  ((j.val : ℕ), (j.val : ℕ))

private def tileCoord {m : ℕ} (o : ZMod (m * 2)) (z : ZMod m) (p : Fin 2) :
    ZMod (m * 2) := o + ((2 * z.val + p.val : ℕ) : ZMod (m * 2))

private theorem tileCoord_swap_origin {m : ℕ} (j : Fin 2) (z : ZMod m) :
    tileCoord (j.val : ZMod (m * 2)) z 0 = tileCoord 0 z j := by
  simp [tileCoord, add_comm]

/-- The four internal edges are indexed by direction and transverse coordinate. -/
def diagonalEdge {m n : ℕ} (j : Fin 2) (z : Site m n) (p : Fin 2 × Fin 2) :
    EdgeOf (Site (m * 2) (n * 2)) :=
  if p.1 = 0 then ((tileCoord 0 z.1 j, tileCoord (j.val : ZMod (n * 2)) z.2 p.2), p.1)
  else ((tileCoord (j.val : ZMod (m * 2)) z.1 p.2, tileCoord 0 z.2 j), p.1)

private theorem diagonalEdge_injective {m n : ℕ} [NeZero m] [NeZero n] :
    Function.Injective (fun v : Fin 2 × (Site m n × (Fin 2 × Fin 2)) =>
      diagonalEdge v.1 v.2.1 v.2.2) := by
  rintro ⟨j, ⟨x, y⟩, dir, k⟩ ⟨j', ⟨x', y'⟩, dir', k'⟩ h
  change diagonalEdge j (x, y) (dir, k) = diagonalEdge j' (x', y') (dir', k') at h
  have hdir : (diagonalEdge j (x, y) (dir, k)).2 = dir := by
    simp [diagonalEdge, apply_ite]
  have hdir' : (diagonalEdge j' (x', y') (dir', k')).2 = dir' := by
    simp [diagonalEdge, apply_ite]
  have hdirEq := hdir.symm.trans ((congrArg Prod.snd h).trans hdir')
  subst dir'
  by_cases hd : dir = 0
  · simp only [diagonalEdge, ite_eq_left hd] at h
    have hx : (x, j) = (x', j') :=
      tileCoord_injective 0 (congrArg (fun e => e.1.1) h)
    cases hx
    have hy : (y, k) = (y', k') :=
      tileCoord_injective (j.val : ZMod (n * 2)) (congrArg (fun e => e.1.2) h)
    cases hy
    rfl
  · simp only [diagonalEdge, ite_eq_right hd] at h
    have hy : (y, j) = (y', j') :=
      tileCoord_injective 0 (congrArg (fun e => e.1.2) h)
    cases hy
    have hx : (x, k) = (x', k') :=
      tileCoord_injective (j.val : ZMod (m * 2)) (congrArg (fun e => e.1.1) h)
    cases hx
    rfl

private theorem diagonalEdge_surjective {m n : ℕ} [NeZero m] [NeZero n] :
    Function.Surjective (fun v : Fin 2 × (Site m n × (Fin 2 × Fin 2)) =>
      diagonalEdge v.1 v.2.1 v.2.2) := by
  rintro ⟨⟨x, y⟩, dir⟩
  by_cases hd : dir = 0
  · obtain ⟨⟨z, j⟩, hx⟩ := tileCoord_surjective (0 : ZMod (m * 2)) x
    obtain ⟨⟨w, k⟩, hy⟩ := tileCoord_surjective (j.val : ZMod (n * 2)) y
    refine ⟨(j, (z, w), dir, k), ?_⟩
    simp only [diagonalEdge, ite_eq_left hd]
    exact Prod.ext (Prod.ext hx hy) rfl
  · obtain ⟨⟨w, j⟩, hy⟩ := tileCoord_surjective (0 : ZMod (n * 2)) y
    obtain ⟨⟨z, k⟩, hx⟩ := tileCoord_surjective (j.val : ZMod (m * 2)) x
    refine ⟨(j, (z, w), dir, k), ?_⟩
    simp only [diagonalEdge, ite_eq_right hd]
    exact Prod.ext (Prod.ext hx hy) rfl

/-- Reindex all bonds by their unique diagonal tiling, tile, and internal bond. -/
private noncomputable def diagonalEdges (m n : ℕ) [NeZero m] [NeZero n] :
    Fin 2 × (Site m n × (Fin 2 × Fin 2)) ≃ EdgeOf (Site (m * 2) (n * 2)) :=
  Equiv.ofBijective (fun v => diagonalEdge v.1 v.2.1 v.2.2)
    ⟨diagonalEdge_injective, diagonalEdge_surjective⟩


/-- Initial local endpoint of the edge indexed by direction and transverse coordinate. -/
def tileTail (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  if p.1 = 0 then (0, p.2) else (p.2, 0)

/-- Terminal local endpoint of the edge indexed by direction and transverse coordinate. -/
def tileTip (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  if p.1 = 0 then (1, p.2) else (p.2, 1)

private def tileSite {m n : ℕ} (j : Fin 2) (z : Site m n) (a : Fin 2 × Fin 2) :
    Site (m * 2) (n * 2) :=
  (tileCoord (j.val : ZMod (m * 2)) z.1 a.1, tileCoord (j.val : ZMod (n * 2)) z.2 a.2)

private theorem diagonalEdge_tail {m n : ℕ} (j : Fin 2) (z : Site m n) (p : Fin 2 × Fin 2) :
    (diagonalEdge j z p).1 = tileSite j z (tileTail p) := by
  by_cases hd : p.1 = 0 <;>
    simp [diagonalEdge, tileSite, tileTail, hd, tileCoord_swap_origin]

private theorem periods_square_step_zero (t w : ℕ) :
    (Periods.square t w).step 0 = (1, 0) := by
  simp [Periods.step, Periods.square, unitStep]

private theorem periods_square_step_one (t w : ℕ) :
    (Periods.square t w).step 1 = (0, 1) := by
  simp [Periods.step, Periods.square, unitStep]

private theorem diagonalEdge_tip {m n : ℕ} (j : Fin 2) (z : Site m n) (p : Fin 2 × Fin 2) :
    (Periods.square (m * 2) (n * 2)).tip (diagonalEdge j z p) = tileSite j z (tileTip p) := by
  obtain ⟨d, k⟩ := p
  fin_cases d
  · simp [Periods.tip, diagonalEdge, tileSite, tileTip, periods_square_step_zero, tileCoord]
    ring
  · simp [Periods.tip, diagonalEdge, tileSite, tileTip, periods_square_step_one, tileCoord]
    ring

/-- Use the reflected coordinates of the test on a tile of either orientation. -/
private def tileLocal {m n : ℕ} (z : Site m n) (a : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (if z.1.val % 2 == 1 then a.1.rev else a.1, if z.2.val % 2 == 1 then a.2.rev else a.2)

private theorem unflip_val (flip : Bool) (a : Fin 2) :
    (if flip then 2 - 1 - (if flip then a.rev else a).val else
      (if flip then a.rev else a).val) = a.val := by
  cases flip <;> fin_cases a <;> decide

private theorem diagonal_view {a b n : ℕ} (j : Fin 2) (z : Site (2 * a) (2 * b))
    (p : Fin 2 × Fin 2) (q : Config (Site (2 * a * 2) (2 * b * 2)) n) :
    locMirrorTile 2 (diagonalOrigin j) z q (tileLocal z p) = q (tileSite j z p) := by
  unfold locMirrorTile locTileView
  apply congrArg q
  apply Prod.ext
  · change (j.val : ZMod (2 * a * 2)) + ((2 * z.1.val : ℕ) : ZMod (2 * a * 2)) +
      ((if z.1.val % 2 == 1 then 2 - 1 - (tileLocal z p).1.val
        else (tileLocal z p).1.val : ℕ) : ZMod (2 * a * 2)) =
      tileCoord (j.val : ZMod (2 * a * 2)) z.1 p.1
    rw [show (tileLocal z p).1 = (if z.1.val % 2 == 1 then p.1.rev else p.1) by rfl,
      unflip_val]
    simp [tileCoord, Nat.cast_add, add_assoc]
  · change (j.val : ZMod (2 * b * 2)) + ((2 * z.2.val : ℕ) : ZMod (2 * b * 2)) +
      ((if z.2.val % 2 == 1 then 2 - 1 - (tileLocal z p).2.val
        else (tileLocal z p).2.val : ℕ) : ZMod (2 * b * 2)) =
      tileCoord (j.val : ZMod (2 * b * 2)) z.2 p.2
    rw [show (tileLocal z p).2 = (if z.2.val % 2 == 1 then p.2.rev else p.2) by rfl,
      unflip_val]
    simp [tileCoord, Nat.cast_add, add_assoc]

private theorem diagonal_chord {a b n : ℕ} (j : Fin 2) (z : Site (2 * a) (2 * b))
    (p : Fin 2 × Fin 2) (q : Config (Site (2 * a * 2) (2 * b * 2)) n) :
    let Q := locMirrorTile 2 (diagonalOrigin j) z q
    ‖(Q (tileLocal z (tileTip p)) : Amb n) - Q (tileLocal z (tileTail p))‖ =
      ‖(Periods.square (2 * a * 2) (2 * b * 2)).diff q (diagonalEdge j z p)‖ := by
  dsimp only
  rw [diagonal_view, diagonal_view, Periods.diff, diagonalEdge_tip, diagonalEdge_tail]

private def mirrorLocal (f g : Bool) (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (if f then p.1.rev else p.1, if g then p.2.rev else p.2)

private def mirrorIndex (f g : Bool) (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (p.1, if (if p.1 = 0 then g else f) then p.2.rev else p.2)

private theorem mirrorIndex_involutive (f g : Bool) :
    Function.Involutive (mirrorIndex f g) := by
  intro p
  by_cases hp : p.1 = 0 <;> cases f <;> cases g <;>
    simp [mirrorIndex, hp, Prod.ext_iff]

private theorem mirrorLocal_chord {n : ℕ} (f g : Bool) (p : Fin 2 × Fin 2)
    (q : Config (Fin 2 × Fin 2) n) :
    ‖(q (mirrorLocal f g (tileTip p)) : Amb n) - q (mirrorLocal f g (tileTail p))‖ =
      ‖(q (tileTip (mirrorIndex f g p)) : Amb n) - q (tileTail (mirrorIndex f g p))‖ := by
  obtain ⟨d, k⟩ := p
  have hr₀ : (0 : Fin 2).rev = 1 := by decide
  have hr₁ : (1 : Fin 2).rev = 0 := by decide
  fin_cases d <;> cases f <;> cases g <;>
    simp [mirrorLocal, mirrorIndex, tileTip, tileTail, hr₀, hr₁, norm_sub_rev]

theorem sum_tile_chords {a b n : ℕ} (j : Fin 2) (z : Site (2 * a) (2 * b))
    (q : Config (Site (2 * a * 2) (2 * b * 2)) n) (f : ℝ → ℝ) :
    let Q := locMirrorTile 2 (diagonalOrigin j) z q
    (∑ p : Fin 2 × Fin 2, f ‖(Q (tileTip p) : Amb n) - Q (tileTail p)‖) =
      ∑ p : Fin 2 × Fin 2, f ‖(Periods.square (2 * a * 2) (2 * b * 2)).diff q
        (diagonalEdge j z p)‖ := by
  let h₁ := z.1.val % 2 == 1
  let h₂ := z.2.val % 2 == 1
  let e := (mirrorIndex_involutive h₁ h₂).toPerm _
  dsimp only
  rw [← Equiv.sum_comp e (fun p => f ‖(locMirrorTile 2 (diagonalOrigin j) z q
    (tileTip p) : Amb n) - locMirrorTile 2 (diagonalOrigin j) z q (tileTail p)‖)]
  apply Finset.sum_congr rfl
  intro p _
  change f ‖(locMirrorTile 2 (diagonalOrigin j) z q (tileTip (mirrorIndex h₁ h₂ p)) : Amb n) -
    locMirrorTile 2 (diagonalOrigin j) z q (tileTail (mirrorIndex h₁ h₂ p))‖ = _
  rw [← mirrorLocal_chord h₁ h₂]
  exact congrArg f (diagonal_chord j z p q)

/-- The index of an internal chord after reading the tile in its mirror orientation. -/
def tileLabel {m n : ℕ} (z : Site m n) : Equiv.Perm (Fin 2 × Fin 2) :=
  (mirrorIndex_involutive (z.1.val % 2 == 1) (z.2.val % 2 == 1)).toPerm _

theorem diagonal_canonical_chord {a b n : ℕ} (j : Fin 2) (z : Site (2 * a) (2 * b))
    (p : Fin 2 × Fin 2) (q : Config (Site (2 * a * 2) (2 * b * 2)) n) :
    let Q := locMirrorTile 2 (diagonalOrigin j) z q
    ‖(Q (tileTip (tileLabel z p)) : Amb n) - Q (tileTail (tileLabel z p))‖ =
      ‖(Periods.square (2 * a * 2) (2 * b * 2)).diff q (diagonalEdge j z p)‖ :=
  (mirrorLocal_chord (z.1.val % 2 == 1) (z.2.val % 2 == 1) p _).symm.trans
    (diagonal_chord j z p q)

theorem sum_diagonalEdges {m n : ℕ} [NeZero m] [NeZero n]
    (f : EdgeOf (Site (m * 2) (n * 2)) → ℝ) :
    (∑ j : Fin 2, ∑ z : Site m n, ∑ p, f (diagonalEdge j z p)) = ∑ e, f e := by
  calc
    _ = ∑ v : Fin 2 × (Site m n × (Fin 2 × Fin 2)), f (diagonalEdge v.1 v.2.1 v.2.2) := by
      rw [Fintype.sum_prod_type (fun v : Fin 2 × (Site m n × (Fin 2 × Fin 2)) =>
        f (diagonalEdge v.1 v.2.1 v.2.2))]
      exact Finset.sum_congr rfl fun j _ =>
        (Fintype.sum_prod_type (fun v : Site m n × (Fin 2 × Fin 2) =>
          f (diagonalEdge j v.1 v.2))).symm
    _ = _ := (diagonalEdges m n).sum_comp f

end SigmaModel.LocBonds
