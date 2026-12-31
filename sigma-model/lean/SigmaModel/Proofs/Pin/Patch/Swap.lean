module

public import SigmaModel.Proofs.Pin.Patch.ShortRead

/-! PinPatchTensor, L4521 and L4526: alignment of the two completions under exchange
of their receiving sites. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix
open Tools LiftOneProof LiftGluingProof ObsTorus

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength
local notation "T" => X.per i
local notation "U" => X.per (i + 1)
local notation "A" => TorusChain.per (liftAux L D.strength) 0
local notation "B" => TorusChain.per (liftAux L D.strength) 1

structure Exchange (D : LiftStepData n L) (X : TorusChain) (i : ℕ)
    (x y : X.Grp i) where
  geom : Geometry D X i
  period : (X.per i).Long (Real.log D.strength ^ 30)
  near : (X.per i).dist x y ≤ Real.log D.strength ^ 13
  shift : Lattice
  offset_eq : offset (D := D) x + displacement D X i x y + D.grid.mat *ᵥ shift =
    offset (D := D) y
  actual_eq : (X.per (i + 1)).proj (anchor D X i y + shift) =
    (X.per (i + 1)).proj (anchor D X i x)

theorem exchange_exists (H : Geometry D X i) (hT : (T).Long (s ^ 30))
    (x y : X.Grp i) (hd : (T).dist x y ≤ s ^ 13) : Nonempty (Exchange D X i x y) := by
  let d := displacement D X i x y
  let v := (T).lift x + d
  let k := D.grid.index v
  have hp := (displacement_spec H.log hT x y hd).1
  have hv : (T).proj v = y := by
    dsimp [v, d]
    rw [map_add, (T).proj_lift, hp]
    abel
  have he : (T).proj ((T).lift y - v) = 0 := by
    rw [map_sub, (T).proj_lift, hv, sub_self]
  obtain ⟨z, hz, hdiff⟩ := (H.coarse _).mp he
  have hY : (T).lift y = v + D.grid.mat *ᵥ z := by rw [← hdiff]; abel
  have ho : anchor D X i y = k + z := by
    unfold anchor
    rw [hY, H.lawful.index_add]
  refine ⟨⟨H, hT, hd, anchor D X i x - k, ?_, ?_⟩⟩
  · unfold offset
    rw [Matrix.mulVec_sub, hY, ho, Matrix.mulVec_add]
    dsimp [v]
    abel
  · rw [ho, map_add, map_sub, map_add, hz, add_zero]
    abel

variable {x y : X.Grp i} (E : Exchange D X i x y)

include E in
theorem exchange_shift_norm :
    euclNorm (D.grid.mat *ᵥ E.shift) ≤ 5 * s ^ 13 := by
  have he : D.grid.mat *ᵥ E.shift =
      offset (D := D) y - (offset (D := D) x + displacement D X i x y) := by
    rw [← E.offset_eq]
    abel
  rw [he, sub_eq_add_neg]
  have h := euclNorm_add_le (offset (D := D) y)
    (-(offset (D := D) x + displacement D X i x y))
  rw [euclNorm_neg] at h
  have h' := euclNorm_add_le (offset (D := D) x) (displacement D X i x y)
  have hd := (displacement_spec E.geom.log E.period x y E.near).2
  have hx := offset_norm E.geom x
  have hy := offset_norm E.geom y
  have hs := side_le_pow E.geom 13 (by decide)
  linarith [E.near]

include E in
theorem exchange_labels :
    auxAnchor D X i x + (A).proj (D.grid.mat *ᵥ E.shift) = secondSite D X i y x ∧
    secondSite D X i x y + (A).proj (D.grid.mat *ᵥ E.shift) = auxAnchor D X i y := by
  change (A).proj (offset (D := D) x) + _ =
      (A).proj (offset (D := D) y + displacement D X i y x) ∧
    (A).proj (offset (D := D) x + displacement D X i x y) + _ =
      (A).proj (offset (D := D) y)
  rw [displacement_swap E.geom.log E.period x y E.near, ← map_add, ← map_add,
    E.offset_eq]
  constructor
  · congr 1
    rw [← E.offset_eq]
    abel
  · rfl

include E in
theorem actual_shift_fine (v : Lattice) :
    (T).proj (D.grid.mat *ᵥ anchor D X i y + (v + D.grid.mat *ᵥ E.shift)) =
      (T).proj (D.grid.mat *ᵥ anchor D X i x + v) := by
  have hz : (U).proj (anchor D X i y + E.shift - anchor D X i x) = 0 := by
    rw [map_sub, E.actual_eq, sub_self]
  have hp := (E.geom.coarse _).mpr ⟨_, hz, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hp
  rw [show D.grid.mat *ᵥ anchor D X i y + (v + D.grid.mat *ᵥ E.shift) =
    D.grid.mat *ᵥ (anchor D X i y + E.shift) + v by rw [Matrix.mulVec_add]; abel,
    map_add, hp, map_add]

include E in
theorem actual_shift_coarse (v : Lattice) :
    (U).proj (anchor D X i y + (v + E.shift)) =
      (U).proj (anchor D X i x + v) := by
  rw [show anchor D X i y + (v + E.shift) =
    (anchor D X i y + E.shift) + v by abel, map_add, E.actual_eq, map_add]

include E in
theorem shift_short_coarse (w : Lattice) (hw : euclNorm w ≤ 2 * s ^ 13) :
    euclNorm (w + E.shift) ≤ 8 * s ^ 13 := by
  have h := exchange_shift_norm E
  have he : euclNorm (D.grid.mat *ᵥ E.shift) = D.grid.side * euclNorm E.shift :=
    ObsTorus.norm_mat E.geom.lawful _
  have hside : (1 : ℝ) ≤ D.grid.side := by exact_mod_cast E.geom.lawful.side_pos
  have h' := mul_le_mul_of_nonneg_right hside (euclNorm_nonneg E.shift)
  rw [he] at h
  linarith [euclNorm_add_le w E.shift,
    pow_nonneg (show 0 ≤ s by linarith [E.geom.log]) 13]

include E in
theorem completeQ_exchange (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (u : AuxFine D) (hu : (A).dist (auxAnchor D X i x) u ≤ s ^ 13) :
    completeQ D X i y x q V (u + (A).proj (D.grid.mat *ᵥ E.shift)) =
      completeQ D X i x y q V u := by
  obtain ⟨v, hv, hnorm⟩ := exists_shortest (A) (auxAnchor D X i x) u
  let w := offset (D := D) x + v
  have hw : (A).proj w = u := by
    dsimp [w]
    rw [map_add, hv]
    change auxAnchor D X i x + (u - auxAnchor D X i x) = u
    abel
  have hn : euclNorm w ≤ 3 * s ^ 13 := by
    dsimp [w]
    linarith [euclNorm_add_le (offset (D := D) x) v, offset_norm E.geom x,
      side_le_pow E.geom 13 (by decide)]
  have hn' : euclNorm (w + D.grid.mat *ᵥ E.shift) ≤ 8 * s ^ 13 := by
    linarith [euclNorm_add_le w (D.grid.mat *ᵥ E.shift), exchange_shift_norm E]
  have hproj : (T).proj (D.grid.mat *ᵥ anchor D X i x + w) = x + (T).proj v := by
    dsimp [w, offset]
    rw [show D.grid.mat *ᵥ anchor D X i x +
      ((T).lift x - D.grid.mat *ᵥ anchor D X i x + v) = (T).lift x + v by abel,
      map_add, (T).proj_lift]
  have hd : (T).dist x ((T).proj (D.grid.mat *ᵥ anchor D X i x + w)) ≤ s ^ 13 := by
    rw [hproj]
    exact (ObsTorus.dist_le (T) (z := v) (by abel)).trans (hnorm ▸ hu)
  have hs0 : 0 ≤ s ^ 13 := pow_nonneg (by linarith [E.geom.log]) _
  have hdy : (T).dist y ((T).proj (D.grid.mat *ᵥ anchor D X i y +
      (w + D.grid.mat *ᵥ E.shift))) ≤ 4 * s ^ 13 := by
    rw [actual_shift_fine E]
    have hnear := E.near
    rw [dist_symm (T) x y] at hnear
    exact (dist_triangle (T) y x _).trans (by linarith)
  rw [← hw, ← map_add, completeQ_short E.geom y x q V hn' hdy,
    completeQ_short E.geom x y q V (by linarith) (by linarith), actual_shift_fine E]

include E in
theorem coarse_near_lift (j : AuxCoarse D)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0 (auxAnchor D X i x) j ≤ s ^ 13) :
    euclNorm ((B).lift j) ≤ 2 * s ^ 13 ∧
      X.liftParentDist D.grid i x (pull D X i x j) ≤ 3 * s ^ 13 := by
  have hp : (A).blockOf D.grid B (auxAnchor D X i x) = 0 := by
    change (A).blockOf D.grid B ((A).proj (offset (D := D) x)) = 0
    rw [blockOf_proj E.geom.lawful E.geom.auxCoarse, offset_index E.geom, map_zero]
  have hd := LiftChordProof.parentDist_lower (liftAux L D.strength) E.geom.lawful 0
    E.geom.auxCoarse (auxAnchor D X i x) j
  rw [hp] at hd
  have hnorm : (B).dist 0 j = euclNorm ((B).lift j) := by
    simpa only [sub_zero] using SpinContraction.square_dist_eq_lift
      (m := towerSide L (liftAuxSide D.strength) 1 1) 0 j
  rw [hnorm] at hd
  have hs := side_le_pow E.geom 13 (by decide)
  have hside : (1 : ℝ) ≤ D.grid.side := by exact_mod_cast E.geom.lawful.side_pos
  have hm := mul_le_mul_of_nonneg_right hside (euclNorm_nonneg ((B).lift j))
  refine ⟨by linarith, ?_⟩
  have hdist : (U).dist ((U).proj (anchor D X i x)) (pull D X i x j) ≤
      euclNorm ((B).lift j) :=
    ObsTorus.dist_le (U) (by unfold pull; rw [map_add]; abel)
  have ht := placeDist_triangle (T) ((T).sitePlace x)
    (D.grid.blockPlace ((U).lift ((U).proj (anchor D X i x))))
    (D.grid.blockPlace ((U).lift (pull D X i x j)))
  rw [block_place_dist E.geom.lawful (T) (U) E.geom.coarse] at ht
  have hnear := place_near_parent E.geom.lawful (T) (U) E.geom.coarse x
  change (T).placeDist ((T).sitePlace x)
    (D.grid.blockPlace ((U).lift ((U).proj (anchor D X i x)))) ≤ D.grid.side at hnear
  have hmul := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (α := ℝ) D.grid.side)
  rw [LiftChordProof.parentDist_eq_place X D.grid i E.geom.coarse]
  exact ht.trans (by linarith)

include E in
theorem pull_exchange (j : AuxCoarse D)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0 (auxAnchor D X i x) j ≤ s ^ 13) :
    pull D X i y (j + (B).proj E.shift) = pull D X i x j := by
  obtain ⟨hn, _⟩ := coarse_near_lift E j hj
  let w := (B).lift j
  have hw : (B).proj w = j := (B).proj_lift j
  have hn' := shift_short_coarse E w hn
  rw [← hw, ← map_add, pull_short E.geom y hn', actual_shift_coarse E,
    pull_short E.geom x (by linarith [pow_nonneg (show 0 ≤ s by linarith [E.geom.log]) 13])]

include E in
theorem completeV_exchange (V : Config (X.Grp (i + 1)) n) (j : AuxCoarse D)
    (hj : (liftAux L D.strength).liftParentDist D.grid 0 (auxAnchor D X i x) j ≤ s ^ 13) :
    completeV D X i y x V (j + (B).proj E.shift) = completeV D X i x y V j := by
  classical
  have h := (coarse_near_lift E j hj).2
  have hm : pull D X i x j ∈ blocks D X i x y := by
    apply Finset.mem_union_left
    simp only [TorusChain.liftBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.trans (three_pow_le E.geom 13 20 (by decide))
  have hm' : pull D X i x j ∈ blocks D X i y x := by
    unfold blocks at *
    rw [Finset.union_comm]
    exact hm
  unfold completeV
  rw [pull_exchange E j hj, ite_eq_left hm, ite_eq_left hm']

end

end SigmaModel.PinPatch
