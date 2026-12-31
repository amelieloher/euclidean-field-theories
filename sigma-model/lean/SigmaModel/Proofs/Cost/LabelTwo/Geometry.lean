module

public import SigmaModel.Proofs.Lift.BandFine.Geometry
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Statements.Cost.Separation
public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Cost.ExteriorTwo.CutoffGeometry

/-! The aligned descendant squares of the copy map, L4867–L4884. -/

public section

open scoped Matrix

namespace SigmaModel.CostLabelTwo

open CostTuples

variable {L J : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "g" => fun _ : ℕ => ordinaryGrid φ L
local notation "G" => Site (t 0) (t 0)

/-- All microscopic descendants of a given block are in its square of side L^l. -/
def blockOrigin (l : ℕ) (a : (X).Grp (0 + l)) : G :=
  ((X).per 0).proj ((ordinaryGrid φ (L ^ l)).mat *ᵥ ((X).per (0 + l)).lift a)

/-- A plane point with a prescribed block and offset projects to that block on the torus. -/
theorem ancestor_of_offset (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (z d : Lattice)
    (hd : d ∈ (ordinaryGrid φ (L ^ l)).block) :
    (X).liftAncestor g 0 l (((X).per 0).proj ((ordinaryGrid φ (L ^ l)).mat *ᵥ z + d)) =
      ((X).per (0 + l)).proj z := by
  rw [LiftBandFine.ancestor_project hL hX 0 l (by simpa using hl),
    LiftBandFine.ancestor_pow φ hL,
    show (ordinaryGrid φ (L ^ l)).mat *ᵥ z + d =
      d + (ordinaryGrid φ (L ^ l)).mat *ᵥ z by abel,
    (ordinaryGrid_isLawful φ (pow_pos hL l)).index_add,
    (ObsFold.mem_block (ordinaryGrid_isLawful φ (pow_pos hL l)) _).mp hd]
  simp

/-- The square in microscopic coordinates is precisely a fibre of the ancestor map. -/
theorem mem_blockSquare (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (a : (X).Grp (0 + l)) (x : G) :
    x ∈ square (blockOrigin (φ := φ) (L := L) l a) (L ^ l) ↔
      (X).liftAncestor g 0 l x = a := by
  let u := L ^ l
  let M := ordinaryGrid φ u
  have hu : 0 < u := pow_pos hL l
  constructor
  · intro hx
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
    let d : Lattice := ![(i : ℤ), (j : ℤ)]
    have hd : d ∈ M.block := (ObsGrid.ordinary_mem_block φ hu d).2 (by
      intro k
      fin_cases k <;> simp [d] <;> omega)
    have he : squareCorner (blockOrigin (φ := φ) (L := L) l a) i j =
        ((X).per 0).proj (M.mat *ᵥ ((X).per (0 + l)).lift a + d) := by
      rw [map_add]
      unfold squareCorner blockOrigin
      congr 1
      ext <;> simp [d, Periods.square]
    rw [he, ancestor_of_offset hL hX hl _ _ hd, ((X).per (0 + l)).proj_lift]
  · intro ha
    obtain ⟨z, hz, hi⟩ := LiftBandFine.cell_lift hL hX 0 l
      (by simpa using hl) (ha.trans (((X).per (0 + l)).proj_lift a).symm)
    rw [LiftBandFine.ancestor_pow φ hL] at hi
    let d : Lattice := z - M.mat *ᵥ ((X).per (0 + l)).lift a
    have hd : d ∈ M.block := by
      change z - M.mat *ᵥ ((X).per (0 + l)).lift a ∈ M.block
      rw [← hi]
      exact ObsEnergy.offset_mem (ordinaryGrid_isLawful φ hu) z
    have hcoord := (ObsGrid.ordinary_mem_block φ hu d).mp hd
    refine mem_square_coords.mpr ⟨(d 0).toNat, by have := hcoord 0; omega,
      (d 1).toNat, by have := hcoord 1; omega, ?_⟩
    rw [← hz, show z = M.mat *ᵥ ((X).per (0 + l)).lift a + d by
      simp [d], map_add]
    have h0 := Int.toNat_of_nonneg (hcoord 0).1
    have h1 := Int.toNat_of_nonneg (hcoord 1).1
    simp only [squareCorner, blockOrigin]
    congr 1
    apply Prod.ext
    · change ((d 0 : ℤ) : ZMod (t 0)) = ((d 0).toNat : ZMod (t 0))
      exact (congrArg (fun z : ℤ => (z : ZMod (t 0))) h0.symm).trans
        (Int.cast_natCast _)
    · change ((d 1 : ℤ) : ZMod (t 0)) = ((d 1).toNat : ZMod (t 0))
      exact (congrArg (fun z : ℤ => (z : ZMod (t 0))) h1.symm).trans
        (Int.cast_natCast _)

/-- The microscopic side is a multiple of the side at every admitted level. -/
theorem side_eq (hX : (X).IsCompatible g J) {l : ℕ} (hl : l ≤ J) :
    t 0 = L ^ l * t l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ih (Nat.le_of_succ_le hl), (rectChain_sides φ L t t J hX l (by omega)).1]
    rw [pow_succ, mul_assoc]

/-- The microscopic corner can be read on any plane lift of the coarse label. -/
theorem blockOrigin_proj (_hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (z : Lattice) :
    blockOrigin (φ := φ) (L := L) l (((X).per (0 + l)).proj z) =
      ((X).per 0).proj ((ordinaryGrid φ (L ^ l)).mat *ᵥ z) := by
  let M := ordinaryGrid φ (L ^ l)
  let T := (X).per (0 + l)
  have hz : T.proj (T.lift (T.proj z) - z) = 0 := by
    rw [map_sub, T.proj_lift, sub_self]
  have h := (LiftBandFine.coarse_pow φ L X hX 0 l (by simpa using hl)
    (M.mat *ᵥ (T.lift (T.proj z) - z))).mpr ⟨_, hz, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at h
  exact h

/-- All higher ancestors are constant on a descendant square. -/
theorem owner_nested (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l k : ℕ} (hl : l ≤ k) (hk : k ≤ J) {x y : G}
    (he : (X).liftAncestor g 0 l x = (X).liftAncestor g 0 l y) :
    (X).liftAncestor g 0 k x = (X).liftAncestor g 0 k y := by
  let z := ((X).per (0 + l)).lift ((X).liftAncestor g 0 l y)
  have h := ((X).per (0 + l)).proj_lift ((X).liftAncestor g 0 l y)
  obtain ⟨a, ha, ha'⟩ := LiftBandFine.cell_lift hL hX 0 l
    (by simpa using hl.trans hk) (he.trans h.symm)
  obtain ⟨b, hb, hb'⟩ := LiftBandFine.cell_lift hL hX 0 l
    (by simpa using hl.trans hk) h.symm
  rw [← ha, ← hb, LiftBandFine.ancestor_project hL hX 0 k (by simpa using hk),
    LiftBandFine.ancestor_project hL hX 0 k (by simpa using hk)]
  congr 1
  rw [← Nat.add_sub_of_le hl, LiftBandFine.ancestor_add, LiftBandFine.ancestor_add,
    ha', hb']

/-- The actual copy fibre is the cell in the forward chart of the full microscopic torus. -/
theorem blockSquare_eq_costCell (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (x : G) :
    square (blockOrigin (φ := φ) (L := L) l ((X).liftAncestor g 0 l x)) (L ^ l) =
      costCell 0 (L ^ l) x := by
  let u := L ^ l
  let z : Lattice := ![(x.1.val / u : ℕ), (x.2.val / u : ℕ)]
  let d : Lattice := ![(x.1.val % u : ℕ), (x.2.val % u : ℕ)]
  have hu : 0 < u := pow_pos hL l
  have hd : d ∈ (ordinaryGrid φ u).block := (ObsGrid.ordinary_mem_block φ hu _).2 (by
    intro j
    fin_cases j
    · change (0 : ℤ) ≤ (x.1.val % u : ℕ) ∧ (x.1.val % u : ℕ) < (u : ℤ)
      exact ⟨by positivity, by exact_mod_cast Nat.mod_lt x.1.val hu⟩
    · change (0 : ℤ) ≤ (x.2.val % u : ℕ) ∧ (x.2.val % u : ℕ) < (u : ℤ)
      exact ⟨by positivity, by exact_mod_cast Nat.mod_lt x.2.val hu⟩)
  have hx : ((X).per 0).proj ((ordinaryGrid φ u).mat *ᵥ z + d) = x := by
    rw [LiftBandFine.ordinary_mat]
    ext
    · change (((u : ℤ) * (x.1.val / u : ℕ) + (x.1.val % u : ℕ) : ℤ) :
        ZMod (t 0)) = x.1
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
      simp
    · change (((u : ℤ) * (x.2.val / u : ℕ) + (x.2.val % u : ℕ) : ℤ) :
        ZMod (t 0)) = x.2
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
      simp
  have ha := ancestor_of_offset hL hX hl z d hd
  change (X).liftAncestor g 0 l (((X).per 0).proj ((ordinaryGrid φ u).mat *ᵥ z + d)) =
    ((X).per (0 + l)).proj z at ha
  rw [hx] at ha
  rw [ha, blockOrigin_proj hL hX hl]
  unfold costCell
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, sub_zero]
  rw [LiftBandFine.ordinary_mat]
  congr 1
  apply Prod.ext
  · change (((u : ℤ) * (x.1.val / u : ℕ) : ℤ) : ZMod (t 0)) =
      ((x.1.val / u * u : ℕ) : ZMod (t 0))
    rw [← Nat.cast_mul, Nat.mul_comm u, Int.cast_natCast]
  · change (((u : ℤ) * (x.2.val / u : ℕ) : ℤ) : ZMod (t 0)) =
      ((x.2.val / u * u : ℕ) : ZMod (t 0))
    rw [← Nat.cast_mul, Nat.mul_comm u, Int.cast_natCast]

/-- The corner of each block is one of its own descendants. -/
theorem owner_origin (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (a : (X).Grp (0 + l)) :
    (X).liftAncestor g 0 l (blockOrigin (φ := φ) (L := L) l a) = a :=
  (mem_blockSquare hL hX hl a _).1 (mem_square_coords.mpr
    ⟨0, pow_pos hL _, 0, pow_pos hL _, by simp [squareCorner]⟩)

/-- The enlargement in L4827, in the microscopic chart. -/
@[expose] def expandedCell (l : ℕ) (a : (X).Grp (0 + l)) : Finset G :=
  square (blockOrigin (φ := φ) (L := L) l a -
    (((L ^ l : ℕ) : ZMod (t 0)), ((L ^ l : ℕ) : ZMod (t 0)))) (3 * L ^ l)

private def neighbour (l : ℕ) (a : (X).Grp (0 + l)) (p : Fin 3 × Fin 3) :
    (X).Grp (0 + l) :=
  ((X).per (0 + l)).proj (((X).per (0 + l)).lift a +
    ![(p.1.val : ℤ) - 1, (p.2.val : ℤ) - 1])

noncomputable def neighbourLabels (l : ℕ) (a : (X).Grp (0 + l)) : Finset ((X).Grp (0 + l)) :=
  open Classical in
  Finset.univ.image (neighbour l a)

theorem neighbourLabels_card (l : ℕ) (a : (X).Grp (0 + l)) :
    (neighbourLabels l a).card ≤ 9 := by
  classical
  unfold neighbourLabels
  exact Finset.card_image_le.trans (by simp)

private theorem neighbour_origin (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (a : (X).Grp (0 + l)) (p : Fin 3 × Fin 3) :
    blockOrigin (φ := φ) (L := L) l (neighbour l a p) =
      squareCorner (blockOrigin (φ := φ) (L := L) l a -
        (((L ^ l : ℕ) : ZMod (t 0)), ((L ^ l : ℕ) : ZMod (t 0))))
        (L ^ l * p.1.val) (L ^ l * p.2.val) := by
  unfold neighbour
  rw [blockOrigin_proj hL hX hl, Matrix.mulVec_add, map_add]
  unfold squareCorner blockOrigin
  simp only [sub_eq_add_neg, add_assoc]
  congr 1
  rw [LiftBandFine.ordinary_mat]
  apply Prod.ext
  · change ((((L ^ l : ℕ) : ℤ) * ((p.1.val : ℤ) - 1) : ℤ) : ZMod (t 0)) =
      -((L ^ l : ℕ) : ZMod (t 0)) + ((L ^ l * p.1.val : ℕ) : ZMod (t 0))
    push_cast
    ring
  · change ((((L ^ l : ℕ) : ℤ) * ((p.2.val : ℤ) - 1) : ℤ) : ZMod (t 0)) =
      -((L ^ l : ℕ) : ZMod (t 0)) + ((L ^ l * p.2.val : ℕ) : ZMod (t 0))
    push_cast
    ring

/-- Threefold enlargement is the union of at most nine descendant squares. -/
theorem expandedCell_mem (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (a : (X).Grp (0 + l)) (x : G) :
    x ∈ expandedCell (φ := φ) (L := L) l a ↔
      (X).liftAncestor g 0 l x ∈ neighbourLabels l a := by
  classical
  let u := L ^ l
  have hu : 0 < u := pow_pos hL l
  constructor
  · intro hx
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
    let p : Fin 3 × Fin 3 :=
      (⟨i / u, (Nat.div_lt_iff_lt_mul hu).2 (by simpa [mul_comm] using hi)⟩,
       ⟨j / u, (Nat.div_lt_iff_lt_mul hu).2 (by simpa [mul_comm] using hj)⟩)
    refine Finset.mem_image.mpr ⟨p, Finset.mem_univ _, ?_⟩
    symm
    apply (mem_blockSquare hL hX hl _ _).1
    rw [neighbour_origin hL hX hl]
    refine mem_square_coords.mpr ⟨i % u, Nat.mod_lt _ hu, j % u, Nat.mod_lt _ hu, ?_⟩
    rw [squareCorner_add]
    simp only [p]
    change squareCorner _ i j = squareCorner _ (u * (i / u) + i % u) (u * (j / u) + j % u)
    rw [Nat.div_add_mod i u, Nat.div_add_mod j u]
  · intro hx
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hx
    have hm := (mem_blockSquare hL hX hl (neighbour l a p) x).2 hp.symm
    rw [neighbour_origin hL hX hl] at hm
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hm
    rw [squareCorner_add]
    exact mem_square_coords.mpr ⟨_, by nlinarith [p.1.isLt], _, by nlinarith [p.2.isLt], rfl⟩

/-- The union of two enlargements is exactly the microscopic resampling region
for the union of the two nine-cell families. -/
theorem expandedPair_eq (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (a b : (X).Grp (0 + l)) :
    expandedCell (φ := φ) (L := L) l a ∪ expandedCell (φ := φ) (L := L) l b =
      (X).liftResamplingSites g l (neighbourLabels l a ∪ neighbourLabels l b) := by
  classical
  ext x
  simp [TorusChain.liftResamplingSites, expandedCell_mem hL hX hl]

/-- Every site of an enlarged square is within one width of a site of the original square. -/
theorem near_cell_of_mem_expanded {u : ℕ} (hu : 0 < u) {a x : G}
    (hx : x ∈ square (a - ((u : ZMod (t 0)), (u : ZMod (t 0)))) (3 * u)) :
    ∃ y ∈ square a u, siteMaxDist x y ≤ u := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  let i' := min (u - 1) (i - u)
  let j' := min (u - 1) (j - u)
  refine ⟨squareCorner a i' j', mem_square_coords.mpr
    ⟨i', by dsimp [i']; omega, j', by dsimp [j']; omega, rfl⟩, ?_⟩
  unfold squareCorner siteMaxDist
  apply max_le
  · refine (ScreenChains.natAbs_le_of_cast _ ((i : ℤ) - u - i') ?_).trans ?_
    · push_cast
      simp only [Prod.fst_add, Prod.fst_sub]
      ring
    · dsimp [i']
      omega
  · refine (ScreenChains.natAbs_le_of_cast _ ((j : ℤ) - u - j') ?_).trans ?_
    · push_cast
      simp only [Prod.snd_add, Prod.snd_sub]
      ring
    · dsimp [j']
      omega

omit [∀ i, NeZero (t i)] in
/-- A site within width w of the inner square lies in the parent square. -/
theorem near_inner_mem {S w : ℕ} {a x y : G}
    (hx : x ∈ square (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) (S - 2 * w))
    (hd : siteMaxDist y x ≤ w) : y ∈ square a S := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  let x := squareCorner (a + ((w : ZMod (t 0)), (w : ZMod (t 0)))) i j
  let z := (y.1 - x.1).valMinAbs
  let v := (y.2 - x.2).valMinAbs
  change max z.natAbs v.natAbs ≤ w at hd
  have hz := (le_max_left z.natAbs v.natAbs).trans hd
  have hv := (le_max_right z.natAbs v.natAbs).trans hd
  let I := ((w : ℤ) + i + z).toNat
  let J := ((w : ℤ) + j + v).toNat
  have hI : (I : ℤ) = (w : ℤ) + i + z := Int.toNat_of_nonneg (by omega)
  have hJ : (J : ℤ) = (w : ℤ) + j + v := Int.toNat_of_nonneg (by omega)
  refine mem_square_coords.mpr ⟨I, by omega, J, by omega, ?_⟩
  have hIz := congrArg (fun z : ℤ => (z : ZMod (t 0))) hI
  have hJv := congrArg (fun z : ℤ => (z : ZMod (t 0))) hJ
  push_cast at hIz hJv
  dsimp [z, v, x, squareCorner] at hIz hJv
  rw [ZMod.coe_valMinAbs] at hIz hJv
  apply Prod.ext
  · change y.1 = a.1 + (I : ZMod (t 0))
    rw [hIz]
    abel
  · change y.2 = a.2 + (J : ZMod (t 0))
    rw [hJv]
    abel

/-- Inclusion of a fine square in its ancestor's square. -/
theorem blockSquare_nested (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l k : ℕ} (hl : l ≤ k) (hk : k ≤ J) (x : G) :
    square (blockOrigin (φ := φ) (L := L) l ((X).liftAncestor g 0 l x)) (L ^ l) ⊆
      square (blockOrigin (φ := φ) (L := L) k ((X).liftAncestor g 0 k x)) (L ^ k) := by
  intro y hy
  rw [mem_blockSquare hL hX hk]
  exact owner_nested hL hX hl hk ((mem_blockSquare hL hX (hl.trans hk) _ _).1 hy)

/-- Child enlargements are contained in the enlargement of their parent. -/
theorem expanded_nested (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l k : ℕ} (hl : l ≤ k) (hk : k ≤ J) (x : G) :
    expandedCell (φ := φ) (L := L) l ((X).liftAncestor g 0 l x) ⊆
      expandedCell (φ := φ) (L := L) k ((X).liftAncestor g 0 k x) := by
  intro y hy
  obtain ⟨z, hz, hd⟩ := near_cell_of_mem_expanded (t := t) (pow_pos hL l) hy
  exact CostExteriorTwo.mem_enlargement _ _ _
    (blockSquare_nested hL hX hl hk x hz) (hd.trans (Nat.pow_le_pow_right hL hl))

/-- The cells partition the torus, and their cardinalities are the squared side length. -/
theorem blockSquare_card (_hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (a : (X).Grp (0 + l)) :
    (square (blockOrigin (φ := φ) (L := L) l a) (L ^ l)).card = (L ^ l) ^ 2 := by
  apply square_card
  rw [side_eq hX hl]
  exact Nat.le_mul_of_pos_right _ (NeZero.pos (t l))

/-- Counting all microscopic pairs by their two ancestors. -/
theorem sum_owner_pair (hL : 0 < L) (hX : (X).IsCompatible g J)
    {l : ℕ} (hl : l ≤ J) (f : (X).Grp (0 + l) × (X).Grp (0 + l) → ℝ) :
    (∑ z : G × G, f ((X).liftAncestor g 0 l z.1, (X).liftAncestor g 0 l z.2)) =
      ((L : ℝ) ^ l) ^ 4 * ∑ z, f z := by
  rw [Fintype.sum_prod_type (f := fun z : G × G =>
    f ((X).liftAncestor g 0 l z.1, (X).liftAncestor g 0 l z.2)),
    Fintype.sum_prod_type (f := f)]
  calc
    _ = ∑ x : G, (L : ℝ) ^ (2 * l) *
        ∑ b : (X).Grp (0 + l), f ((X).liftAncestor g 0 l x, b) := by
      apply Finset.sum_congr rfl
      intro x _
      exact LiftBandFine.sum_ancestor hL hX 0 l (by simpa using hl)
        (fun b => f ((X).liftAncestor g 0 l x, b))
    _ = _ := by
      rw [← Finset.mul_sum]
      rw [show (∑ x : G, ∑ b : (X).Grp (0 + l), f ((X).liftAncestor g 0 l x, b)) =
          (L : ℝ) ^ (2 * l) * ∑ a : (X).Grp (0 + l), ∑ b, f (a, b) from
        LiftBandFine.sum_ancestor hL hX 0 l (by simpa using hl) (fun a => ∑ b, f (a, b))]
      rw [Nat.mul_comm 2 l, pow_mul]
      ring

end SigmaModel.CostLabelTwo

