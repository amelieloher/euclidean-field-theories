module

public import SigmaModel.Statements.FieldLimit.LiftLocal
public import SigmaModel.Proofs.Cost.LiftOne.Geometry
public import SigmaModel.Proofs.Cost.LiftOne.Period
public import SigmaModel.Proofs.Cost.LabelOne.Geometry
public import SigmaModel.Proofs.FieldLimit.Scale.Scale

/-! FieldLiftLocal, L7999–L8010: descendants and the microscopic lift collar. -/

public section

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne
open scoped Matrix

variable {L J : ℕ} {φ : ℝ → ℝ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]

local notation "X" => rectChain T T
local notation "g" => fun _ : ℕ => ordinaryGrid φ L

/-- The microscopic descendants of the plane label are exactly its wrapped square. -/
theorem owner_cell (hL : 0 < L) (hc : (X).IsCompatible g J) (k : ℕ) (hk : k ≤ J)
    (z : Lattice) (x : Site (T 0) (T 0)) :
    owner (φ := φ) (L := L) k x = ((X).per k).proj z ↔
      x ∈ square (fieldCorner (T 0) (T 0) (L ^ k) z) (L ^ k) := by
  let M := ordinaryGrid φ (L^k)
  let a := fieldCorner (T 0) (T 0) (L^k) z
  have hM := ordinaryGrid_isLawful φ (pow_pos hL k)
  have hcorner : ((X).per 0).proj (M.mat *ᵥ z) = a := by
    dsimp [M, a]
    rw [LiftBandFine.ordinary_mat]
    rfl
  have howner (y : Lattice) :
      owner (φ := φ) (L := L) k (((X).per 0).proj y) = ((X).per k).proj (M.index y) :=
    owner_project hL hc k hk y
  constructor
  · intro hx
    have hx' : (X).liftAncestor g 0 k x = ((X).per (0+k)).proj z := by
      have aux (l m : ℕ) (h : l = m) :
          cast (congrArg (X).Grp h) (((X).per l).proj z) = ((X).per m).proj z := by
        subst m
        rfl
      apply (Equiv.cast (congrArg (X).Grp (Nat.zero_add k))).injective
      change owner (φ := φ) (L := L) k x = _
      rw [show (Equiv.cast (congrArg (X).Grp (Nat.zero_add k)))
        (((X).per (0+k)).proj z) = ((X).per k).proj z from aux (0+k) k (Nat.zero_add k)]
      exact hx
    obtain ⟨y, hy, hindex⟩ := LiftBandFine.cell_lift hL hc 0 k (by omega) hx'
    rw [LiftBandFine.ancestor_pow φ hL] at hindex
    let d := y - M.mat *ᵥ z
    have hd : d ∈ M.block := by
      change y - M.mat *ᵥ z ∈ M.block
      rw [← hindex]
      exact ObsEnergy.offset_mem hM y
    have hcoord := (ObsGrid.ordinary_mem_block φ (pow_pos hL k) d).1 hd
    refine CostTuples.mem_square_coords.mpr ⟨(d 0).toNat, by have := hcoord 0; omega,
      (d 1).toNat, by have := hcoord 1; omega, ?_⟩
    rw [← hy, show y = M.mat *ᵥ z + d by simp [d], map_add, hcorner]
    apply Prod.ext
    · change a.1 + (d 0 : ZMod (T 0)) = a.1 + ((d 0).toNat : ZMod (T 0))
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hcoord 0).1]
    · change a.2 + (d 1 : ZMod (T 0)) = a.2 + ((d 1).toNat : ZMod (T 0))
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hcoord 1).1]
  · rintro hx
    obtain ⟨r, hr, s, hs, rfl⟩ := CostTuples.mem_square_coords.mp hx
    let d : Lattice := ![(r : ℤ), (s : ℤ)]
    have hd : d ∈ M.block := (ObsGrid.ordinary_mem_block φ (pow_pos hL k) d).2 (by
      intro i
      fin_cases i
      · change (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) < (L ^ k : ℕ)
        exact ⟨by positivity, by exact_mod_cast hr⟩
      · change (0 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) < (L ^ k : ℕ)
        exact ⟨by positivity, by exact_mod_cast hs⟩)
    have he : CostTuples.squareCorner a r s = ((X).per 0).proj (M.mat *ᵥ z + d) := by
      rw [map_add, hcorner]
      ext <;> simp [d, Periods.square, CostTuples.squareCorner]
    rw [he, howner, add_comm (M.mat *ᵥ z), hM.index_add,
      (ObsFold.mem_block hM _).mp hd, zero_add]

/-- An active lifted array or copy defect stays within the reduced square collar. -/
theorem support_collar {n : ℕ} [NeZero L] (hL : 0 < L)
    (hc : (X).IsCompatible g J) (k : ℕ) (hk : k ≤ J)
    (D : ℕ → LiftStepData n L)
    (F : LiftLabel ((X).Grp k) n → (X).LocHistory J n → ℝ)
    (R : ℕ → ℝ) (hR : ∀ i < k, 0 ≤ R i)
    (hker : ∀ i < k, ∀ (q : (X).LocHistory J n) a b,
      (X).liftHistoryStep D q i a b ≠ 0 →
        (X).liftParentDist (g i) i a.1 b.1 ≤ R i)
    (a : Site (T 0) (T 0)) (S w v : ℕ)
    (htop : ∀ q b y, F b q ≠ 0 → owner (φ := φ) (L := L) k y = b.1 →
      y ∈ square (a + ((w : ZMod (T 0)), (w : ZMod (T 0)))) (S-2*w))
    (hroom : ∑ i ∈ Finset.range k, (L : ℝ)^i * (L+R i) + v ≤ w) :
    (∀ i ≤ k, ∀ q b x, owner (φ := φ) (L := L) i x = b.1 →
      lifted D k F i b q ≠ 0 →
      x ∈ square (a + ((v : ZMod (T 0)), (v : ZMod (T 0)))) (S-2*v)) ∧
    (∀ i < k, ∀ q b x, owner (φ := φ) (L := L) i x = b.1 →
      delta D g k F i b q ≠ 0 →
      x ∈ square (a + ((v : ZMod (T 0)), (v : ZMod (T 0)))) (S-2*v)) := by
  have hdist (i : ℕ) (x y : Site (T 0) (T 0))
      (hy : y ∈ square (a + ((w : ZMod (T 0)), (w : ZMod (T 0)))) (S-2*w))
      (hxy : ((X).per 0).dist x y ≤ ∑ l ∈ Finset.Ico i k, (L : ℝ)^l * (L+R l)) :
      x ∈ square (a + ((v : ZMod (T 0)), (v : ZMod (T 0)))) (S-2*v) := by
    apply square_collar a x y hy
    rw [ObsEnergy.dist_symm]
    have hsum : ∑ l ∈ Finset.Ico i k, (L : ℝ)^l * (L+R l) ≤
        ∑ l ∈ Finset.range k, (L : ℝ)^l * (L+R l) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl => Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2)
        (fun l hl _ => mul_nonneg (by positivity)
          (add_nonneg (by positivity) (hR l (Finset.mem_range.mp hl))))
    linarith only [hxy, hsum, hroom]
  constructor
  · intro i hi q b x hx hb
    obtain ⟨c, y, hc', hy, hxy⟩ := lifted_support D hk hL hc F R hker i hi q b x hx hb
    exact hdist i x y (htop q c y hc' hy) hxy
  · intro i hi q b x hx hb
    obtain ⟨c, y, hc', hy, hxy⟩ := delta_support D hk hL hc F R hR hker hi q b x hx hb
    exact hdist i x y (htop q c y hc' hy) hxy

/-- A nonzero rotation label comes from a plane weight carried by its cell. -/
theorem fieldRotation_support {n k : ℕ} (hL : 0 < L)
    (hc : (X).IsCompatible g J) (hk : k ≤ J)
    (o : Lattice) (w : Lattice → ℝ) (u : Amb n) (q : (X).LocHistory k n)
    (b : LiftLabel ((X).Grp k) n) (y : Site (T 0) (T 0))
    (hy : owner (φ := φ) (L := L) k y = b.1)
    (hb : (X).fieldRotation ⟨k, Nat.lt_succ_self k⟩ o w u q b ≠ 0) :
    ∃ z, w z ≠ 0 ∧ y ∈ square (fieldCorner (T 0) (T 0) (L^k) (o+z)) (L^k) := by
  have hw : (X).fieldCoarseWeight k o w b.1 ≠ 0 := by
    intro hz
    apply hb
    simp [TorusChain.fieldRotation, pointRotation, hz]
  obtain ⟨z, hz⟩ : ∃ z : {z : Lattice // ((X).per k).proj (o+z) = b.1},
      w z ≠ 0 := by
    by_contra! he
    apply hw
    simp [TorusChain.fieldCoarseWeight, he]
  exact ⟨z, hz, (owner_cell hL hc k hk (o+z.val) y).1 (hy.trans z.property.symm)⟩

end SigmaModel.FieldLiftLocalAux
