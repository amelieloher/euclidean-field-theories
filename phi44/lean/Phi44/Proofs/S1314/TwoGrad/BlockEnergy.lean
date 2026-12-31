module

public import Phi44.Defs.S7.Reference
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Energy of a block-constant field

Only the positive faces of the centered blocks contribute to the
nearest-neighbor energy. This gives the inverse-width correction in
the block Gram matrix at paper line 5311.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.TwoGrad

/-- Coordinates in a centered block of the torus. -/
@[expose] public def blockPoint {k N : ℕ} (r : ℕ) (y : TorusSite N) (i : Fin 4 → Fin (k + 1)) :
    TorusSite ((k + 1) * N) := fun j => (((y j).val * (k + 1) + (i j).val : ℕ) : ZMod ((k + 1) * N)) - (r : ZMod ((k + 1) * N))

private theorem blockPoint_val {k N : ℕ} [NeZero N] (r : ℕ) (y : TorusSite N)
    (i : Fin 4 → Fin (k + 1)) (j : Fin 4) :
    (blockPoint r y i j + (r : ZMod ((k + 1) * N))).val = (y j).val * (k + 1) + (i j).val := by
  dsimp only [blockPoint]
  rw [sub_add_cancel, ZMod.val_natCast_of_lt]
  calc
    _ < ((y j).val + 1) * (k + 1) := by rw [Nat.add_mul, one_mul]; gcongr; exact (i j).isLt
    _ ≤ _ := by rw [Nat.mul_comm (k + 1) N]; gcongr; exact (y j).val_lt

/-- The centered block coordinates partition the torus. -/
public theorem blockPoint_bijective {k N : ℕ} [NeZero N] (r : ℕ) :
    Function.Bijective (fun z : TorusSite N × (Fin 4 → Fin (k + 1)) =>
      blockPoint r z.1 z.2) := by
  constructor
  · intro ⟨y, i⟩ ⟨z, l⟩ he
    have h (j : Fin 4) : (y j).val * (k + 1) + (i j).val =
        (z j).val * (k + 1) + (l j).val := by
      simpa only [blockPoint_val] using
        congrArg (fun x : TorusSite ((k + 1) * N) => (x j + (r : ZMod ((k + 1) * N))).val) he
    have hl : i = l := by
      funext j
      apply Fin.ext
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (i j).isLt, Nat.mod_eq_of_lt (l j).isLt] using
        congrArg (· % (k + 1)) (h j)
    subst l
    congr 1
    funext j
    apply ZMod.val_injective
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_right_cancel (h j))
  · intro x
    let v (j : Fin 4) := (x j + (r : ZMod ((k + 1) * N))).val
    have hb : 0 < k + 1 := Nat.succ_pos _
    have hv (j : Fin 4) : v j / (k + 1) < N := by
      apply (Nat.div_lt_iff_lt_mul hb).mpr
      rw [Nat.mul_comm]
      exact ZMod.val_lt _
    refine ⟨(fun j => (v j / (k + 1) : ℕ), fun j => ⟨v j % (k + 1), Nat.mod_lt _ hb⟩), ?_⟩
    funext j
    dsimp only [blockPoint]
    rw [ZMod.val_natCast_of_lt (hv j)]
    have hd : v j / (k + 1) * (k + 1) + v j % (k + 1) = v j := by
      rw [add_comm, Nat.mul_comm, Nat.mod_add_div]
    rw [hd]
    simp [v]

/-- A point belongs to the centered block exactly when its coordinates lie in the block. -/
public theorem inBlock_iff_coordinates {k N : ℕ} [NeZero N] {r : ℕ} (hr : k = 2 * r)
    (y : TorusSite N) (x : TorusSite ((k + 1) * N)) :
    inBlock (k + 1) y x ↔ ∃ i : Fin 4 → Fin (k + 1), blockPoint r y i = x := by
  have hb : k + 1 ≤ (k + 1) * N := Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hc : inBlock (k + 1) y x ↔ ∀ j, cdist (x j) (scaleSite (k + 1) y j) ≤ r := by
    have hthreshold (m : ℕ) : (m : ℝ) < ((k + 1 : ℕ) : ℝ) / 2 ↔ m ≤ r := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      change (m : ℝ) * (↑(2 : ℕ) : ℝ) < ↑(k + 1) ↔ _
      rw [← Nat.cast_mul, Nat.cast_lt]
      omega
    unfold inBlock torusDistInf
    rw [hthreshold]
    simp only [Finset.sup_le_iff, Finset.mem_univ, true_implies]
  rw [hc]
  constructor
  · intro h
    let c (j : Fin 4) := scaleSite (k + 1) y j
    have hcoord (j : Fin 4) : ∃ t : Fin (k + 1),
        c j + (t.val : ZMod ((k + 1) * N)) - (r : ZMod ((k + 1) * N)) = x j := by
      have hh := h j
      change min (x j - c j).val (c j - x j).val ≤ r at hh
      rcases min_le_iff.mp hh with hplus | hminus
      · refine ⟨⟨(x j - c j).val + r, by omega⟩, ?_⟩
        simp only [Nat.cast_add, ZMod.natCast_zmod_val]
        abel
      · refine ⟨⟨r - (c j - x j).val, by omega⟩, ?_⟩
        rw [Fin.val_mk, Nat.cast_sub hminus, ZMod.natCast_zmod_val]
        abel
    choose i hi using hcoord
    refine ⟨i, ?_⟩
    funext j
    simpa only [blockPoint, c, scaleSite, Nat.cast_add] using hi j
  · rintro ⟨i, rfl⟩ j
    let t := (i j).val
    have ht : t < k + 1 := (i j).isLt
    let c (j : Fin 4) := scaleSite (k + 1) y j
    have he : blockPoint r y i j = c j + (t : ZMod ((k + 1) * N)) - (r : ZMod ((k + 1) * N)) := by
      simp only [blockPoint, c, scaleSite, t, Nat.cast_add]
    rw [he]
    change min (c j + (t : ZMod ((k + 1) * N)) - (r : ZMod ((k + 1) * N)) - c j).val (c j - (c j + (t : ZMod ((k + 1) * N)) - (r : ZMod ((k + 1) * N)))).val ≤ r
    rcases le_total r t with h | h
    · have hlt : t - r < (k + 1) * N := by omega
      apply min_le_iff.mpr
      left
      rw [show c j + (t : ZMod ((k + 1) * N)) - (r : ZMod ((k + 1) * N)) - c j = ((t - r : ℕ) : ZMod _) by
        rw [Nat.cast_sub h]; abel, ZMod.val_natCast_of_lt hlt]
      omega
    · have hlt : r - t < (k + 1) * N := by omega
      apply min_le_iff.mpr
      right
      rw [show c j - (c j + (t : ZMod ((k + 1) * N)) - (r : ZMod ((k + 1) * N))) = ((r - t : ℕ) : ZMod _) by
        rw [Nat.cast_sub h]; abel, ZMod.val_natCast_of_lt hlt]
      omega

/-- Moving along an interior positive bond advances the corresponding block coordinate. -/
public theorem blockPoint_step {k N : ℕ} (r : ℕ) (y : TorusSite N)
    (x : Fin 4 → Fin (k + 1)) (i : Fin 4) (hi : (x i).val < k) :
    blockPoint r y (Function.update x i (Fin.ofNat (k + 1) ((x i).val + 1))) =
      blockPoint r y x + unitSite i := by
  funext j
  change blockPoint r y _ j = blockPoint r y x j +
    (Pi.single i 1 : TorusSite ((k + 1) * N)) j
  rcases eq_or_ne j i with rfl | hj
  · simp only [blockPoint, Function.update_self, Pi.single_eq_same]
    have he : (Fin.ofNat (k + 1) ((x j).val + 1)).val = (x j).val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [he, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    abel
  · simp only [blockPoint, Function.update_of_ne hj, Pi.single_eq_of_ne hj, add_zero]

/-- The negative torus Laplacian has the nearest-neighbor bond energy. -/
public theorem torusEnergy {N : ℕ} [NeZero N] (f : TorusField N) :
    f ⬝ᵥ (-laplacian N *ᵥ f) = ∑ x, ∑ i, (f (x + unitSite i) - f x) ^ 2 := by
  simp only [neg_mulVec, dotProduct, Pi.neg_apply, laplacian_mulVec_apply, ← Finset.sum_neg_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => (f (x + unitSite i) - f x) ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  let e : TorusSite N := unitSite i
  have hs : (∑ x, f (x + e) ^ 2) = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight e) (fun x => f x ^ 2)
  have hc : (∑ x, f x * f (x - e)) = ∑ x, f x * f (x + e) := by
    calc
      _ = ∑ x, f (x + e) * f ((x + e) - e) :=
        (Equiv.sum_comp (Equiv.addRight e) (fun x => f x * f (x - e))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [add_sub_cancel_right, mul_comm]
  have hl (x : TorusSite N) :
      f x * -(f (x + e) + f (x - e) - 2 * f x) =
        2 * f x ^ 2 - f x * f (x + e) - f x * f (x - e) := by ring
  have hr (x : TorusSite N) :
      (f (x + e) - f x) ^ 2 = f (x + e) ^ 2 + f x ^ 2 - 2 * (f x * f (x + e)) := by ring
  change (∑ x, f x * -(f (x + e) + f (x - e) - 2 * f x)) =
    ∑ x, (f (x + e) - f x) ^ 2
  simp only [hl, hr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hc]
  ring


/-- At a positive face the next site lies in the neighboring block. -/
public theorem blockPoint_boundary {k N : ℕ} [NeZero N] (hN : 1 < N)
    (r : ℕ) (y : TorusSite N) (x : Fin 4 → Fin (k + 1)) (i : Fin 4) (hi : (x i).val = k) :
    blockPoint r (y + unitSite i) (Function.update x i 0) = blockPoint r y x + unitSite i := by
  funext j
  change blockPoint r (y + unitSite i) _ j = blockPoint r y x j +
    (Pi.single i 1 : TorusSite ((k + 1) * N)) j
  rcases eq_or_ne j i with rfl | hj
  · simp only [blockPoint, Function.update_self, Pi.single_eq_same, Fin.val_zero,
      add_zero, Pi.add_apply, unitSite, ZMod.val_add, ZMod.val_one'' hN.ne', hi]
    have hred (a : ℕ) :
        (↑(a % N * (k + 1)) : ZMod ((k + 1) * N)) = ↑(a * (k + 1)) := by
      rw [Nat.mul_comm (a % N), ← Nat.mul_mod_mul_left, ZMod.natCast_mod, Nat.mul_comm (k + 1) a]
    rw [hred, Nat.add_mul, one_mul]
    push_cast
    ring
  · simp only [blockPoint, Function.update_of_ne hj, Pi.single_eq_of_ne hj, Pi.add_apply,
      unitSite, add_zero]

private theorem transpose_blockAvg_at_point {k N r : ℕ} [NeZero N] (hr : k = 2 * r)
    (y : TorusSite N) (i : Fin 4 → Fin (k + 1)) (v : TorusField N) :
    ((blockAvg (k + 1) N)ᵀ *ᵥ v) (blockPoint r y i) =
      (((k + 1 : ℕ) : ℝ) ^ 3)⁻¹ * v y := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, blockAvg, of_apply]
  rw [Finset.sum_eq_single y]
  · rw [ite_eq_left ((inBlock_iff_coordinates hr _ _).2 ⟨i, rfl⟩)]
  · intro z _ hzy
    have hn : ¬inBlock (k + 1) z (blockPoint r y i) := by
      intro hz
      obtain ⟨j, hj⟩ := (inBlock_iff_coordinates hr _ _).1 hz
      exact hzy (congrArg Prod.fst ((blockPoint_bijective r).1 (a₁ := (z, j))
        (a₂ := (y, i)) hj))
    rw [ite_eq_right hn, zero_mul]
  · simp

private theorem card_block_face (k : ℕ) (i : Fin 4) :
    (Finset.univ.filter fun x : Fin 4 → Fin (k + 1) => (x i).val = k).card = (k + 1) ^ 3 := by
  classical
  let a : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have he : ∀ (x : Fin 4 → Fin (k + 1)), (x i).val = k ↔ x i = a :=
    fun x => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  simp_rw [he]
  let e : (Fin 3 → Fin (k + 1)) ≃ {x : Fin 4 → Fin (k + 1) // x i = a} :=
    { toFun := fun x => ⟨i.insertNth a x, Fin.insertNth_apply_same (α := fun _ => Fin (k + 1)) i a x⟩
      invFun := fun x => i.removeNth x.val
      left_inv := fun x => by
        change i.removeNth (i.insertNth (α := fun _ => Fin (k + 1)) a x) = x
        exact Fin.removeNth_insertNth (α := fun _ => Fin (k + 1)) i a x
      right_inv := fun x => Subtype.ext (by
        change i.insertNth a (i.removeNth x.val) = x.val
        exact (congrArg (fun a' => i.insertNth a' (i.removeNth x.val)) x.property.symm).trans
          (Fin.insertNth_self_removeNth (α := fun _ => Fin (k + 1)) i x.val)) }
  simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_subtype] using (Fintype.card_congr e).symm

/-- Compressing the fine energy to centered block profiles gives the coarse energy
scaled by the reciprocal width, for the normalization used at line 5311. -/
public theorem block_laplacian_quad {k N : ℕ} [NeZero N] (hN : 1 < N) (r : ℕ) (hr : k = 2 * r)
    (v : TorusField N) :
    let U := (((k + 1 : ℕ) : ℝ)) • blockAvg (k + 1) N
    let w := Uᵀ *ᵥ v
    w ⬝ᵥ (-laplacian ((k + 1) * N) *ᵥ w) =
      (((k + 1 : ℕ) : ℝ))⁻¹ * (v ⬝ᵥ (-laplacian N *ᵥ v)) := by
  classical
  dsimp only
  let U := (((k + 1 : ℕ) : ℝ)) • blockAvg (k + 1) N
  let w := Uᵀ *ᵥ v
  change w ⬝ᵥ (-laplacian ((k + 1) * N) *ᵥ w) = _
  have hw (y) (x) : w (blockPoint r y x) =
      ((((k + 1 : ℕ) : ℝ))⁻¹ ^ 2) * v y := by
    simp only [w, U, transpose_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      transpose_blockAvg_at_point hr]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [torusEnergy, torusEnergy]
  let e := Equiv.ofBijective _ (blockPoint_bijective (k := k) (N := N) r)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hterm (x : Fin 4 → Fin (k + 1)) :
      (w (blockPoint r y x + unitSite i) - w (blockPoint r y x)) ^ 2 =
        if (x i).val = k then
          (((k + 1 : ℕ) : ℝ))⁻¹ ^ 4 * (v (y + unitSite i) - v y) ^ 2 else 0 := by
    split_ifs with hx
    · rw [← blockPoint_boundary hN r y x i hx, hw, hw]
      ring
    · have hlt : (x i).val < k := by have := (x i).isLt; omega
      rw [← blockPoint_step r y x i hlt, hw, hw, sub_self, zero_pow (by decide : 2 ≠ 0)]
  change (∑ x, (w (blockPoint r y x + unitSite i) - w (blockPoint r y x)) ^ 2) = _
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, card_block_face, nsmul_eq_mul, Nat.cast_pow]
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp


open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem laplacian_hermitian (N : ℕ) [NeZero N] : (laplacian N).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  ext x y
  simp only [Matrix.transpose_apply, laplacian, Matrix.of_apply]
  have hplus (k : Fin 4) : (x = y + unitSite k) ↔ (y = x - unitSite k) :=
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have hminus (k : Fin 4) : (x = y - unitSite k) ↔ (y = x + unitSite k) :=
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp_rw [hplus, hminus, add_comm, eq_comm (a := x) (b := y)]

private theorem laplacian_energy_le {N : ℕ} [NeZero N] (f : TorusField N) :
    f ⬝ᵥ (-laplacian N *ᵥ f) ≤ 16 * (f ⬝ᵥ f) := by
  rw [torusEnergy, Finset.sum_comm]
  have hdir (k : Fin 4) : (∑ x, (f (x + unitSite k) - f x) ^ 2) ≤ 4 * (f ⬝ᵥ f) := by
    have hshift : (∑ x, f (x + unitSite k) ^ 2) = ∑ x, f x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (unitSite k)) (fun x => f x ^ 2)
    calc
      _ ≤ ∑ x, (2 * f (x + unitSite k) ^ 2 + 2 * f x ^ 2) := by
        apply Finset.sum_le_sum
        intro x _
        nlinarith only [sq_nonneg (f (x + unitSite k) + f x)]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
        simp only [dotProduct, pow_two]
        ring
  calc
    _ ≤ ∑ _ : Fin 4, 4 * (f ⬝ᵥ f) := Finset.sum_le_sum fun k _ => hdir k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring


private theorem negLaplacian_posSemidef (N : ℕ) [NeZero N] : (-laplacian N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (laplacian_hermitian N).neg fun f => ?_
  rw [star_trivial, torusEnergy]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem compression_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (U : Matrix Y X ℝ) {A B : Matrix X X ℝ} (h : A ≤ B) :
    U * A * Uᵀ ≤ U * B * Uᵀ := by
  rw [Matrix.le_iff] at h ⊢
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same U

/-- Smoothing changes the Gram matrix of the normalized block sums
by at most half the reciprocal block width, as in Step 6. -/
public theorem block_gram_order_le {k N : ℕ} [NeZero N] (hN : 1 < N) (r : ℕ) (hr : k = 2 * r) :
    let U := (((k + 1 : ℕ) : ℝ)) • blockAvg (k + 1) N
    let B := U * smoothing ((k + 1) * N)
    0 ≤ 1 - B * Bᵀ ∧ 1 - B * Bᵀ ≤
      algebraMap ℝ (Matrix (TorusSite N) (TorusSite N) ℝ) (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
  let s := ((k + 1 : ℕ) : ℝ)
  let L := (k + 1) * N
  let U := s • blockAvg (k + 1) N
  let A := smoothing L
  let D := -laplacian L
  let B := U * A
  change 0 ≤ 1 - B * Bᵀ ∧ _
  have hs : 0 < s := by dsimp [s]; positivity
  have hD : 0 ≤ D := (negLaplacian_posSemidef L).nonneg
  have hA : 0 ≤ A := (referenceMatricesPosDef L).1.posSemidef.nonneg
  have hAherm := (referenceMatricesPosDef L).1.isHermitian
  have hAt : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hAherm
  have hdiff : 1 - A = (64 : ℝ)⁻¹ • D := by
    dsimp only [A, D]
    rw [smoothing, sub_add_cancel_left, smul_neg]
  have hdiff0 : 0 ≤ 1 - A := by
    rw [hdiff]
    exact (hD.posSemidef.smul (by norm_num)).nonneg
  have hprod0 : 0 ≤ 1 - A * A := by
    have hc : Commute (1 - A) (1 + A) :=
      (Commute.one_right (1 - A)).add_right
        ((Commute.one_left A).sub_left (Commute.refl A))
    have hh := Commute.mul_nonneg hdiff0 (add_nonneg Matrix.PosSemidef.one.nonneg hA) hc
    rwa [show (1 - A) * (1 + A) = 1 - A * A by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel] at hh
  have hupper : 1 - A * A ≤ (1 / 32 : ℝ) • D := by
    have hsq : 0 ≤ (1 - A) * (1 - A) := Commute.mul_nonneg hdiff0 hdiff0 (Commute.refl _)
    rw [Matrix.le_iff, ← Matrix.nonneg_iff_posSemidef]
    convert hsq using 1
    calc
      (1 / 32 : ℝ) • D - (1 - A * A) = (1 - A) + (1 - A) - (1 - A * A) := by
        rw [hdiff, ← add_smul]
        norm_num
      _ = _ := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  have hUU : U * Uᵀ = 1 := by
    have ho : Odd (k + 1) := ⟨r, by omega⟩
    simp only [U, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      blockAvgMulTranspose _ ho _]
    change (s * (s * (s ^ 2)⁻¹)) • _ = _
    rw [show s * (s * (s ^ 2)⁻¹) = 1 by field_simp, one_smul]
  have hBB : 1 - B * Bᵀ = U * (1 - A * A) * Uᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hUU]
    simp only [B, transpose_mul, hAt, Matrix.mul_assoc]
  have hB0 : 0 ≤ 1 - B * Bᵀ := by
    rw [hBB]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hprod0.posSemidef.mul_mul_conjTranspose_same U).nonneg
  have hcomp := compression_le U hupper
  rw [← hBB, Matrix.mul_smul, Matrix.smul_mul] at hcomp
  have hco : (1 / 32 : ℝ) • (U * D * Uᵀ) ≤
      (algebraMap ℝ (Matrix (TorusSite N) (TorusSite N) ℝ)) (1 / (2 * s)) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · have hC : (U * D * Uᵀ).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          hD.posSemidef.mul_mul_conjTranspose_same U
      exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
        (hC.isHermitian.smul (IsSelfAdjoint.all _))
    · intro v
      rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, smul_mulVec, one_mulVec,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hquad : v ⬝ᵥ (U * D * Uᵀ) *ᵥ v =
          (Uᵀ *ᵥ v) ⬝ᵥ D *ᵥ (Uᵀ *ᵥ v) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        simpa only [transpose_transpose, dotProduct_comm (D *ᵥ (Uᵀ *ᵥ v))] using
          (dotProduct_transpose_mulVec (A := Uᵀ) (x := v) (y := D *ᵥ (Uᵀ *ᵥ v)))
      rw [hquad, show (Uᵀ *ᵥ v) ⬝ᵥ D *ᵥ (Uᵀ *ᵥ v) =
        s⁻¹ * (v ⬝ᵥ (-laplacian N *ᵥ v)) from block_laplacian_quad hN r hr v]
      have hh := mul_le_mul_of_nonneg_left (laplacian_energy_le v) (inv_nonneg.mpr hs.le)
      rw [sub_nonneg]
      calc
        _ ≤ (1 / 32 : ℝ) * (s⁻¹ * (16 * (v ⬝ᵥ v))) :=
          mul_le_mul_of_nonneg_left hh (by norm_num)
        _ = _ := by
          field_simp
          ring
  exact ⟨hB0, hcomp.trans hco⟩

private theorem norm_sub_gram_le {X : Type*} [Fintype X] [DecidableEq X]
    (G : Matrix X X ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h0 : 0 ≤ 1 - G) (hle : 1 - G ≤ algebraMap ℝ (Matrix X X ℝ) a) :
    ‖G - 1‖ ≤ a := by
  rw [← norm_neg, neg_sub]
  let A := 1 - G
  have hp : A.PosSemidef := h0.posSemidef
  have hn : ∀ i, ‖hp.isHermitian.eigenvalues i‖ ≤ a := by
    intro i
    have hm : hp.isHermitian.eigenvalues i ∈ spectrum ℝ A := by
      rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.eigenvalues_nonneg i)]
    exact (le_algebraMap_iff_spectrum_le (isHermitian_iff_isSelfAdjoint.mp hp.isHermitian)).mp
      hle _ hm
  change ‖A‖ ≤ a
  conv_lhs => rw [hp.isHermitian.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  exact (pi_norm_le_iff_of_nonneg ha).mpr hn

/-- The order bounds of a positive semidefinite matrix bound its
Euclidean operator norm. -/
public theorem norm_of_positive_le {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h0 : 0 ≤ A) (hle : A ≤ algebraMap ℝ (Matrix X X ℝ) a) : ‖A‖ ≤ a := by
  have he : 1 - (1 - A) = A := sub_sub_cancel 1 A
  have h := norm_sub_gram_le (1 - A) a ha (he.symm ▸ h0) (he.symm ▸ hle)
  rwa [← norm_neg, neg_sub, he] at h

/-- The (L²) operator norm estimate in Step 6. -/
public theorem block_gram_norm_le {k N : ℕ} [NeZero N] (hN : 1 < N) (r : ℕ) (hr : k = 2 * r) :
    let U := (((k + 1 : ℕ) : ℝ)) • blockAvg (k + 1) N
    let B := U * smoothing ((k + 1) * N)
    ‖B * Bᵀ - 1‖ ≤ (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) := by
  dsimp only
  obtain ⟨h0, hle⟩ := block_gram_order_le hN r hr
  have hn : (0 : ℝ) ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by positivity
  exact norm_sub_gram_le _ _ hn h0 hle

end Phi44.Proofs.TwoGrad
