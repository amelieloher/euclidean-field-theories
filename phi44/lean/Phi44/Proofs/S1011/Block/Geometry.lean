module

public import Phi44.Defs.S1011.TwoTori
public import Phi44.Statements.Foundations.S9.Correlation
import Phi44.Proofs.S7.Ref.MassDerivative

/-! # The finite-torus block vector

The block vector is the one defined at line 3594. Its Dirichlet energy
counts the two faces in each of four directions, as used at line 3777.
The covariance column identity is the one used at line 3787.
-/

open Matrix MeasureTheory
open scoped Matrix ENNReal

namespace Phi44.Proofs.BlockGeometry

/-- Coordinates in a centered block of the torus. -/
private def blockPoint {k N : ℕ} (r : ℕ) (y : TorusSite N) (i : Fin 4 → Fin (k + 1)) :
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
private theorem blockPoint_bijective {k N : ℕ} [NeZero N] (r : ℕ) :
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
private theorem inBlock_iff_coordinates {k N : ℕ} [NeZero N] {r : ℕ} (hr : k = 2 * r)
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
private theorem blockPoint_step {k N : ℕ} (r : ℕ) (y : TorusSite N)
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
private theorem torusEnergy {N : ℕ} [NeZero N] (f : TorusField N) :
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
private theorem blockPoint_boundary {k N : ℕ} [NeZero N] (hN : 1 < N)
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
private theorem block_laplacian_quad {k N : ℕ} [NeZero N] (hN : 1 < N) (r : ℕ) (hr : k = 2 * r)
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


private theorem single_energy {N : ℕ} [NeZero N] (hN : 1 < N) :
    let v : TorusField N := Pi.single 0 1
    v ⬝ᵥ (-laplacian N *ᵥ v) = 8 := by
  intro v
  have hn (i : Fin 4) : (unitSite i : TorusSite N) ≠ 0 := by
    intro he
    have hc := congrFun he i
    simp only [unitSite, Pi.single_eq_same, Pi.zero_apply] at hc
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_one'' hN.ne', ZMod.val_zero] at hv
    exact Nat.one_ne_zero hv
  change Pi.single (0 : TorusSite N) 1 ⬝ᵥ
    (-laplacian N *ᵥ Pi.single (0 : TorusSite N) 1) = 8
  rw [single_dotProduct, one_mul, neg_mulVec, Pi.neg_apply, laplacian_mulVec_apply]
  simp only [zero_add, zero_sub, Pi.single_eq_same,
    Pi.single_eq_of_ne (hn _), Pi.single_eq_of_ne (neg_ne_zero.mpr (hn _)),
    zero_add, mul_one]
  norm_num

/-- The factor 8 in line 3777 counts the crossings of the boundary. -/
public theorem blockVector_energy {s N : ℕ} [NeZero s] [NeZero N] (hN : 1 < N) (hs : Odd s) :
    let w : TorusField (s * N) := (blockAvg s N)ᵀ *ᵥ Pi.single 0 1
    w ⬝ᵥ (-laplacian (s * N) *ᵥ w) = 8 * ((s : ℝ) ^ 3)⁻¹ := by
  obtain ⟨r, hr⟩ := hs
  subst s
  intro w
  have h := block_laplacian_quad (k := 2 * r) hN r rfl (Pi.single 0 1)
  simp only [transpose_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul] at h
  change ((2 * r + 1 : ℕ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) *
    (w ⬝ᵥ (-laplacian ((2 * r + 1) * N) *ᵥ w))) =
      ((2 * r + 1 : ℕ) : ℝ)⁻¹ *
        (Pi.single 0 1 ⬝ᵥ (-laplacian N *ᵥ Pi.single 0 1)) at h
  rw [single_energy hN] at h
  have hn : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  apply (mul_left_cancel₀ hn)
  apply (mul_left_cancel₀ hn)
  rw [h]
  field_simp

private theorem backwardGradient_abs_sum {L : ℕ} [NeZero L] (w : TorusField L) :
    (∑ x, ∑ i, |w (x - unitSite i) - w x|) =
      ∑ x, ∑ i, |w (x + unitSite i) - w x| := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => |w (x + unitSite i) - w x|)]
  apply Finset.sum_congr rfl
  intro i _
  let f (x : TorusSite L) := |w (x - unitSite i) - w x|
  change (∑ x : TorusSite L, f x) = _
  have hshift : (∑ x : TorusSite L, f (x + unitSite i)) = ∑ x : TorusSite L, f x :=
    Equiv.sum_comp (Equiv.addRight (unitSite i)) f
  rw [← hshift]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold f
  rw [add_sub_cancel_right]
  exact abs_sub_comm _ _

/-- The absolute sum of the boundary coefficients is bounded uniformly in the block side. -/
public theorem blockBoundary_abs_sum {s N : ℕ} [NeZero s] [NeZero N] (hN : 1 < N) (hs : Odd s) :
    let w : TorusField (s * N) := (blockAvg s N)ᵀ *ᵥ Pi.single 0 1
    ∑ x, |((-laplacian (s * N)) *ᵥ w) x| ≤ 16 := by
  intro w
  classical
  have hw (x : TorusSite (s * N)) :
      w x = if inBlock s (0 : TorusSite N) x then ((s : ℝ) ^ 3)⁻¹ else 0 := by
    change ((blockAvg s N)ᵀ *ᵥ Pi.single 0 1) x = _
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply, blockAvg, Matrix.of_apply]
  have hpos : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hg (x y : TorusSite (s * N)) :
      |w x - w y| = (s : ℝ) ^ 3 * (w x - w y) ^ 2 := by
    rw [hw x, hw y]
    split_ifs
    · simp
    · rw [sub_zero, abs_of_nonneg (by positivity)]
      field_simp
    · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity), neg_sq]
      field_simp
    · simp
  have henergy := blockVector_energy hN hs
  change w ⬝ᵥ (-laplacian (s * N) *ᵥ w) = _ at henergy
  have hsum : ∑ x, ∑ i, |w (x + unitSite i) - w x| = 8 := by
    simp_rw [hg, ← Finset.mul_sum]
    rw [← torusEnergy, henergy]
    field_simp
  have hminus : ∑ x, ∑ i, |w (x - unitSite i) - w x| = 8 :=
    (backwardGradient_abs_sum w).trans hsum
  calc
    _ ≤ ∑ x, ∑ i, (|w (x + unitSite i) - w x| + |w (x - unitSite i) - w x|) := by
      apply Finset.sum_le_sum
      intro x _
      rw [neg_mulVec, Pi.neg_apply, abs_neg, laplacian_mulVec_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [show w (x + unitSite i) + w (x - unitSite i) - 2 * w x =
        (w (x + unitSite i) - w x) + (w (x - unitSite i) - w x) by ring]
      exact abs_add_le _ _
    _ = _ := by simp only [Finset.sum_add_distrib, hsum, hminus]; norm_num

private theorem negative_laplacian_sum_zero {N : ℕ} [NeZero N] (f : TorusField N) :
    ∑ x, ((-laplacian N) *ᵥ f) x = 0 := by
  simp only [neg_mulVec, Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]
  simp_rw [laplacian_mulVec_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have hp := Equiv.sum_comp (Equiv.addRight (unitSite (N := N) k)) f
  have hm := Equiv.sum_comp (Equiv.subRight (unitSite (N := N) k)) f
  change (∑ x, f (x + unitSite k)) = ∑ x, f x at hp
  change (∑ x, f (x - unitSite k)) = ∑ x, f x at hm
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hm, ← Finset.mul_sum]
  ring

/-- The infrared bound on the boundary term at line 3777, before division by 64. -/
public theorem blockBoundary_secondMoment (h : InfraredBound.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hN : 1 < N) (hs : Odd s) (hside : Even (s * N))
    {g : ℝ} (hg : 0 < g) (mass : ℝ) :
    let w : TorusField (s * N) := (blockAvg s N)ᵀ *ᵥ Pi.single 0 1
    let v := (-laplacian (s * N)) *ᵥ w
    ∫⁻ φ, ENNReal.ofReal ((v ⬝ᵥ φ) ^ 2) ∂torusGibbs (s * N) mass g ≤
      ENNReal.ofReal (8 * ((s : ℝ) ^ 3)⁻¹) := by
  intro w v
  have hd := h g hg (s * N) hside mass v w (negative_laplacian_sum_zero w) rfl
  rw [dotProduct_comm, blockVector_energy hN hs] at hd
  exact hd

/-- The covariance column in lines 3594 and 3787. -/
public theorem blockReference_column {b N : ℕ} [NeZero b] [NeZero N]
    (m : ℕ) (ν t : ℝ) (h : (refCov b m N ν t).PosDef) :
    condMean b 0 m N ν t * refCov b m N ν t =
      (refEnergy b m N ν t)⁻¹ * (blockAvg (b ^ m) N)ᵀ := by
  rw [condMean_zero_eq, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit), Matrix.mul_one]

end Phi44.Proofs.BlockGeometry
