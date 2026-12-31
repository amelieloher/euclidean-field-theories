module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.Foundations.Fnd.Ineq.Boxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Block coordinates and the torus Poincaré inequality from paper line 685. -/

public section

open scoped Matrix
open Matrix

namespace Phi44.Proofs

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

private theorem blockAvg_coordinates {k N : ℕ} [NeZero N] {r : ℕ} (hr : k = 2 * r)
    (y : TorusSite N) (f : TorusField ((k + 1) * N)) :
    (blockAvg (k + 1) N *ᵥ f) y =
      (((k : ℝ) + 1) ^ 3)⁻¹ * ∑ i, f (blockPoint r y i) := by
  classical
  have hsubset : Finset.univ.filter (inBlock (k + 1) y) = Finset.univ.image (blockPoint r y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact inBlock_iff_coordinates hr y x
  have hinj : Function.Injective (blockPoint (k := k) r y) := by
    intro i j h
    have hi : Function.Injective (fun z : TorusSite N × (Fin 4 → Fin (k + 1)) =>
        blockPoint r z.1 z.2) := (blockPoint_bijective r).1
    exact congrArg Prod.snd (@hi (y, i) (y, j) h)
  simp only [mulVec, dotProduct, blockAvg, Matrix.of_apply, ite_mul, zero_mul,
    Nat.cast_add, Nat.cast_one, ← Finset.sum_filter, hsubset, Finset.sum_image hinj.injOn,
    Finset.mul_sum]

theorem blockPoincare : BlockPoincare.Stmt := by
  intro b N _ _ hb f
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne b)
  obtain ⟨r, hr⟩ := hb
  have hr' : k = 2 * r := by omega
  let L : ℝ := (k : ℝ) + 1
  have hcast : ((k + 1 : ℕ) : ℝ) = L := by simp [L]
  have hL : 0 < L := by dsimp [L]; positivity
  let e := Equiv.ofBijective _ (blockPoint_bijective (k := k) (N := N) r)
  have hsum (F : TorusSite ((k + 1) * N) → ℝ) :
      ∑ x, F x = ∑ y, ∑ x, F (blockPoint r y x) :=
    (e.sum_comp F).symm.trans (Fintype.sum_prod_type _)
  let G (x : TorusSite ((k + 1) * N)) := ∑ i, (f (x + unitSite i) - f x) ^ 2
  have hG : 0 ≤ ∑ x, G x :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlocal (y : TorusSite N) :
      ∑ x : Fin 4 → Fin (k + 1), f (blockPoint r y x) ^ 2 ≤
        L ^ 2 / 2 * (∑ x, G (blockPoint r y x)) +
        L ^ 2 * (blockAvg (k + 1) N *ᵥ f) y ^ 2 := by
    let u : (Fin 4 → Fin (k + 1)) → ℝ := f ∘ blockPoint r y
    let S : ℝ := ∑ x, u x
    have hcard : (Fintype.card (Fin 4 → Fin (k + 1)) : ℝ) = L ^ 4 := by
      simp [L]
    have hmean : ∑ x, (u x - (L ^ 4)⁻¹ * S) ^ 2 = (∑ x, u x ^ 2) - (L ^ 4)⁻¹ * S ^ 2 := by
      have h (x) : (u x - (L ^ 4)⁻¹ * S) ^ 2 =
          u x ^ 2 - (2 * (L ^ 4)⁻¹ * S) * u x + ((L ^ 4)⁻¹ * S) ^ 2 := by ring
      simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
      change _ - _ * S + _ = _
      field_simp
      ring
    have hvariance := rectangularPoincare (fun _ : Fin 4 => k) (k + 1) (fun _ => le_rfl) u
    rw [hcard, hcast] at hvariance
    change (∑ x, (u x - (L ^ 4)⁻¹ * S) ^ 2) ≤ _ at hvariance
    rw [hmean] at hvariance
    have hbonds : (∑ x, ∑ i, if (x i).val < k then
        (u (Function.update x i (Fin.ofNat (k + 1) ((x i).val + 1))) - u x) ^ 2 else 0) ≤
          ∑ x, G (blockPoint r y x) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · simp only [u, Function.comp_apply, blockPoint_step r y x i hi, le_rfl]
      · exact sq_nonneg _
    have ht : L ^ 2 * (blockAvg (k + 1) N *ᵥ f) y ^ 2 = (L ^ 4)⁻¹ * S ^ 2 := by
      rw [blockAvg_coordinates hr']
      change L ^ 2 * ((L ^ 3)⁻¹ * S) ^ 2 = _
      field_simp
    rw [ht]
    change (∑ x, u x ^ 2) ≤ _
    have hbound := hvariance.trans (mul_le_mul_of_nonneg_left hbonds
      (show 0 ≤ L ^ 2 / 2 by positivity))
    change _ ≤ L ^ 2 / 2 * _ at hbound
    linarith only [hbound]
  have hglobal := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hlocal y)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hglobal
  rw [← hsum G] at hglobal
  have hT : 0 ≤ ∑ y, (blockAvg (k + 1) N *ᵥ f) y ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [torusEnergy, show ((k.succ : ℕ) : ℝ) = L from hcast]
  change (L ^ 2)⁻¹ * (∑ x, f x ^ 2) ≤ (∑ x, G x) + 2 * ∑ y, (blockAvg (k + 1) N *ᵥ f) y ^ 2
  rw [← div_eq_inv_mul, div_le_iff₀ (pow_pos hL 2)]
  rw [hsum (fun x => f x ^ 2)]
  refine hglobal.trans ?_
  have hG' := mul_nonneg (sq_nonneg L) hG
  have hT' := mul_nonneg (sq_nonneg L) hT
  linarith only [hG', hT']

end Phi44.Proofs
