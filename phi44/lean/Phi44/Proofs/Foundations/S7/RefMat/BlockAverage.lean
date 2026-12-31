module

public import Phi44.Statements.Foundations.S7.BlockAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Block averages on the torus

The count and orthogonality of blocks used at paper lines 588 and 641–645.
-/

open scoped Matrix
open Matrix

namespace Phi44.Proofs

private theorem close_iff_offset {s N r : ℕ} [NeZero s] [NeZero N]
    (hs : s = 2 * r + 1) (a c : ZMod (s * N)) :
    cdist a c ≤ r ↔ ∃ j : Fin s, a = c + (j.val : ZMod (s * N)) - (r : ZMod (s * N)) := by
  have hside : s ≤ s * N := Nat.le_mul_of_pos_right _ (NeZero.pos N)
  unfold cdist
  rw [min_le_iff]
  constructor
  · rintro (h | h)
    · refine ⟨⟨r + (a - c).val, by omega⟩, ?_⟩
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    · refine ⟨⟨r - (c - a).val, by omega⟩, ?_⟩
      simp only [Nat.cast_sub h, ZMod.natCast_zmod_val]
      abel
  · rintro ⟨j, hj⟩
    have hjs := j.isLt
    by_cases h : r ≤ j.val
    · left
      have he : a - c = ((j.val - r : ℕ) : ZMod (s * N)) := by
        rw [hj, Nat.cast_sub h]
        abel
      rw [he, ZMod.val_cast_of_lt (by omega)]
      omega
    · right
      have he : c - a = ((r - j.val : ℕ) : ZMod (s * N)) := by
        rw [hj, Nat.cast_sub (by omega)]
        abel
      rw [he, ZMod.val_cast_of_lt (by omega)]
      omega

private def blockPoint {s N : ℕ} (r : ℕ) (y : TorusSite N) (j : Fin 4 → Fin s) :
    TorusSite (s * N) :=
  fun k => (((y k).val * s + (j k).val : ℕ) : ZMod (s * N)) - (r : ZMod (s * N))

private theorem blockPoint_injective {s N : ℕ} [NeZero s] [NeZero N] (r : ℕ) :
    Function.Injective (fun p : TorusSite N × (Fin 4 → Fin s) => blockPoint r p.1 p.2) := by
  intro ⟨y, i⟩ ⟨z, j⟩ h
  have hval (a : ZMod N) (k : Fin s) : a.val * s + k.val < s * N := by
    calc
      _ < a.val * s + s := Nat.add_lt_add_left k.isLt _
      _ = (a.val + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ s * N := by rw [Nat.mul_comm s N]; exact Nat.mul_le_mul_right _ a.val_lt
  have hcode (k : Fin 4) : (y k).val * s + (i k).val = (z k).val * s + (j k).val := by
    have he := congrFun h k
    change (↑((y k).val * s + (i k).val) : ZMod (s * N)) - ↑r =
      ↑((z k).val * s + (j k).val) - ↑r at he
    have hv := congrArg ZMod.val (sub_left_injective he)
    rwa [ZMod.val_cast_of_lt (hval (y k) (i k)), ZMod.val_cast_of_lt (hval (z k) (j k))] at hv
  apply Prod.ext
  · funext k
    apply ZMod.val_injective
    have he := congrArg (· / s) (hcode k)
    simpa [Nat.mul_comm _ s, Nat.mul_add_div (NeZero.pos s),
      Nat.div_eq_of_lt (i k).isLt, Nat.div_eq_of_lt (j k).isLt] using he
  · funext k
    apply Fin.ext
    have he := congrArg (· % s) (hcode k)
    simpa [Nat.mul_comm _ s, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (i k).isLt, Nat.mod_eq_of_lt (j k).isLt] using he

private theorem inBlock_iff_point {s N r : ℕ} [NeZero s] [NeZero N]
    (hs : s = 2 * r + 1) (y : TorusSite N) (x : TorusSite (s * N)) :
    inBlock s y x ↔ ∃ j : Fin 4 → Fin s, x = blockPoint r y j := by
  classical
  have hdist : inBlock s y x ↔ ∀ k, cdist (x k) (scaleSite s y k) ≤ r := by
    unfold inBlock torusDistInf
    have hs' : (s : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hs
    rw [hs']
    constructor
    · intro h
      have hn : (Finset.univ.sup fun k => cdist (x k) (scaleSite s y k)) ≤ r := by
        by_contra! hle
        have hcast : (r : ℝ) + 1 ≤ ((Finset.univ.sup
            fun k => cdist (x k) (scaleSite s y k) : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      intro k
      exact (Finset.sup_le_iff.mp hn) k (Finset.mem_univ _)
    · intro h
      have hn : (Finset.univ.sup fun k => cdist (x k) (scaleSite s y k)) ≤ r :=
        Finset.sup_le fun k _ => h k
      have hh : ((Finset.univ.sup fun k => cdist (x k) (scaleSite s y k) : ℕ) : ℝ) ≤ r := by
        exact_mod_cast hn
      linarith
  rw [hdist]
  simp_rw [close_iff_offset hs, scaleSite]
  constructor
  · intro h
    choose j hj using h
    exact ⟨j, funext fun k => by simpa only [blockPoint, Nat.cast_add] using hj k⟩
  · rintro ⟨j, rfl⟩ k
    exact ⟨j k, by rw [blockPoint, Nat.cast_add]⟩

/-- Block averaging followed by its transpose multiplies by the inverse squared side. -/
public theorem blockAvgMulTranspose : Phi44.blockAvg_mul_transpose.Stmt := by
  classical
  intro s _ hs N _
  obtain ⟨r, hr⟩ := hs
  have hside : s = 2 * r + 1 := by omega
  have hmem := inBlock_iff_point (N := N) hside
  have hinj := blockPoint_injective (s := s) (N := N) r
  have hcard (y : TorusSite N) :
      (Finset.univ.filter (inBlock s y)).card = s ^ 4 := by
    let e : (Fin 4 → Fin s) ≃ {x // inBlock s y x} :=
      Equiv.ofBijective (fun j => ⟨blockPoint r y j, (hmem y _).2 ⟨j, rfl⟩⟩) (by
        constructor
        · intro i j h
          exact congrArg Prod.snd (hinj (a₁ := (y, i)) (a₂ := (y, j)) (congrArg Subtype.val h))
        · intro x
          obtain ⟨j, hj⟩ := (hmem y x.val).1 x.property
          exact ⟨j, Subtype.ext hj.symm⟩)
    simpa [Fintype.card_pi, Fintype.card_subtype, Fintype.card_fin, Finset.prod_const, Finset.card_univ] using (Fintype.card_congr e).symm
  ext y z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockAvg, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  by_cases hyz : y = z
  · subst z
    simp only [ite_true, mul_one, ite_zero_mul_ite_zero, and_self]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow]
    have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
    field_simp
  · rw [ite_eq_right hyz, mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : inBlock s y x
    · have hnx : ¬inBlock s z x := by
        intro hz
        obtain ⟨i, hi⟩ := (hmem y x).1 hx
        obtain ⟨j, hj⟩ := (hmem z x).1 hz
        exact hyz (congrArg Prod.fst (hinj (a₁ := (y, i)) (a₂ := (z, j)) (hi.symm.trans hj)))
      simp only [ite_eq_right hnx, mul_zero]
    · simp only [ite_eq_right hx, zero_mul]

end Phi44.Proofs
