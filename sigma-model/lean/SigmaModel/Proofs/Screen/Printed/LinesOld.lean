module

public import SigmaModel.Statements.Screen.Printed
import Mathlib.Tactic.Linarith

/-!
# The older grid sets are coordinate lines (L6083-L6093)

If `S` divides the periods, `screenGrid o S X` in the square is a set `screenLines`.
-/

public section

namespace SigmaModel.ScreenPrintedLines

private theorem val_small {p m i : ℕ} (hp : p = 0 ∨ m + 2 ≤ p) (_hi : i < m) :
    ((i : ℕ) : ZMod p).val = i := by
  rcases p with - | p
  · exact Int.natAbs_natCast i
  · exact ZMod.val_natCast_of_lt (by omega)

/-- The residue of an offset in coordinates, when `S` divides the period. -/
private theorem res_eq {S p : ℕ} (hS : 0 < S) (hp : p = 0 ∨ S ∣ p) (i : ℕ) (e : ZMod p) :
    ((i : ZMod p) - e).valMinAbs % (S : ℤ) = 0 ↔ i % S = (e.valMinAbs % (S : ℤ)).toNat % S := by
  have hd : (S : ℤ) ∣ p := by
    rcases hp with rfl | h
    · simp
    · exact_mod_cast h
  have h1 : (((((i : ZMod p) - e).valMinAbs : ℤ)) : ZMod p) =
      (((i : ℤ) - e.valMinAbs : ℤ) : ZMod p) := by
    simp
  obtain ⟨c, hc⟩ := hd.trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1)
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  have h2 := Int.emod_nonneg e.valMinAbs hS'.ne'
  have h3 := Int.emod_lt_of_pos e.valMinAbs hS'
  have h4 : ((e.valMinAbs % (S : ℤ)).toNat : ℤ) = e.valMinAbs % (S : ℤ) := Int.toNat_of_nonneg h2
  have h5 : ((i % S : ℕ) : ℤ) = (i : ℤ) % S := by push_cast; rfl
  have h6 : (e.valMinAbs % (S : ℤ)).toNat % S = (e.valMinAbs % (S : ℤ)).toNat :=
    Nat.mod_eq_of_lt (by omega)
  rw [h6, ← Int.natCast_inj, h4, h5, ← Int.dvd_iff_emod_eq_zero]
  change (S : ℤ) ∣ _ ↔ (i : ℤ) ≡ e.valMinAbs [ZMOD S]
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  have h7 : ((i : ZMod p) - e).valMinAbs = (i : ℤ) - e.valMinAbs - S * c := by linarith
  rw [h7]
  exact ⟨fun h => by simpa using dvd_add h (dvd_mul_right (S : ℤ) c),
    fun h => dvd_sub h (dvd_mul_right _ _)⟩

/-- If `S` divides the periods, `screenGrid o S X` is a set `screenLines`. -/
theorem grid_is_lines {t w S : ℕ} (hS : 0 < S) (ht : t = 0 ∨ 10 * S + 2 ≤ t)
    (hw : w = 0 ∨ 10 * S + 2 ≤ w)
    (ht' : t = 0 ∨ S ∣ t) (hw' : w = 0 ∨ S ∣ w) (b o : Site t w) :
    ∃ r s, screenGrid o S (square b (10 * S)) = screenLines b S r s (square b (10 * S)) := by
  refine ⟨((o.1 - b.1).valMinAbs % (S : ℤ)).toNat, ((o.2 - b.2).valMinAbs % (S : ℤ)).toNat, ?_⟩
  refine Finset.filter_congr fun x hx => ?_
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
  simp only [Finset.mem_product, Finset.mem_range] at hij
  have e1 : (b + ((i : ZMod t), (j : ZMod w))).1 - o.1 = (i : ZMod t) - (o.1 - b.1) := by
    simp; ring
  have e2 : (b + ((i : ZMod t), (j : ZMod w))).2 - o.2 = (j : ZMod w) - (o.2 - b.2) := by
    simp; ring
  have e3 : ((b + ((i : ZMod t), (j : ZMod w))).1 - b.1).val = i := by
    simpa using val_small ht hij.1
  have e4 : ((b + ((i : ZMod t), (j : ZMod w))).2 - b.2).val = j := by
    simpa using val_small hw hij.2
  unfold onScreenGrid
  rw [e1, e2, e3, e4, res_eq hS ht', res_eq hS hw']

end SigmaModel.ScreenPrintedLines
