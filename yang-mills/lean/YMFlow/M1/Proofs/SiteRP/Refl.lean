module

public import YMFlow.M1.Proofs.SiteRP.Mp
public import YMFlow.M1.Statements.Large
import YMFlow.Lib.Torus.Torus01

/-!
# The reflection `z_i ↦ 2k - z_i` on points and links (helper of SiteRP)
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open YMFlow

variable (L : ℕ+) (i : Dir) (k : ℤ)

/-- The reflection of the points. -/
def refl (x : Pt (Torus L)) : Pt (Torus L) := (reflSym L i k).apply x

theorem refl_apply (x : Pt (Torus L)) (m : Dir) :
    refl L i k x m = if m = i then ((2 * k : ℤ) : Torus L) - x m else x m := by
  by_cases h : m = i
  · simp [refl, Sym.apply, Sym.sgn, reflSym, h, Lib.Torus.perm_one_symm]
    ring
  · simp [refl, Sym.apply, Sym.sgn, reflSym, h, Lib.Torus.perm_one_symm]

/-- The image link of the reflection. -/
def tau (e : Link (Torus L)) : Link (Torus L) := ((reflSym L i k).applyLink e).1

/-- The orientation of the image link. -/
def sg (e : Link (Torus L)) : Bool := ((reflSym L i k).applyLink e).2

theorem tau_def (e : Link (Torus L)) :
    tau L i k e = if e.2 = i then (refl L i k e.1 - unit i, i) else (refl L i k e.1, e.2) := by
  by_cases h : e.2 = i
  · simp [tau, Sym.applyLink, reflSym, h, refl]
  · simp [tau, Sym.applyLink, reflSym, h, refl]

theorem sg_def (e : Link (Torus L)) : sg L i k e = if e.2 = i then false else true := by
  by_cases h : e.2 = i
  · simp [sg, Sym.applyLink, reflSym, h]
  · simp [sg, Sym.applyLink, reflSym, h]

theorem unit_apply {R : Type} [CommRing R] (j m : Dir) :
    (unit j : Pt R) m = if m = j then 1 else 0 := by
  simp [unit, Pi.single_apply]

theorem refl_refl (x : Pt (Torus L)) : refl L i k (refl L i k x) = x := by
  funext m
  by_cases h : m = i
  · simp [refl_apply, h]
  · simp [refl_apply, h]

theorem refl_sub_unit (y : Pt (Torus L)) :
    refl L i k (y - unit i) = refl L i k y + unit i := by
  funext m
  by_cases h : m = i
  · simp [refl_apply, unit_apply, h]
    ring
  · simp [refl_apply, unit_apply, h]

theorem refl_add_unit_ne (y : Pt (Torus L)) {j : Dir} (hj : j ≠ i) :
    refl L i k (y + unit j) = refl L i k y + unit j := by
  funext m
  by_cases h : m = i
  · simp [refl_apply, unit_apply, h, hj.symm]
  · simp [refl_apply, unit_apply, h]

theorem refl_add_unit (y : Pt (Torus L)) :
    refl L i k (y + unit i) = refl L i k y - unit i := by
  funext m
  by_cases h : m = i
  · simp [refl_apply, unit_apply, h]
    ring
  · simp [refl_apply, unit_apply, h]

theorem tau_tau (e : Link (Torus L)) : tau L i k (tau L i k e) = e := by
  obtain ⟨x, j⟩ := e
  by_cases h : j = i
  · subst h
    simp [tau_def, refl_sub_unit, refl_refl]
  · simp [tau_def, h, refl_refl]

/-! ## Residues -/

theorem val_eq_of_cast {n : ℕ} {t : ZMod n} {c : ℕ} (hc : c < n) (h : (c : ZMod n) = t) :
    t.val = c := by
  rw [← h, ZMod.val_natCast_of_lt hc]

theorem val_add_one' {n : ℕ} [NeZero n] (t : ZMod n) :
    (t + 1).val = if t.val + 1 < n then t.val + 1 else 0 := by
  have hl := ZMod.val_lt t
  split_ifs with h
  · apply val_eq_of_cast h
    push_cast
    rw [ZMod.natCast_zmod_val]
  · have : t.val + 1 = n := by omega
    have h2 : t + 1 = ((n : ℕ) : ZMod n) := by
      have : ((t.val + 1 : ℕ) : ZMod n) = ((n : ℕ) : ZMod n) := by rw [this]
      rw [← this]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2, ZMod.natCast_self, ZMod.val_zero]

theorem val_neg' {n : ℕ} [NeZero n] (t : ZMod n) :
    (-t).val = if t.val = 0 then 0 else n - t.val := by
  rw [ZMod.neg_val]
  by_cases h : t = 0
  · simp [h]
  · have : t.val ≠ 0 := fun h' => h ((ZMod.val_eq_zero t).mp h')
    simp [h, this]

theorem val_neg_sub_one {n : ℕ} [NeZero n] (t : ZMod n) :
    (-t - 1).val = n - 1 - t.val := by
  have hl := ZMod.val_lt t
  apply val_eq_of_cast (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp
  ring

end YMFlow.M1.SiteRP
