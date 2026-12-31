module

public import YMFlow.M1.Proofs.Cubes.Links
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# Cubes: the depth of a point in its cube

`dep1 v` is the distance of the coordinate value `v` to the nearest end of its interval (`0` for the
remaining points). If every coordinate of `x` has depth larger than `D`, every point within distance
`D` of `x`, and its neighbours in the positive directions, lie in the cube of `x`. Hence a set `X` of
links which is not internal to one cube has, at each of its links `e`, a coordinate of `e.1` of depth
at most `diam X` (proof of Statement 5.8, Step 1).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {L : ℕ+}

/-- The depth of the coordinate value `v` in its interval. -/
def dep1 (M R v : ℕ) : ℕ := if v < M * R then min (v % R) (R - 1 - v % R) else 0

theorem cabs_eq (z : Torus L) : CoordAbs.cabs z = min z.val ((L : ℕ) - z.val) :=
  ZMod.valMinAbs_natAbs_eq_min z

/-- One coordinate: a value within distance less than the depth stays strictly inside the interval. -/
theorem inside_of_near (R : ℕ) {a v w : ℕ} (hv : a ≤ v) (hvR : v < a + R) (haR : a + R ≤ (L : ℕ))
    (hw : w < (L : ℕ))
    (hd : CoordAbs.cabs (((v : ℕ) : Torus L) - ((w : ℕ) : Torus L)) < min (v - a) (a + R - 1 - v)) :
    a < w ∧ w + 1 < a + R := by
  have hvL : v < (L : ℕ) := by omega
  have e : (((v : ℕ) : Torus L) - ((w : ℕ) : Torus L)) = ((v : ℕ) : Torus L) - ((w : ℕ) : Torus L) := rfl
  rw [cabs_eq, Lib.Resolvent.val_cast_sub _ _ hvL, ZMod.val_cast_of_lt hw] at hd
  split_ifs at hd <;> omega

/-- The cube of a point all of whose coordinates have positive depth. -/
def cubeOf (R : ℕ) (hR : 0 < R) (x : Pt (Torus L))
    (hx : ∀ γ, 0 < dep1 (cubeCount (L : ℕ) R) R (x γ).val) : CubeIdx (L : ℕ) R :=
  fun γ => ⟨(x γ).val / R, by
    have h := hx γ
    unfold dep1 at h
    split_ifs at h with h1
    · exact (Nat.div_lt_iff_lt_mul hR).2 h1
    · omega⟩

/-- If every coordinate of `x` has depth larger than `pdist x y`, then `y` and `y + e_α` lie in the cube
of `x`. -/
theorem near_in_cube {R : ℕ} (hR : 0 < R) (x y : Pt (Torus L))
    (hx0 : ∀ γ, 0 < dep1 (cubeCount (L : ℕ) R) R (x γ).val)
    (hx : ∀ γ, pdist x y < dep1 (cubeCount (L : ℕ) R) R (x γ).val) :
    InCubeK R (cubeOf R hR x hx0) y ∧ ∀ α, InCubeK R (cubeOf R hR x hx0) (y + unit α) := by
  have key : ∀ γ, ((cubeOf R hR x hx0 γ : ℕ) * R < (y γ).val) ∧
      (y γ).val + 1 < (cubeOf R hR x hx0 γ : ℕ) * R + R := by
    intro γ
    have h := hx γ
    have hc := Lib.LatticeSym.cabs_le_pdist_Tail x y γ
    have hk := Lib.Resolvent.succ_mul_le (cubeOf R hR x hx0 γ)
    simp only [cubeOf] at hk ⊢
    unfold dep1 at h
    split_ifs at h with h1
    · have hdm := Nat.div_add_mod (x γ).val R
      have hmod := Nat.mod_lt (x γ).val hR
      have hv : (x γ).val = (x γ).val / R * R + (x γ).val % R := by rw [mul_comm]; omega
      rw [Nat.succ_mul] at hk
      have h2 := inside_of_near (L := L) R (a := (x γ).val / R * R) (v := (x γ).val) (w := (y γ).val)
        (by omega) (by omega) hk (ZMod.val_lt _)
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h2
      exact h2 (by omega)
    · omega
  refine ⟨fun γ => ⟨(key γ).1.le, by have := (key γ).2; omega⟩, fun α γ => ?_⟩
  have hk := key γ
  have hk' := Lib.Resolvent.succ_mul_le (cubeOf R hR x hx0 γ)
  rw [Nat.succ_mul] at hk'
  by_cases h : γ = α
  · subst h
    rw [add_unit_apply_self, val_add_one' _ (by omega), if_pos (by omega)]
    exact ⟨by omega, by omega⟩
  · rw [add_unit_apply_ne _ h]
    exact ⟨hk.1.le, by omega⟩

/-- A set of links which is not internal to one cube has, at each of its links, a coordinate of depth
at most its diameter. -/
theorem exists_dep_le {R : ℕ} (hR : 0 < R) (X : Finset (Link (Torus L)))
    (hbad : ¬ ∃ k : CubeIdx (L : ℕ) R, ∀ e ∈ X, InternalK R k e) {e : Link (Torus L)} (he : e ∈ X) :
    ∃ γ, dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val ≤ sdiam X := by
  by_contra h
  push Not at h
  have hx0 : ∀ γ, 0 < dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val :=
    fun γ => lt_of_le_of_lt (Nat.zero_le _) (h γ)
  apply hbad
  refine ⟨cubeOf R hR e.1 hx0, fun e' he' => ?_⟩
  have hd : ∀ γ, pdist e.1 e'.1 < dep1 (cubeCount (L : ℕ) R) R (e.1 γ).val :=
    fun γ => lt_of_le_of_lt (Lib.Misc.ldist_le_sdiam he he') (h γ)
  obtain ⟨hk1, hk2⟩ := near_in_cube hR e.1 e'.1 hx0 hd
  exact ⟨hk1, hk2 e'.2⟩

end YMFlow.M1.Cubes
