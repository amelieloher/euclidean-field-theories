module

public import Phi44.Defs.S7.Torus
import Mathlib.Tactic.Ring

/-!
# Midpoint reflections of the even torus

The two halves and positive-bond labels for the FSS argument cited at paper line 4611.
-/

@[expose] public section

namespace Phi44.Proofs.GaussDom

abbrev Bond (n : ℕ) := TorusSite n × Fin 4

def Bond.head {n : ℕ} [NeZero n] (e : Bond n) : TorusSite n :=
  e.1 + unitSite e.2

variable {n : ℕ}

/-- Reflection through the seam between layers `q - 1` and `q`. -/
def midpointReflection [NeZero n] (_hn : Even n) (i : Fin 4) (q : ZMod n) (x : TorusSite n) : TorusSite n :=
  fun j => if j = i then q - 1 - (x j - q) else x j

/-- The half of the torus consisting of the first `n/2` layers starting at `q`. -/
def midpointLeft [NeZero n] (_hn : Even n) (i : Fin 4) (q : ZMod n) (x : TorusSite n) : Prop :=
  (x i - q).val < n / 2

instance [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) : DecidablePred (midpointLeft hn i q) :=
  fun x => inferInstanceAs (Decidable ((x i - q).val < n / 2))

theorem midpointReflection_involutive [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) :
    Function.Involutive (midpointReflection hn i q) := by
  intro x
  funext j
  by_cases h : j = i
  · simp only [midpointReflection, h, ite_true]
    ring
  · simp only [midpointReflection, h, ite_false]

private theorem val_reflect_neg_one [NeZero n] (z : ZMod n) :
    ((-1 : ZMod n) - z).val = n - 1 - z.val := by
  have hn := ZMod.val_lt z
  have hcast : ((n - 1 - z.val : ℕ) : ZMod n) = -1 - z := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one,
      ZMod.natCast_zmod_val, zero_sub]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

/-- An even side gives equal halves, interchanged by the reflection. -/
theorem midpointReflection_left_iff [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) (x : TorusSite n) :
    midpointLeft hn i q (midpointReflection hn i q x) ↔ ¬ midpointLeft hn i q x := by
  simp only [midpointLeft, midpointReflection, ite_true]
  rw [show q - 1 - (x i - q) - q = -1 - (x i - q) by ring, val_reflect_neg_one]
  have hx : (x i - q).val < n := ZMod.val_lt (x i - q)
  change n - 1 - (x i - q).val < n / 2 ↔ ¬ (x i - q).val < n / 2
  obtain ⟨m, hm⟩ := hn
  omega

private theorem midpointReflection_step [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n)
    (x : TorusSite n) (j : Fin 4) :
    midpointReflection hn i q (x + unitSite j) =
      if j = i then midpointReflection hn i q x - unitSite j
      else midpointReflection hn i q x + unitSite j := by
  funext k
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst j
    subst k
    simp only [midpointReflection, ite_true, Pi.add_apply, Pi.sub_apply, unitSite]
    ring
  · subst j
    simp [midpointReflection, hk, unitSite, Pi.add_apply, Pi.sub_apply]
  · subst k
    simp [midpointReflection, hj, Ne.symm hj, unitSite, Pi.add_apply]
  · simp only [midpointReflection, hj, hk, ite_false, Pi.add_apply]

private theorem torus_head_eq [NeZero n] (e : Bond n) :
    e.head = e.1 + unitSite e.2 := rfl

/-- Midpoint reflection on positive physical-bond labels, reversing the
orientation precisely for a bond parallel to the reflection axis. -/
private def midpointBondReflection [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) (e : Bond n) : Bond n :=
  (midpointReflection hn i q (if e.2 = i then e.head else e.1), e.2)

private theorem midpointBondReflection_head [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) (e : Bond n) :
    (midpointBondReflection hn i q e).head =
      midpointReflection hn i q (if e.2 = i then e.1 else e.head) := by
  rw [torus_head_eq]
  by_cases he : e.2 = i
  · change midpointReflection hn i q (if e.2 = i then e.head else e.1) +
      unitSite e.2 = _
    rw [ite_eq_left he, ite_eq_left he, torus_head_eq, midpointReflection_step, ite_eq_left he, sub_add_cancel]
  · change midpointReflection hn i q (if e.2 = i then e.head else e.1) +
      unitSite e.2 = _
    rw [ite_eq_right he, ite_eq_right he, torus_head_eq, midpointReflection_step, ite_eq_right he]

private theorem midpointBondReflection_involutive [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) :
    Function.Involutive (midpointBondReflection hn i q) := by
  intro e
  apply Prod.ext
  · by_cases he : e.2 = i
    · change midpointReflection hn i q (if e.2 = i then
        (midpointBondReflection hn i q e).head
        else (midpointBondReflection hn i q e).1) = e.1
      rw [ite_eq_left he, midpointBondReflection_head, ite_eq_left he, midpointReflection_involutive]
    · change midpointReflection hn i q (if e.2 = i then _
        else midpointReflection hn i q (if e.2 = i then _ else e.1)) = e.1
      rw [ite_eq_right he, ite_eq_right he, midpointReflection_involutive]
  · rfl

/-- Every crossing bond joins a site to its reflection. -/
theorem midpoint_crossing_endpoints [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) (e : Bond n)
    (he : ¬ (midpointLeft hn i q e.1 ↔ midpointLeft hn i q e.head)) :
    midpointReflection hn i q e.1 = e.head := by
  have hj : e.2 = i := by
    by_contra h
    apply he
    rw [torus_head_eq]
    simp [midpointLeft, unitSite, Pi.add_apply, Ne.symm h]
  let z : ZMod n := e.1 i - q
  have hx : z.val < n := ZMod.val_lt z
  have hn₂ : 1 < n := by
    obtain ⟨m, hm⟩ := hn
    have := NeZero.pos n
    omega
  have hnext : e.head i - q = z + 1 := by
    rw [torus_head_eq, hj]
    simp only [Pi.add_apply, unitSite, Pi.single_eq_same, z]
    ring
  have hval : (z + 1).val = (z.val + 1) % n := by
    rw [ZMod.val_add, ZMod.val_one'' (show n ≠ 1 by omega)]
  have he' : ¬ (z.val < n / 2 ↔ (z.val + 1) % n < n / 2) := by
    simpa only [midpointLeft, hnext, hval, z] using he
  have hz : z.val = n - 1 ∨ z.val + 1 = n / 2 := by
    by_cases hw : z.val + 1 < n
    · rw [Nat.mod_eq_of_lt hw] at he'
      omega
    · have hlast : z.val + 1 = n := by omega
      exact Or.inl (by omega)
  have hc : (-1 : ZMod n) - z = z + 1 := by
    apply (ZMod.val_injective n)
    rw [val_reflect_neg_one, hval]
    obtain ⟨m, hm⟩ := hn
    rcases hz with hz | hz
    · have hh : z.val + 1 = n := by omega
      rw [hh, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  funext j
  by_cases h : j = i
  · subst j
    simp only [midpointReflection, ite_true]
    calc
      _ = (-1 - z) + q := by dsimp only [z]; ring
      _ = e.head i := by rw [hc, ← hnext, sub_add_cancel]
  · rw [torus_head_eq, hj]
    simp [midpointReflection, unitSite, h, Pi.add_apply]

private theorem midpointBondReflection_left_iff [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) (e : Bond n) :
    (midpointLeft hn i q (midpointBondReflection hn i q e).1 ∧
      midpointLeft hn i q (midpointBondReflection hn i q e).head) ↔
      (¬ midpointLeft hn i q e.1 ∧ ¬ midpointLeft hn i q e.head) := by
  rw [midpointBondReflection_head]
  change (midpointLeft hn i q (midpointReflection hn i q (if e.2 = i then e.head else e.1)) ∧ _) ↔ _
  rw [midpointReflection_left_iff hn, midpointReflection_left_iff hn]
  by_cases he : e.2 = i
  · simp only [he, ite_true, and_comm]
  · simp only [he, ite_false]

/-- Each bond is classified by the two half memberships of its endpoints. -/
def midpointLeftBond [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) (e : Bond n) : Prop :=
  midpointLeft hn i q e.1 ∧ midpointLeft hn i q e.head

/-- The seam bonds of the midpoint reflection. -/
def midpointCrossingBond [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) (e : Bond n) : Prop :=
  ¬ (midpointLeft hn i q e.1 ↔ midpointLeft hn i q e.head)

instance [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) : DecidablePred (midpointLeftBond hn i q) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

instance [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) : DecidablePred (midpointCrossingBond hn i q) :=
  fun _ => inferInstanceAs (Decidable (¬ (_ ↔ _)))

/-- The endpoint of a crossing bond on the chosen half. -/
def midpointCrossingSite [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n)
    (e : {e : Bond n // midpointCrossingBond hn i q e}) : {x : TorusSite n // midpointLeft hn i q x} :=
  if h : midpointLeft hn i q e.val.1 then ⟨e.val.1, h⟩ else
    ⟨e.val.head, by
      by_contra h'
      exact e.property (iff_of_false h h')⟩

private theorem midpointCrossingSite_pair [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n)
    (e : {e : Bond n // midpointCrossingBond hn i q e}) :
    (e.val.1 = (midpointCrossingSite hn i q e).val ∧
      e.val.head = midpointReflection hn i q (midpointCrossingSite hn i q e).val) ∨
    (e.val.head = (midpointCrossingSite hn i q e).val ∧
      e.val.1 = midpointReflection hn i q (midpointCrossingSite hn i q e).val) := by
  have he := midpoint_crossing_endpoints hn i q e.val e.property
  by_cases h : midpointLeft hn i q e.val.1
  · left
    rw [midpointCrossingSite, dite_eq_left h]
    exact ⟨rfl, he.symm⟩
  · right
    rw [midpointCrossingSite, dite_eq_right h]
    exact ⟨rfl, (midpointReflection_involutive hn _ _ _).symm.trans
      (congrArg (midpointReflection hn i q) he)⟩

/-- The decomposition of the bond sum into the original half, its reflected
copy, and the crossing bonds. It applies to any symmetric endpoint function,
including a square of differences or the indicator of unequal endpoint shifts. -/
theorem midpoint_bond_sum [NeZero n] {A : Type*} [AddCommMonoid A] {X : Type*}
    (hn : Even n) (i : Fin 4) (q : ZMod n) (φ : TorusSite n → X)
    (F : X → X → A) (hs : ∀ a b, F a b = F b a) :
    (∑ e : Bond n, F (φ e.1) (φ e.head)) =
      (∑ e : {e : Bond n // midpointLeftBond hn i q e}, F (φ e.val.1) (φ e.val.head)) +
      (∑ e : {e : Bond n // midpointLeftBond hn i q e},
        F (φ (midpointReflection hn i q e.val.1)) (φ (midpointReflection hn i q e.val.head))) +
      ∑ e : {e : Bond n // midpointCrossingBond hn i q e},
        F (φ (midpointCrossingSite hn i q e).val)
          (φ (midpointReflection hn i q (midpointCrossingSite hn i q e).val)) := by
  classical
  let L := {e : Bond n | midpointLeftBond hn i q e}
  let R := {e : Bond n | ¬ midpointLeft hn i q e.1 ∧ ¬ midpointLeft hn i q e.head}
  let C := {e : Bond n | midpointCrossingBond hn i q e}
  let J (e : Bond n) := F (φ e.1) (φ e.head)
  let eR : L ≃ R :=
    { toFun := fun e => ⟨midpointBondReflection hn i q e.val,
        (midpointBondReflection_left_iff hn i q (midpointBondReflection hn i q e.val)).mp
          (by rw [midpointBondReflection_involutive hn i q e.val]; exact e.property)⟩
      invFun := fun e => ⟨midpointBondReflection hn i q e.val,
        (midpointBondReflection_left_iff hn i q _).mpr e.property⟩
      left_inv := fun _ => Subtype.ext (midpointBondReflection_involutive hn _ _ _)
      right_inv := fun _ => Subtype.ext (midpointBondReflection_involutive hn _ _ _) }
  have hR : (∑ e : R, J e.val) = ∑ e : L,
      F (φ (midpointReflection hn i q e.val.1)) (φ (midpointReflection hn i q e.val.head)) := by
    rw [← eR.sum_comp]
    apply Finset.sum_congr rfl
    intro e _
    change J (midpointBondReflection hn i q e.val) = _
    rw [show J (midpointBondReflection hn i q e.val) =
      F (φ (midpointReflection hn i q (if e.val.2 = i then e.val.head else e.val.1)))
        (φ (midpointBondReflection hn i q e.val).head) from rfl, midpointBondReflection_head]
    by_cases he : e.val.2 = i
    · simp only [he, ite_true]
      exact hs _ _
    · simp only [he, ite_false]
  have hC : (∑ e : C, J e.val) = ∑ e : {e : Bond n // midpointCrossingBond hn i q e},
      F (φ (midpointCrossingSite hn i q e).val)
        (φ (midpointReflection hn i q (midpointCrossingSite hn i q e).val)) := by
    apply Finset.sum_congr rfl
    intro e _
    change F (φ e.val.1) (φ e.val.head) = _
    rcases midpointCrossingSite_pair hn i q e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, hs]
  have hsplit : (∑ e, J e) = (∑ e : L, J e.val) + (∑ e : R, J e.val) + (∑ e : C, J e.val) := by
    have hsum (p : Set (Bond n)) [Fintype p] :
        (∑ e : p, J e.val) = ∑ e, if e ∈ p then J e else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun x => by simp) J).symm
    rw [hsum L, hsum R, hsum C, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₁ : midpointLeft hn i q e.1 <;> by_cases h₂ : midpointLeft hn i q e.head <;>
      simp [L, R, C, midpointLeftBond, midpointCrossingBond, h₁, h₂]
  exact hsplit.trans (by rw [hR, hC]; rfl)

/-- The bijection from the opposite half to the chosen half. -/
def midpointHalfEquiv [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) :
    {x : TorusSite n // ¬ midpointLeft hn i q x} ≃ {x : TorusSite n // midpointLeft hn i q x} where
  toFun x := ⟨midpointReflection hn i q x.val, (midpointReflection_left_iff hn i q _).mpr x.property⟩
  invFun x := ⟨midpointReflection hn i q x.val, fun hx =>
    (midpointReflection_left_iff hn i q _).mp hx x.property⟩
  left_inv _ := Subtype.ext (midpointReflection_involutive hn _ _ _)
  right_inv _ := Subtype.ext (midpointReflection_involutive hn _ _ _)

/-- The site sum splits over a half and its reflected image. -/
theorem midpoint_site_sum [NeZero n] {A : Type*} [AddCommMonoid A]
    (hn : Even n) (i : Fin 4) (q : ZMod n) (f : TorusSite n → A) :
    (∑ x, f x) = (∑ x : {x // midpointLeft hn i q x}, f x.val) +
      (∑ x : {x // midpointLeft hn i q x}, f (midpointReflection hn i q x.val)) := by
  let L : Finset (TorusSite n) := Finset.univ.filter (midpointLeft hn i q)
  let R : Finset (TorusSite n) := Finset.univ.filter (fun x => ¬ midpointLeft hn i q x)
  have hl : (∑ x ∈ L, f x) = ∑ x : {x // midpointLeft hn i q x}, f x.val :=
    Finset.sum_subtype L (fun x => by simp [L]) f
  have hr : (∑ x ∈ R, f x) = ∑ x : {x // ¬ midpointLeft hn i q x}, f x.val :=
    Finset.sum_subtype R (fun x => by simp [R]) f
  have he := (midpointHalfEquiv hn i q).symm.sum_comp (fun x => f x.val)
  have hh : (∑ x : {x // midpointLeft hn i q x}, f (midpointReflection hn i q x.val)) =
      ∑ x : {x // ¬ midpointLeft hn i q x}, f x.val := he
  rw [hh, ← hl, ← hr]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (midpointLeft hn i q) f).symm

/-- The seam after any chosen bond can be placed so that the bond crosses. -/
theorem bond_crosses_own_midpoint [NeZero n] (hn : Even n) (e : Bond n) :
    midpointCrossingBond hn e.2 (e.1 e.2 + 1) e := by
  have hn₂ : 1 < n := by
    obtain ⟨m, hm⟩ := hn
    have := NeZero.pos n
    omega
  have ht : e.1 e.2 - (e.1 e.2 + 1) = (-1 : ZMod n) := by ring
  have hh : e.head e.2 - (e.1 e.2 + 1) = 0 := by
    rw [torus_head_eq]
    simp [unitSite, Pi.add_apply]
  have hv : (-1 : ZMod n).val = n - 1 := by
    simpa only [sub_zero, ZMod.val_zero, Nat.sub_zero] using val_reflect_neg_one (0 : ZMod n)
  rw [midpointCrossingBond, midpointLeft, midpointLeft, ht, hh, hv, ZMod.val_zero]
  omega

end Phi44.Proofs.GaussDom
