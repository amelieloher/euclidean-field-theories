import Native

/-!
Uniform Cartan backgrounds at any allowed period, including all signed
channels and all paths on the covering lattice.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Lattice Wilson RG
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {m : Side} {u : G.El}

structure Uniform (V : Config G m) (q : PlaqAxes) (u : G.El) : Prop where
  faces (x : Site m) (i : PlaqAxes) : faceValue V (x,i) = if i=q then u else 1
  abelian (e) : Commute (V e) u

/-- A periodic shear with constant face holonomy when u^m = 1. -/
def shear (m : Side) (a b : Axis) (u : G.El) : Config G m :=
  fun e => if e.2=b then u ^ (e.1 a).val else 1

abbrev field (m : Side) (u : G.El) := shear (G:=G) m 1 2 u

private lemma power_mod (hu : u^m.val=1) (n : ℕ) :
    u^(n % m.val) = u^n := by
  calc
    _ = u^(n % m.val + m.val * (n/m.val)) := by rw [pow_add,pow_mul,hu,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private lemma shift (hu : u^m.val=1) (x : Per m) :
    u^(x+1).val = u^x.val*u := by
  rw [ZMod.val_add, power_mod hu, pow_add]
  have h : u^(1:Per m).val = u := by
    simpa using (show u^((↑(1:ℕ) : ZMod m.val).val) = u from by
      rw [ZMod.val_natCast, power_mod hu,pow_one])
  rw [h]

private lemma backwards (hu : u^m.val=1) (x : Per m) :
    u^(-x).val = u⁻¹^x.val := by
  rw [inv_pow]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, ← power_mod hu, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, pow_zero]

private lemma face_formula (V : Config G m) (x : Site m) (i : PlaqAxes) :
    faceValue V (x,i) =
      V (x,i.val.1) * (V (x+step i.val.1,i.val.2) *
        ((V (x+step i.val.2,i.val.1))⁻¹ * (V (x,i.val.2))⁻¹)) := by
  simp only [faceValue,square,travel,Step.pos_read,Step.neg_read,Step.vec_pos,
    Step.vec_neg,mul_one]
  rw [show x+step i.val.1+step i.val.2-step i.val.1 = x+step i.val.2 by abel,
      show x+step i.val.1+step i.val.2+ -step i.val.1-step i.val.2 = x by abel]

private lemma shear_uniform (hu : u^m.val=1) (a b : Axis) (hab : a ≠ b) :
    Uniform (G:=G) (shear m a b u) (PlaqAxes.ordered a b hab)
      (if a < b then u else u⁻¹) := by
  constructor
  · intro x i
    obtain ⟨⟨j,k⟩,hj⟩ := i
    change j < k at hj
    rw [face_formula]
    simp only [shear, Pi.add_apply, step_apply, show ∀ z z' : PlaqAxes, z=z' ↔ z.val=z'.val from fun _ _ => Subtype.ext_iff, PlaqAxes.ordered, Prod.mk.injEq]
    by_cases bj : j=b
    · subst j
      by_cases ka : k=a
      · subst k
        simp [hj.not_gt, hj.le, hj.ne', shift hu, ← mul_assoc, ((Commute.refl u).pow_left _).inv_right.mul_inv_cancel]
      rcases lt_or_gt_of_ne hab with h|h <;>
        simp [h.le,h.ne',ka,Ne.symm ka,hj.ne']
    by_cases bk : k=b
    · subst k
      by_cases ja : j=a
      · subst j
        simp [hj, hj.le, hj.ne,shift hu, ((Commute.refl u).pow_left _).mul_inv_cancel]
      rcases lt_or_gt_of_ne hab with h|h <;>
        simp [h.le,h.ne,ja,Ne.symm ja,hj.ne]
    rcases lt_or_gt_of_ne hab with h|h <;> simp [h.le,bj,bk]
  · intro e
    unfold shear
    have hc := (Commute.refl u).pow_left (e.1 a).val
    split <;> split
    · exact hc
    · exact hc.inv_right
    · exact Commute.one_left _
    · exact Commute.one_left _

private def flip {K : Type*} [Group K] (t : Bool) (v : K) := if t then v⁻¹ else v

private lemma flipped (s : Signed) (hu : u^m.val=1) (a b : Axis)
    (ha : s.perm a = 1) (hb : s.perm b = 2) :
    pull s 0 (field (G:=G) m u) = shear m a b (flip (s.flip b) (flip (s.flip a) u)) := by
  have hp (x : Site m) : s.act x 1 = if s.flip a then -x a else x a := by
    simpa only [ha] using s.act_at x a
  have fie (i : Axis) : s.perm i = 2 ↔ i = b := by rw [← hb, s.perm.injective.eq_iff]
  funext e
  obtain ⟨x,i⟩ := e
  simp only [pull, posDir, Step.rotate, Step.read, Step.used, affine, add_zero, Bool.false_xor]
  by_cases h : i=b
  · subst i
    cases t : s.flip b <;> cases v : s.flip a <;>
      simp [v,field,shear,hb,hp,backwards hu,flip]
  cases t : s.flip i <;> simp [field,shear,h,fie]

theorem channels (hu : u^m.val=1) (s : Signed) :
    ∃ (q : PlaqAxes) (v : G.El), (v=u ∨ v=u⁻¹) ∧
      Uniform (pull s 0 (field (G:=G) m u)) q v ∧
      Uniform (pull s 0 (field (G:=G) m u⁻¹)) q v⁻¹ := by
  obtain ⟨a,ha⟩ := s.perm.surjective 1
  obtain ⟨b,hb⟩ := s.perm.surjective 2
  have hab : a ≠ b := fun h => (by decide : (1:Axis) ≠ 2) (ha.symm.trans ((congrArg s.perm h).trans hb))
  have hi : u⁻¹^m.val = 1 := by rw [inv_pow,hu,inv_one]
  rw [flipped s hu a b ha hb,flipped s hi a b ha hb]
  let w := flip (s.flip b) (flip (s.flip a) u)
  have hw : w=u ∨ w=u⁻¹ := by
    unfold w
    cases s.flip b <;> cases s.flip a <;> simp [flip]
  have hw' : w^m.val=1 := hw.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hi)
  have hinv : flip (s.flip b) (flip (s.flip a) u⁻¹) = w⁻¹ := by
    unfold w
    cases s.flip b <;> cases s.flip a <;> simp [flip]
  rw [hinv]
  refine ⟨_,_,?_,shear_uniform hw' a b hab,?_⟩
  · split
    · exact hw
    · rcases hw with h | h <;> simp [h]
  · have hh : w⁻¹^m.val=1 := by rw [inv_pow,hw',inv_one]
    simpa only [apply_ite Inv.inv] using (shear_uniform (G:=G) hh a b hab)


namespace Uniform

variable {V : Config G m} {q : PlaqAxes} (h : Uniform V q u)

include h
lemma chord (z : Face (Per m)) : G.chord (faceValue V z) ≤ G.chord u := by
  obtain ⟨x,i⟩ := z
  rw [h.faces]
  split
  · exact le_rfl
  · rw [Gauge.chord_one]; exact G.chord_nonneg u

theorem flagless {t : ℝ} (ht : G.chord u ≤ t) : flags t V = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨i,_,hi⟩ := (flags_spec t V x).mp hx
  exact hi.not_ge ((h.chord i).trans ht)

private lemma commutes (x : Site m) (w : Walk) : Commute (travel V x w) u := by
  induction w generalizing x with
  | nil => exact Commute.one_left _
  | cons d w ih =>
    rw [travel]
    apply Commute.mul_left _ (ih _)
    unfold Step.read
    split
    · exact (h.abelian _).inv_left
    · exact h.abelian _

theorem slot (x : Site m) (a : Slot) :
    a.atSite V x = if a.plaq=q then G.curvature u else 0 := by
  have ha : faceValue (expandAt x V) (a.offset,a.plaq) =
      if a.plaq=q then u else 1 := by
    simp only [faceValue,travel_at]
    exact h.faces _ _
  rw [Slot.atSite,Slot.eval,ha,travel_at]
  split
  · rw [← G.curvature_conjugate,(h.commutes _ _).mul_inv_cancel]
  · rw [Gauge.curvature_unit,map_zero]

end Uniform

#print axioms channels
#print axioms Uniform.slot

end YM.HS.Flux
