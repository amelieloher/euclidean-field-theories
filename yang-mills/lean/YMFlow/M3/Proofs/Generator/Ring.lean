module

public import YMFlow.Lib.Ward.Ward03
public import Mathlib.Algebra.Module.Basic

/-!
# l.generator, helper: the ring of the local matrices with a square-zero part of matrices of polynomial growth

For a weight `w` on the labels the local matrices (`LL`) form a ring and the matrices of polynomial growth (`GG`) a
bimodule over it. `Om w` is the ring of the pairs `(l, g)` with `(l, g)(l', g') = (ll', lg' + gl')`: an identity
in which every product has at most one factor of polynomial growth can be proved by the ring axioms.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward

variable {α : Type} {w : α → ℝ}

theorem sm_ll (hw : IsWt w) {A B : α → α → T3} (hA : LL w w A) (hB : GG w w B) (a c : α) :
    Sm fun b => A a b * B b c := sm_vd_vg hw (hA.row hw a) (hB.col hw c)

theorem sm_gl (hw : IsWt w) {A B : α → α → T3} (hA : GG w w A) (hB : LL w w B) (a c : α) :
    Sm fun b => A a b * B b c := sm_vg_vd hw (hA.row hw a) (hB.col hw c)

theorem gg_zero : GG w w (fun _ _ => (0 : T3)) := ⟨0, 0, le_rfl, fun a b => by simp [n3_zero]⟩

theorem ll_zero (hw : IsWt w) : LL w w (fun _ _ => (0 : T3)) := (DD.zero).ll hw hw

theorem ll_one [DecidableEq α] (hw : IsWt w) : LL w w (I3 : α → α → T3) := by
  have key : GD w w (I3 : α → α → T3) := fun K => by
    refine ⟨K, 1, zero_le_one, fun a b => ?_⟩
    have h1 := (hw.pow_pos a K).le
    by_cases h : a = b
    · subst h
      rw [I3, if_pos rfl]
      have : n3 (1 : T3) = 1 := by simp [n3]
      rw [this]
    · rw [I3, if_neg h, n3_zero, zero_mul, one_mul]; exact h1
  refine ⟨key, ?_⟩
  have : (fun b a : α => (I3 a b : T3)) = I3 := by
    funext b a; simp only [I3, eq_comm]
  rw [this]; exact key

/-- A local matrix and a matrix of polynomial growth. -/
structure Om (w : α → ℝ) where
  l : α → α → T3
  g : α → α → T3
  hl : LL w w l
  hg : GG w w g

theorem Om.ext' {x y : Om w} (h1 : x.l = y.l) (h2 : x.g = y.g) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

variable [hw : Fact (IsWt w)]

instance : Add (Om w) :=
  ⟨fun x y => ⟨fun a b => x.l a b + y.l a b, fun a b => x.g a b + y.g a b, x.hl.add hw.1 hw.1 y.hl,
    x.hg.add hw.1 hw.1 y.hg⟩⟩

instance : Neg (Om w) :=
  ⟨fun x => ⟨fun a b => (-1 : ℝ) • x.l a b, fun a b => (-1 : ℝ) • x.g a b, x.hl.smul _, x.hg.smul _⟩⟩

instance : Zero (Om w) := ⟨⟨fun _ _ => 0, fun _ _ => 0, ll_zero hw.1, gg_zero⟩⟩

instance : Mul (Om w) :=
  ⟨fun x y => ⟨mm x.l y.l, fun a b => mm x.l y.g a b + mm x.g y.l a b, x.hl.mm_ll hw.1 hw.1 hw.1 y.hl,
    (x.hl.mm_gg hw.1 hw.1 hw.1 y.hg).add hw.1 hw.1 (x.hg.mm_ll hw.1 hw.1 hw.1 y.hl)⟩⟩

instance [DecidableEq α] : One (Om w) := ⟨⟨I3, fun _ _ => 0, ll_one hw.1, gg_zero⟩⟩

theorem Om.add_l (x y : Om w) (a b : α) : (x + y).l a b = x.l a b + y.l a b := rfl
theorem Om.add_g (x y : Om w) (a b : α) : (x + y).g a b = x.g a b + y.g a b := rfl
omit hw in
theorem Om.neg_l (x : Om w) (a b : α) : (-x).l a b = (-1 : ℝ) • x.l a b := rfl
omit hw in
theorem Om.neg_g (x : Om w) (a b : α) : (-x).g a b = (-1 : ℝ) • x.g a b := rfl
theorem Om.mul_l (x y : Om w) : (x * y).l = mm x.l y.l := rfl
theorem Om.mul_g (x y : Om w) : (x * y).g = fun a b => mm x.l y.g a b + mm x.g y.l a b := rfl

omit hw in
theorem mm_zr (A : α → α → T3) : mm A (fun _ _ : α => (0 : T3)) = fun _ _ => 0 := by
  funext a b; simp [mm]

omit hw in
theorem mm_zl (A : α → α → T3) : mm (fun _ _ : α => (0 : T3)) A = fun _ _ => 0 := by
  funext a b; simp [mm]

theorem Om.mul_assoc' (x y z : Om w) : x * y * z = x * (y * z) := by
  have h := hw.1
  refine Om.ext' (assoc_dlg h h h h x.hl y.hl (z.hl.gg h h)) ?_
  show (fun a b => mm (mm x.l y.l) z.g a b + mm (fun a b => mm x.l y.g a b + mm x.g y.l a b) z.l a b) =
    fun a b => mm x.l (fun a b => mm y.l z.g a b + mm y.g z.l a b) a b + mm x.g (mm y.l z.l) a b
  rw [mm_add_left (sm_gl h (x.hl.mm_gg h h h y.hg) z.hl) (sm_gl h (x.hg.mm_ll h h h y.hl) z.hl),
    mm_add_right (sm_ll h x.hl (y.hl.mm_gg h h h z.hg)) (sm_ll h x.hl (y.hg.mm_ll h h h z.hl)),
    assoc_dlg h h h h x.hl y.hl z.hg, assoc_dgd h h h h x.hl y.hg z.hl, assoc_gld h h h h x.hg y.hl z.hl]
  funext a b; exact (add_assoc _ _ _).symm

theorem Om.mul_add' (x y z : Om w) : x * (y + z) = x * y + x * z := by
  have h := hw.1
  refine Om.ext' (mm_add_right (sm_ll h x.hl (y.hl.gg h h)) (sm_ll h x.hl (z.hl.gg h h))) ?_
  show (fun a b => mm x.l (fun a b => y.g a b + z.g a b) a b + mm x.g (fun a b => y.l a b + z.l a b) a b) =
    fun a b => (mm x.l y.g a b + mm x.g y.l a b) + (mm x.l z.g a b + mm x.g z.l a b)
  rw [mm_add_right (sm_ll h x.hl y.hg) (sm_ll h x.hl z.hg), mm_add_right (sm_gl h x.hg y.hl) (sm_gl h x.hg z.hl)]
  funext a b; exact add_add_add_comm _ _ _ _

theorem Om.add_mul' (x y z : Om w) : (x + y) * z = x * z + y * z := by
  have h := hw.1
  refine Om.ext' (mm_add_left (sm_ll h x.hl (z.hl.gg h h)) (sm_ll h y.hl (z.hl.gg h h))) ?_
  show (fun a b => mm (fun a b => x.l a b + y.l a b) z.g a b + mm (fun a b => x.g a b + y.g a b) z.l a b) =
    fun a b => (mm x.l z.g a b + mm x.g z.l a b) + (mm y.l z.g a b + mm y.g z.l a b)
  rw [mm_add_left (sm_ll h x.hl z.hg) (sm_ll h y.hl z.hg), mm_add_left (sm_gl h x.hg z.hl) (sm_gl h y.hg z.hl)]
  funext a b; exact add_add_add_comm _ _ _ _

instance : AddCommGroup (Om w) where
  add_assoc x y z := Om.ext' (by funext a b; exact add_assoc _ _ _) (by funext a b; exact add_assoc _ _ _)
  zero_add x := Om.ext' (by funext a b; exact zero_add _) (by funext a b; exact zero_add _)
  add_zero x := Om.ext' (by funext a b; exact add_zero _) (by funext a b; exact add_zero _)
  add_comm x y := Om.ext' (by funext a b; exact add_comm _ _) (by funext a b; exact add_comm _ _)
  neg_add_cancel x := Om.ext'
    (by funext a b; show (-1 : ℝ) • x.l a b + x.l a b = 0; rw [neg_one_smul, neg_add_cancel])
    (by funext a b; show (-1 : ℝ) • x.g a b + x.g a b = 0; rw [neg_one_smul, neg_add_cancel])
  nsmul := nsmulRec
  zsmul := zsmulRec

instance [DecidableEq α] : Ring (Om w) where
  mul_assoc := Om.mul_assoc'
  left_distrib := Om.mul_add'
  right_distrib := Om.add_mul'
  zero_mul x := Om.ext' (mm_zl x.l) (by
    show (fun a b => mm (fun _ _ => (0 : T3)) x.g a b + mm (fun _ _ => (0 : T3)) x.l a b) = fun _ _ => 0
    rw [mm_zl, mm_zl]; funext a b; exact add_zero 0)
  mul_zero x := Om.ext' (mm_zr x.l) (by
    show (fun a b => mm x.l (fun _ _ => 0) a b + mm x.g (fun _ _ => 0) a b) = fun _ _ => 0
    rw [mm_zr, mm_zr]; funext a b; exact add_zero 0)
  one_mul x := Om.ext' (mm_one_left x.l) (by
    show (fun a b => mm I3 x.g a b + mm (fun _ _ => (0 : T3)) x.l a b) = x.g
    rw [mm_one_left, mm_zl]; funext a b; exact add_zero _)
  mul_one x := Om.ext' (mm_one_right x.l) (by
    show (fun a b => mm x.l (fun _ _ => 0) a b + mm x.g I3 a b) = x.g
    rw [mm_one_right, mm_zr]; funext a b; exact zero_add _)
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel

end YMFlow.M3.Proofs.Generator
