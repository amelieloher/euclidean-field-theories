module

public import YMFlow.M3.Proofs.Retained.TrAlg
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Graphs.RAA1

/-!
# x.retained, stage C2: the ring of local kernels

The local kernels (`LL`) on a set of labels with a weight form a ring `LK w` with the product `mm`; the kernels which decay in both labels
(`DD`) are a two-sided ideal with the trace `tr` (`LK.trR`). Blocks: `LK.of` for kernels on a disjoint union of two sets of labels.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward

variable {Ω : Type} {w : Ω → ℝ}

/-- The local kernels. -/
def LK (w : Ω → ℝ) : Type := {A : Ω → Ω → T3 // LL w w A}

namespace LK

theorem ext {a b : LK w} (h : ∀ i j, a.1 i j = b.1 i j) : a = b := Subtype.ext (funext fun i => funext fun j => h i j)

theorem ll_zero : LL w w fun _ _ => 0 :=
  ⟨fun _ => ⟨0, 0, le_rfl, fun _ _ => by simp [n3_zero]⟩, fun _ => ⟨0, 0, le_rfl, fun _ _ => by simp [n3_zero]⟩⟩

theorem ll_neg {A : Ω → Ω → T3} (h : LL w w A) : LL w w fun a b => -A a b := Lib.Ward.LL.neg h

open Classical in
theorem ll_one (hw : IsWt w) : LL w w (I3 : Ω → Ω → T3) :=
  ⟨YMFlow.Lib.Graphs.gd_I3 hw, by have h := YMFlow.Lib.Graphs.gd_I3 hw; rwa [← YMFlow.Lib.Graphs.tp_I3] at h⟩

/-- The weights are fixed by an instance, so that the ring structure is found. -/
abbrev Wt (w : Ω → ℝ) : Prop := Fact ((∀ i, 1 ≤ w i) ∧ Summable fun i => (w i ^ 6)⁻¹)

theorem Wt.ok (h : Wt w) : IsWt w := ⟨h.out.1, h.out.2⟩

theorem wt_mk (h : IsWt w) : Wt w := ⟨⟨h.one_le, h.summ⟩⟩

variable [hw : Wt w]

instance : Add (LK w) := ⟨fun a b => ⟨fun i j => a.1 i j + b.1 i j, a.2.add hw.ok hw.ok b.2⟩⟩

omit hw in
instance : Zero (LK w) := ⟨⟨fun _ _ => 0, ll_zero⟩⟩

omit hw in
instance : Neg (LK w) := ⟨fun a => ⟨fun i j => -a.1 i j, ll_neg a.2⟩⟩

instance : AddCommGroup (LK w) where
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  add_comm _ _ := ext fun _ _ => add_comm _ _
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_val (a b : LK w) (i j : Ω) : (a + b).1 i j = a.1 i j + b.1 i j := rfl

omit hw in
theorem neg_val (a : LK w) (i j : Ω) : (-a).1 i j = -a.1 i j := rfl

theorem sm_row_col {A B : Ω → Ω → T3} (hA : LL w w A) (hB : LL w w B) (a c : Ω) : Sm fun b => A a b * B b c :=
  sm_vd_vg hw.ok (hA.row hw.ok a) ((hB.col hw.ok c).vg)

open Classical in
instance : Ring (LK w) where
  __ := (inferInstance : AddCommGroup (LK w))
  mul a b := ⟨mm a.1 b.1, a.2.mm_ll hw.ok hw.ok hw.ok b.2⟩
  one := ⟨I3, ll_one hw.ok⟩
  mul_assoc a b c := Subtype.ext (assoc_dlg hw.ok hw.ok hw.ok hw.ok a.2 b.2 (c.2.gg hw.ok hw.ok))
  one_mul a := Subtype.ext (mm_one_left a.1)
  mul_one a := Subtype.ext (mm_one_right a.1)
  left_distrib a b c := Subtype.ext (mm_add_right (fun i j => sm_row_col a.2 b.2 i j) fun i j => sm_row_col a.2 c.2 i j)
  right_distrib a b c := Subtype.ext (mm_add_left (fun i j => sm_row_col a.2 c.2 i j) fun i j => sm_row_col b.2 c.2 i j)
  zero_mul a := ext fun i j => by
    show ∑' k, (0 : T3) * a.1 k j = 0
    simp only [zero_mul, tsum_zero]
  mul_zero a := ext fun i j => by
    show ∑' k, a.1 i k * (0 : T3) = 0
    simp only [mul_zero, tsum_zero]

/-- **The trace on the decaying kernels.** -/
def trR (w : Ω → ℝ) [hw : Wt w] : TrR (LK w) T3 where
  st := { toFun := fun a => ⟨tp a.1, a.2.tp⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
  st_mul a b := Subtype.ext (tp_mm a.1 b.1)
  I := { carrier := {a | DD w w a.1}
         zero_mem' := DD.zero
         add_mem' := fun ha hb => DD.add hw.ok hw.ok ha hb
         neg_mem' := fun ha => DD.neg ha }
  mul_l a _ hb := a.2.mm_dd hw.ok hw.ok hw.ok hb
  mul_r _ b ha := DD.mm_ll hw.ok hw.ok hw.ok ha b.2
  st_mem _ ha := DD.tp ha
  tr a := tr a.1
  tr_add _ _ ha hb := tr_add (DD.sm_diag hw.ok ha) (DD.sm_diag hw.ok hb)
  tr_comm _ b ha := (tr_comm hw.ok hw.ok (b.2.gg hw.ok hw.ok) ha).symm
  tr_st _ _ := tr_tp _

end LK

end YMFlow.M3.Proofs.Retained
