module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.S11
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Taylor.Taylor27

/-!
# YMFlow.Lib.OneStep.OneStep07

Library subject `OneStep`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.PertStep.Change`
- `YMFlow.M2.Proofs.CriticalField.Wsum`
- `YMFlow.M2.Proofs.PertStep.Lin`
- `YMFlow.M2.Proofs.PertStep.Step`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_sm_zero {l : ℕ} (es : Fin l → Link ℤ) :
    Summable fun t => ‖sm (0 : Fam N) l es t‖ := by
  refine (summable_zero : Summable fun _ : Pt ℤ × Finset (Link ℤ) => (0 : ℝ)).congr fun t => ?_
  rw [sm_zero es t]
  exact (norm_zero (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)).symm

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ} {ε : ℝ}

/-- `D¹W(1) = 0` (M1 DerivNorm (2)). -/
theorem coverForm_one (hD : DerivNorm.Stmt N) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj)
    (hl : 1 ≤ 1) : coverForm W.a 1 hl = 0 :=
  (hD.2 W.a W.dep (YMFlow.Lib.Taylor.isCk_one W) W.gauge).1

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open scoped Topology ENNReal
open Filter Set
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem rB_sum (S : Finset (Link ℤ)) (p : Pt ℤ) {ι : Type} (s : Finset ι) (B : ι → Field ℤ (Lie N)) :
    YMFlow.Lib.Taylor.rB S p (∑ i ∈ s, B i) = ∑ i ∈ s, YMFlow.Lib.Taylor.rB S p (B i) := by
  funext l
  simp [YMFlow.Lib.Taylor.rB, Finset.sum_apply]

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem sm_add {l : ℕ} {a b : Fam N} (ha : GoodFam l a) (hb : GoodFam l b) (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) : sm (a + b) l es t = sm a l es t + sm b l es t :=
  derivForm_add _ _ _ l es (isCk_translate t.1 (ha.1 t.2) (ha.2 t.2) 1)
    (isCk_translate t.1 (hb.1 t.2) (hb.2 t.2) 1)

theorem sm_smul {l : ℕ} (r : ℝ) {a : Fam N} (ha : GoodFam l a) (es : Fin l → Link ℤ)
    (t : Pt ℤ × Finset (Link ℤ)) : sm (r • a) l es t = r • sm a l es t :=
  derivForm_smul r _ _ l es (isCk_translate t.1 (ha.1 t.2) (ha.2 t.2) 1)

theorem summable_sm_add {l : ℕ} {a b : Fam N} (ha : GoodFam l a) (hb : GoodFam l b)
    (es : Fin l → Link ℤ) (ha' : Summable fun t => ‖sm a l es t‖)
    (hb' : Summable fun t => ‖sm b l es t‖) : Summable fun t => ‖sm (a + b) l es t‖ := by
  refine Summable.of_nonneg_of_le (fun t => norm_nonneg (sm (a + b) l es t)) (fun t => ?_)
    (ha'.add hb')
  rw [sm_add ha hb es t]
  exact norm_add_le (sm a l es t) (sm b l es t)

theorem summable_sm_smul {l : ℕ} (r : ℝ) {a : Fam N} (ha : GoodFam l a) (es : Fin l → Link ℤ)
    (ha' : Summable fun t => ‖sm a l es t‖) : Summable fun t => ‖sm (r • a) l es t‖ := by
  refine Summable.of_nonneg_of_le (fun t => norm_nonneg (sm (r • a) l es t)) (fun t => ?_)
    (ha'.mul_left ‖r‖)
  rw [sm_smul r ha es t]
  exact norm_smul_le r (sm a l es t)

/-- The families which are functions of their sets, of class `C^l`, with an absolutely convergent cover
sum at the order `l`. -/
def coverSub (N l : ℕ) : Submodule ℝ (Fam N) where
  carrier := {a | GoodFam l a ∧ ∀ es, Summable fun t => ‖sm a l es t‖}
  add_mem' ha hb := ⟨goodFam_add ha.1 hb.1, fun es => summable_sm_add ha.1 hb.1 es (ha.2 es) (hb.2 es)⟩
  zero_mem' := ⟨⟨fun _ _ _ _ => rfl, fun _ _ => contDiffAt_const⟩, fun es => summable_sm_zero es⟩
  smul_mem' r _ ha := ⟨goodFam_smul r ha.1, fun es => summable_sm_smul r ha.1 es (ha.2 es)⟩

theorem mem_coverSub_iff {l : ℕ} {a : Fam N} :
    a ∈ coverSub N l ↔ GoodFam l a ∧ ∀ es, Summable fun t => ‖sm a l es t‖ := Iff.rfl

theorem tsum_sm_add {l : ℕ} {a b : Fam N} (ha : a ∈ coverSub N l) (hb : b ∈ coverSub N l)
    (es : Fin l → Link ℤ) : ∑' t, sm (a + b) l es t = ∑' t, sm a l es t + ∑' t, sm b l es t := by
  have h1 : Summable fun t => sm a l es t :=
    Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
      (f := fun t => sm a l es t) ((mem_coverSub_iff.1 ha).2 es)
  have h2 : Summable fun t => sm b l es t :=
    Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
      (f := fun t => sm b l es t) ((mem_coverSub_iff.1 hb).2 es)
  rw [tsum_congr fun t => sm_add (mem_coverSub_iff.1 ha).1 (mem_coverSub_iff.1 hb).1 es t]
  exact h1.tsum_add h2

theorem tsum_sm_smul {l : ℕ} (r : ℝ) {a : Fam N} (ha : a ∈ coverSub N l) (es : Fin l → Link ℤ) :
    ∑' t, sm (r • a) l es t = r • ∑' t, sm a l es t := by
  rw [tsum_congr fun t => sm_smul r (mem_coverSub_iff.1 ha).1 es t, tsum_const_smul'']

/-- `coverForm · l` on `coverSub N l`. -/
def coverLin (N l : ℕ) (hl : 1 ≤ l) : coverSub N l →ₗ[ℝ] Form N l where
  toFun a := coverForm a.1 l hl
  map_add' a b := funext fun es => by
    rw [Pi.add_apply, coverForm_eq, coverForm_eq, coverForm_eq]
    exact tsum_sm_add a.2 b.2 es
  map_smul' r a := funext fun es => by
    rw [Pi.smul_apply, RingHom.id_apply, coverForm_eq, coverForm_eq]
    exact tsum_sm_smul r a.2 es

theorem coverForm_add {l : ℕ} (hl : 1 ≤ l) {a b : Fam N} (ha : a ∈ coverSub N l)
    (hb : b ∈ coverSub N l) : coverForm (a + b) l hl = coverForm a l hl + coverForm b l hl :=
  (coverLin N l hl).map_add ⟨a, ha⟩ ⟨b, hb⟩

theorem mem_coverSub (W : LocalTerms N c Cj) {l : ℕ} (hl : 1 ≤ l) : W.a ∈ coverSub N l :=
  ⟨⟨W.dep, fun X U => (W.smooth X U).of_le (by exact_mod_cast le_top)⟩,
    fun es => summable_norm_sm W l (by omega) es⟩

theorem coverForm_sub {l : ℕ} (hl : 1 ≤ l) {a b : Fam N} (ha : a ∈ coverSub N l)
    (hb : b ∈ coverSub N l) : coverForm (a - b) l hl = coverForm a l hl - coverForm b l hl :=
  (coverLin N l hl).map_sub ⟨a, ha⟩ ⟨b, hb⟩

theorem coverForm_smul {l : ℕ} (hl : 1 ≤ l) (r : ℝ) {a : Fam N} (ha : a ∈ coverSub N l) :
    coverForm (r • a) l hl = r • coverForm a l hl :=
  (coverLin N l hl).map_smul r ⟨a, ha⟩

theorem coverForm_zero {l : ℕ} (hl : 1 ≤ l) : coverForm (0 : Fam N) l hl = 0 :=
  (coverLin N l hl).map_zero

end YMFlow.Lib.OneStep

namespace YMFlow.Lib.OneStep

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem actionForms_transInv {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (h l : ℕ) : (actionForms W h l).TransInv := by
  unfold actionForms
  split_ifs with hl hh
  · exact coverForm_transInv _ (W ⟨h, hh⟩).dep l hl
  all_goals exact fun _ _ => rfl

end YMFlow.Lib.OneStep
