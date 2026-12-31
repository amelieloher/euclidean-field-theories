module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Graphs.RAA1

/-!
# x.graphs, stage 4a: local matrices over `ℝ[t]/t³` as a category

The matrices of the class `LL` of `YMFlow.Lib.Ward` (polynomial growth in one label, decay faster than every power in
the other) are closed under products, and the product is associative. They are the morphisms of a preadditive category
whose objects are the weighted label types; `f ≫ g` is the matrix product `fg`, and `f.tr` the transpose.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow YMFlow.Lib.Ward CategoryTheory
open scoped Classical

/-- The labels with the weight `w`. -/
abbrev WTy.of {ι : Type} (w : ι → ℝ) (hw : IsWt w) : WTy := ⟨ι, w, hw.one_le, hw.summ⟩

theorem id_m (A : WTy) : (𝟙 A : A ⟶ A).m = I3 := rfl


theorem tr'_add {A B : WTy} (f g : A ⟶ B) : tr' (f + g) = tr' f + tr' g := rfl

theorem tr'_sub {A B : WTy} (f g : A ⟶ B) : tr' (f - g) = tr' f - tr' g :=
  hom_ext (by rw [sub_m]; unfold tr'; simp only [sub_m]; rfl)

theorem tr'_id (A : WTy) : tr' (𝟙 A) = 𝟙 A := hom_ext tp_I3

theorem tr'_zero {A B : WTy} : tr' (0 : A ⟶ B) = 0 := rfl

end YMFlow.M3.Proofs.Graphs
