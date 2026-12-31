module

public import SigmaModel.Defs.Spins
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fixed spins and draws for WeightSplit (L1485, L1505)

Product probability area and finite draw sums split under disjoint unions of sites.
-/

public section

namespace SigmaModel.ExpWeightSplit

open MeasureTheory

open Classical in
/-- The restrictions of the product area law to two disjoint finite coordinate sets. -/
theorem productUnif_union_map {ι : Type*} (n : ℕ) {S T : Finset ι} (h : Disjoint S T) :
    (productUnif (S ∪ T : Finset ι) n).map
      (fun q => ((fun x : S => q ⟨x.val, Finset.mem_union_left T x.property⟩),
        (fun y : T => q ⟨y.val, Finset.mem_union_right S y.property⟩))) =
      (productUnif S n).prod (productUnif T n) := by
  let e := Equiv.Finset.union S T h
  let F : (S ∪ T : Finset ι) → Type := fun _ => Sph n
  let _ : IsFiniteMeasure (sphUnif n) := by
    unfold sphUnif
    infer_instance
  let he := (measurePreserving_piCongrLeft (fun _ : (S ∪ T : Finset ι) => sphUnif n) e).symm
  let hp := measurePreserving_sumPiEquivProdPi (X := fun _ : S ⊕ T => Sph n)
    (fun _ => sphUnif n)
  have hmap := (hp.comp he).map_eq
  change (productUnif (S ∪ T : Finset ι) n).map
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : S ⊕ T => Sph n)) ∘
        (MeasurableEquiv.piCongrLeft F e).symm) = _ at hmap
  exact hmap

open Classical in
/-- Finite independent choices on a disjoint union can be summed as pairs of choices. -/
theorem sum_union_pi {ι A R : Type*} [Fintype A] [AddCommMonoid R]
    {S T : Finset ι} (h : Disjoint S T) (f : ((S → A) × (T → A)) → R) :
    (∑ q : (S ∪ T : Finset ι) → A,
        f ((fun x : S => q ⟨x.val, Finset.mem_union_left T x.property⟩),
          (fun y : T => q ⟨y.val, Finset.mem_union_right S y.property⟩))) =
      ∑ a : S → A, ∑ b : T → A, f (a, b) := by
  let e := (Equiv.piCongrLeft (fun _ : (S ∪ T : Finset ι) => A)
      (Equiv.Finset.union S T h)).symm.trans
      (Equiv.sumPiEquivProdPi (fun _ : S ⊕ T => A))
  rw [← Fintype.sum_prod_type]
  exact Equiv.sum_comp e f

open Classical in
/-- The product-law identity with a prescribed finite partition of the index set. -/
theorem productUnif_partition {ι : Type*} (n : ℕ) {E S T : Finset ι}
    (he : E = S ∪ T) (h : Disjoint S T) :
    (productUnif E n).map
      (fun q : Config E n =>
        ((fun x : S => q ⟨x.val, he.symm ▸ Finset.mem_union_left T x.property⟩),
        (fun y : T => q ⟨y.val, he.symm ▸ Finset.mem_union_right S y.property⟩))) =
      (productUnif S n).prod (productUnif T n) := by
  subst E
  exact productUnif_union_map n h

open Classical in
/-- The finite-sum identity with a prescribed finite partition of the index set. -/
theorem sum_partition {ι A R : Type*} [Fintype A] [AddCommMonoid R]
    {E S T : Finset ι} (he : E = S ∪ T) (h : Disjoint S T)
    (f : ((S → A) × (T → A)) → R) :
    (∑ q : E → A,
        f ((fun x : S => q ⟨x.val, he.symm ▸ Finset.mem_union_left T x.property⟩),
          (fun y : T => q ⟨y.val, he.symm ▸ Finset.mem_union_right S y.property⟩))) =
      ∑ a : S → A, ∑ b : T → A, f (a, b) := by
  subst E
  exact sum_union_pi h f

end SigmaModel.ExpWeightSplit
