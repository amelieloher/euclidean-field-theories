module

public import Phi44.Defs.S9.FiniteVolume
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! The derivatives of the finite-volume energies in Lemma 9.1, paper line 2731. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace Phi44.Proofs.Moment

variable {X : Type} [DecidableEq X]

/-- In each direction the oriented bonds are indexed by their starting sites. -/
def energy (e : Fin 4 → X ≃ X) (U : Finset X) (g : ℝ) (D : SiteData X)
    (φ : X → ℝ) : ℝ :=
  (∑ k, ∑ y ∈ U ∪ U.image (e k).symm,
    ((φ y ^ 2 + φ (e k y) ^ 2) / 2 - D.bond y k * φ y * φ (e k y))) +
  ∑ y ∈ U, (D.mass y / 2 * φ y ^ 2 + g / 4 * φ y ^ 4 - D.field y * φ y)

/-- Extend the finite spin vector by the prescribed exterior spins. -/
def extendSpins (U : Finset X) (η : X → ℝ) (z : U → ℝ) (y : X) : ℝ :=
  if hy : y ∈ U then z ⟨y, hy⟩ else η y

theorem continuous_extendSpins (U : Finset X) (η : X → ℝ) (y : X) :
    Continuous (fun z : U → ℝ => extendSpins U η z y) := by
  by_cases h : y ∈ U
  · simpa only [extendSpins, h, dite_true] using (continuous_apply (⟨y, h⟩ : U))
  · simpa only [extendSpins, h, dite_false] using (continuous_const (y := η y))

theorem continuous_energy (e : Fin 4 → X ≃ X) (U : Finset X) (g : ℝ) (D : SiteData X)
    (η : X → ℝ) : Continuous (fun z => energy e U g D (extendSpins U η z)) := by
  unfold energy
  have hc := continuous_extendSpins U η
  fun_prop

private theorem hasDerivAt_extendSpins (U : Finset X) (η : X → ℝ)
    (z : U → ℝ) (x : U) (y : X) :
    HasDerivAt (fun t => extendSpins U η (Function.update z x t) y)
      (if y = x.val then 1 else 0) (z x) := by
  by_cases h : y = x.val
  · subst y
    simpa only [extendSpins, x.property, dite_true, Subtype.eta, Function.update_self,
      ite_true] using hasDerivAt_id' (z x)
  · by_cases hy : y ∈ U
    · have hxy : (⟨y, hy⟩ : U) ≠ x := fun he => h (congrArg Subtype.val he)
      simpa only [extendSpins, hy, dite_true, Function.update_of_ne hxy, h, ite_false] using
        (hasDerivAt_const (z x) (z ⟨y, hy⟩))
    · simpa only [extendSpins, hy, dite_false, h, ite_false] using
        (hasDerivAt_const (z x) (η y))

private theorem sum_bond_derivative (e : X ≃ X) (U : Finset X) (a : X → ℝ)
    (b : X → ℝ) (x : U) :
    (∑ y ∈ U ∪ U.image e.symm,
      ((if y = x.val then 1 else 0) * (a y - b y * a (e y)) +
      (if e y = x.val then 1 else 0) * (a (e y) - b y * a y))) =
      (a x - b x * a (e x)) + (a x - b (e.symm x) * a (e.symm x)) := by
  have hx : x.val ∈ U ∪ U.image e.symm := Finset.mem_union_left _ x.property
  have hx' : e.symm x.val ∈ U ∪ U.image e.symm :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ x.property)
  rw [Finset.sum_add_distrib]
  simp only [ite_mul, one_mul, zero_mul, ← Equiv.eq_symm_apply]
  simp only [Finset.sum_ite_eq', hx, hx', ite_true, Equiv.apply_symm_apply]

theorem hasDerivAt_energy (e : Fin 4 → X ≃ X) (U : Finset X) (g : ℝ) (D : SiteData X)
    (η : X → ℝ) (z : U → ℝ) (x : U) :
    HasDerivAt (fun t => energy e U g D (extendSpins U η (Function.update z x t)))
      (g * z x ^ 3 + (8 + D.mass x) * z x - D.field x -
        ∑ k, (D.bond x k * extendSpins U η z (e k x) +
          D.bond ((e k).symm x) k * extendSpins U η z ((e k).symm x))) (z x) := by
  let a := extendSpins U η z
  let A (y : X) (t : ℝ) := extendSpins U η (Function.update z x t) y
  let I (y : X) : ℝ := if y = x.val then 1 else 0
  have hd (y : X) : HasDerivAt (A y) (I y) (z x) :=
    hasDerivAt_extendSpins U η z x y
  have hA (y : X) : A y (z x) = a y := by simp only [A, a, Function.update_eq_self]
  have ha : a x = z x := by simp only [a, extendSpins, x.property, dite_true, Subtype.eta]
  have hb (k : Fin 4) (y : X) :
      HasDerivAt (fun t => (A y t ^ 2 + A (e k y) t ^ 2) / 2 -
        D.bond y k * A y t * A (e k y) t)
        (I y * (a y - D.bond y k * a (e k y)) +
        I (e k y) * (a (e k y) - D.bond y k * a y)) (z x) := by
    refine ((((hd y).pow 2).add ((hd (e k y)).pow 2)).div_const 2 |>.sub
      (((hd y).const_mul (D.bond y k)).mul (hd (e k y)))).congr_deriv ?_
    simp only [hA]
    push_cast
    ring
  have hs (y : X) :
      HasDerivAt (fun t => D.mass y / 2 * A y t ^ 2 + g / 4 * A y t ^ 4 -
        D.field y * A y t)
        (I y * (D.mass y * a y + g * a y ^ 3 - D.field y)) (z x) := by
    refine (((((hd y).pow 2).const_mul (D.mass y / 2)).add
      (((hd y).pow 4).const_mul (g / 4))).sub ((hd y).const_mul (D.field y))).congr_deriv ?_
    simp only [hA]
    push_cast
    ring
  refine ((HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun y _ => hb k y).add
    (HasDerivAt.fun_sum fun y _ => hs y)).congr_deriv ?_
  simp only [I]
  simp_rw [sum_bond_derivative]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', x.property, ite_true, ha]
  have hh (k : Fin 4) :
      z x - D.bond x k * a (e k x) + (z x - D.bond ((e k).symm x) k * a ((e k).symm x)) =
        2 * z x - (D.bond x k * a (e k x) + D.bond ((e k).symm x) k * a ((e k).symm x)) := by ring
  simp only [hh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, a]
  ring

private theorem sum_bonds (e : X ≃ X) (U : Finset X) (f : X → ℝ) :
    (∑ y ∈ U ∪ U.image e.symm, f y) =
      ∑ y ∈ U, (f y + if e.symm y ∈ U then 0 else f (e.symm y)) := by
  let T := U.filter fun y => e.symm y ∉ U
  have heq : U ∪ U.image e.symm = U ∪ T.image e.symm := by
    ext y
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, T]
    constructor
    · rintro (hy | ⟨z, hz, rfl⟩)
      · exact Or.inl hy
      · by_cases hi : e.symm z ∈ U
        · exact Or.inl hi
        · exact Or.inr ⟨z, ⟨hz, hi⟩, rfl⟩
    · rintro (hy | ⟨z, hz, rfl⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨z, hz.1, rfl⟩
  have hd : Disjoint U (T.image e.symm) := by
    refine Finset.disjoint_left.mpr fun y hy hT => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hT
    exact (Finset.mem_filter.mp hz).2 hy
  rw [heq, Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h => e.symm.injective h),
    Finset.sum_add_distrib]
  simp only [T, Finset.sum_filter, ite_not]

/-- Translation by a positive coordinate vector on the original lattice. -/
def latticeStep (k : Fin 4) : Site ≃ Site where
  toFun x := x + unitVec k
  invFun x := x - unitVec k
  left_inv x := add_sub_cancel_right x _
  right_inv x := sub_add_cancel x _

/-- Translation by a positive coordinate vector on the torus. -/
def torusStep (N : ℕ) (k : Fin 4) : TorusSite N ≃ TorusSite N where
  toFun x := x + unitSite k
  invFun x := x - unitSite k
  left_inv x := add_sub_cancel_right x _
  right_inv x := sub_add_cancel x _

theorem energy_lattice (U : Finset Site) (g : ℝ) (D : SiteData Site) (φ : Field) :
    energy latticeStep U g D φ = dataLocalEnergy g D U φ := by
  unfold energy dataLocalEnergy
  simp_rw [sum_bonds]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (y : Site) (k : Fin 4) :
      (φ y ^ 2 + φ (y + unitVec k) ^ 2) / 2 - D.bond y k * φ y * φ (y + unitVec k) =
        bondEnergy D φ y k := by unfold bondEnergy; ring
  simp only [latticeStep, Equiv.coe_fn_mk, Equiv.symm_mk, h]
  ring

theorem energy_torus (N : ℕ) [NeZero N] (g : ℝ) (D : SiteData (TorusSite N))
    (φ : TorusField N) :
    energy (torusStep N) Finset.univ g D φ = dataTorusEnergy N g D φ := by
  unfold energy dataTorusEnergy
  simp only [Finset.union_eq_left.mpr (Finset.subset_univ _), torusStep, Equiv.coe_fn_mk]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (k : Fin 4) :
      (φ x ^ 2 + φ (x + unitSite k) ^ 2) / 2 - D.bond x k * φ x * φ (x + unitSite k) =
        (φ (x + unitSite k) ^ 2 + φ x ^ 2) / 2 - D.bond x k * φ x * φ (x + unitSite k) := by ring
  simp only [h]
  ring

theorem energy_lower_mass (e : Fin 4 → X ≃ X) (U V : Finset X) (hV : V ⊆ U)
    (g : ℝ) (D : SiteData X) (φ : X → ℝ) :
    -energy e U g { D with mass := fun x => D.mass x - if x ∈ V then 2 else 0 } φ =
      -energy e U g D φ + ∑ x ∈ V, φ x ^ 2 := by
  classical
  have h (x : X) :
      ((D.mass x - if x ∈ V then 2 else 0) / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - D.field x * φ x) =
        (D.mass x / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - D.field x * φ x) -
          (if x ∈ V then φ x ^ 2 else 0) := by
    split_ifs <;> ring
  simp only [energy, h, Finset.sum_sub_distrib]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hV]
  ring

end Phi44.Proofs.Moment
