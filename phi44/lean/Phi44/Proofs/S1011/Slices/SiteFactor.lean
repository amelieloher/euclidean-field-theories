module

public import Phi44.Proofs.S1011.Slices.SiteGeometry
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Relabeling the box by the two halves and the reflection plane

The hopping terms couple the plane to each half, and there is no term
coupling the two open halves (paper, line 3151).
-/

noncomputable section

open Finset MeasureTheory

namespace Phi44.Proofs.Poisson

public abbrev SitePlane (i j : Fin 4) (n : ℕ) := {x : box n // siteLayer i j x.1 = 0}
public abbrev SiteHalf (i j : Fin 4) (n : ℕ) := {x : box n // 0 < siteLayer i j x.1}

private def boxReflection (i j : Fin 4) (n : ℕ) : Equiv.Perm (box n) where
  toFun x := ⟨siteReflection i j x.1, siteReflection_mem_box i j x.2⟩
  invFun x := ⟨siteReflection i j x.1, siteReflection_mem_box i j x.2⟩
  left_inv x := Subtype.ext (siteReflection_involutive i j x.1)
  right_inv x := Subtype.ext (siteReflection_involutive i j x.1)

private theorem boxReflection_apply_apply (i j : Fin 4) (n : ℕ) (x : box n) :
    boxReflection i j n (boxReflection i j n x) = x :=
  Subtype.ext (siteReflection_involutive i j x.1)

private theorem boxReflection_layer (i j : Fin 4) (n : ℕ) (x : box n) :
    siteLayer i j (boxReflection i j n x).1 = -siteLayer i j x.1 := siteLayer_reflection i j x.1

private def boxLabel (i j : Fin 4) (n : ℕ) :
    SitePlane i j n ⊕ (SiteHalf i j n ⊕ SiteHalf i j n) ≃ box n where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val (boxReflection i j n ∘ Subtype.val))
  invFun x :=
    if hz : siteLayer i j x.1 = 0 then .inl ⟨x, hz⟩
    else if hp : 0 < siteLayer i j x.1 then .inr (.inl ⟨x, hp⟩)
    else .inr (.inr ⟨boxReflection i j n x, by
      rw [boxReflection_layer]
      omega⟩)
  left_inv := by
    rintro (z | (x | y))
    · simp [z.2]
    · have hp := x.2
      have hn : siteLayer i j x.1.1 ≠ 0 := ne_of_gt hp
      simp [hp, hn]
    · have hy := y.2
      have hn : siteLayer i j (boxReflection i j n y.1).1 < 0 := by
        rw [boxReflection_layer]
        omega
      simp [ne_of_lt hn, not_lt.mpr hn.le, boxReflection_apply_apply]
  right_inv := by
    intro x
    dsimp only
    split
    · rfl
    · split
      · rfl
      · exact boxReflection_apply_apply i j n x

variable (i j : Fin 4) (n : ℕ)

/-- Three independent coordinate vectors indexed by the plane and matched halves. -/
public abbrev BoxSplit :=
  (SitePlane i j n → ℝ) × ((SiteHalf i j n → ℝ) × (SiteHalf i j n → ℝ))

/-- The box coordinates with the negative half identified with its reflection. -/
public def boxSplitEquiv : BoxSplit i j n ≃ᵐ (box n → ℝ) :=
  ((MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : SiteHalf i j n ⊕ SiteHalf i j n => ℝ)).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : SitePlane i j n ⊕ (SiteHalf i j n ⊕ SiteHalf i j n) => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : box n => ℝ) (boxLabel i j n)))

public theorem boxSplit_measurePreserving : MeasurePreserving (boxSplitEquiv i j n) volume volume := by
  let e := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : SiteHalf i j n ⊕ SiteHalf i j n => ℝ)).symm
  have he : MeasurePreserving e volume volume := volume_measurePreserving_sumPiEquivProdPi_symm _
  have hp : MeasurePreserving (Prod.map (id : (SitePlane i j n → ℝ) → _) e)
      (volume : Measure (BoxSplit i j n))
      (volume : Measure ((SitePlane i j n → ℝ) × (SiteHalf i j n ⊕ SiteHalf i j n → ℝ))) := by
    exact (MeasurePreserving.id volume).prod he
  exact hp.trans ((volume_measurePreserving_sumPiEquivProdPi_symm _).trans
    (volume_measurePreserving_piCongrLeft _ _))

public theorem boxSplit_plane (p : BoxSplit i j n) (x : SitePlane i j n) :
    boxSplitEquiv i j n p x.1 = p.1 x := by
  change boxSplitEquiv i j n p (boxLabel i j n (.inl x)) = _
  simp only [boxSplitEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

public theorem boxSplit_positive (p : BoxSplit i j n) (x : SiteHalf i j n) :
    boxSplitEquiv i j n p x.1 = p.2.1 x := by
  change boxSplitEquiv i j n p (boxLabel i j n (.inr (.inl x))) = _
  simp only [boxSplitEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

public theorem boxSplit_negative (p : BoxSplit i j n) (x : SiteHalf i j n) :
    boxSplitEquiv i j n p ⟨siteReflection i j x.1.1, siteReflection_mem_box i j x.1.2⟩ =
      p.2.2 x := by
  change boxSplitEquiv i j n p (boxLabel i j n (.inr (.inr x))) = _
  simp only [boxSplitEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- Swapping the two half-box vectors reflects the assembled spin field. -/
public theorem boxSplit_swap (p : BoxSplit i j n) (x : box n) :
    boxSplitEquiv i j n (p.1, p.2.2, p.2.1) x =
      boxSplitEquiv i j n p ⟨siteReflection i j x.1, siteReflection_mem_box i j x.2⟩ := by
  obtain ⟨a, rfl⟩ := (boxLabel i j n).surjective x
  rcases a with a | (a | a)
  · change boxSplitEquiv i j n (p.1, p.2.2, p.2.1) a.1 =
      boxSplitEquiv i j n p (boxReflection i j n a.1)
    have hh : boxReflection i j n a.1 = a.1 := Subtype.ext (siteReflection_fixed a.2)
    rw [hh, boxSplit_plane, boxSplit_plane]
  · change boxSplitEquiv i j n (p.1, p.2.2, p.2.1) a.1 =
      boxSplitEquiv i j n p (boxReflection i j n a.1)
    rw [boxSplit_positive]
    exact (boxSplit_negative i j n p a).symm
  · change boxSplitEquiv i j n (p.1, p.2.2, p.2.1) (boxReflection i j n a.1) =
      boxSplitEquiv i j n p (boxReflection i j n (boxReflection i j n a.1))
    rw [boxReflection_apply_apply, boxSplit_positive]
    exact boxSplit_negative i j n (p.1, p.2.2, p.2.1) a

private def sitePotential (mass g u : ℝ) : ℝ := (4 + mass / 2) * u ^ 2 + g / 4 * u ^ 4

/-- Energy of the plane spins, including the bonds within the plane. -/
public def planeEnergy (mass g : ℝ) (z : SitePlane i j n → ℝ) : ℝ :=
  (∑ x, sitePotential mass g (z x)) -
    (∑ x, ∑ y, hopping x.1.1 y.1.1 * z x * z y) / 2

/-- Energy of the strict half with the plane spins held fixed. -/
public def halfEnergy (mass g : ℝ) (z : SitePlane i j n → ℝ) (a : SiteHalf i j n → ℝ) : ℝ :=
  (∑ x, sitePotential mass g (a x)) -
    (∑ x, ∑ y, hopping x.1.1 y.1.1 * a x * a y) / 2 -
    ∑ x, ∑ y, hopping x.1.1 y.1.1 * z x * a y

private theorem hopping_plane_half (x : SitePlane i j n) (y : SiteHalf i j n) :
    hopping x.1.1 (siteReflection i j y.1.1) = hopping x.1.1 y.1.1 := by
  have h := hopping_reflect i j x.1.1 y.1.1
  rwa [siteReflection_fixed x.2] at h

private theorem hopping_halves (x y : SiteHalf i j n) :
    hopping x.1.1 (siteReflection i j y.1.1) = 0 := by
  apply hopping_no_cross (i := i) (j := j) x.2
  rw [siteLayer_reflection]
  exact neg_neg_of_pos y.2

private theorem box_localEnergy (mass g : ℝ) (z : box n → ℝ) :
    localEnergy g mass 0 (box n) (glue (box n) z 0) =
      (∑ x : box n, sitePotential mass g (z x)) -
        (∑ x : box n, ∑ y : box n, hopping x.1 y.1 * z x * z y) / 2 := by
  rw [localEnergy_zero_hopping _ _ (by intro x hx; simp [glue, hx])]
  have hglue (x : box n) : glue (box n) z 0 x.1 = z x := by simp [glue, x.2]
  simp only [← sum_attach (box n), attach_eq_univ, hglue, sitePotential]

/-- At fixed plane spins the box energy is the sum of two identical
half-energy functions evaluated at the two spin vectors. -/
public theorem localEnergy_split (mass g : ℝ) (p : BoxSplit i j n) :
    localEnergy g mass 0 (box n) (glue (box n) (boxSplitEquiv i j n p) 0) =
      planeEnergy i j n mass g p.1 + halfEnergy i j n mass g p.1 p.2.1 +
        halfEnergy i j n mass g p.1 p.2.2 := by
  rw [box_localEnergy]
  let e := boxLabel i j n
  let z := boxSplitEquiv i j n p
  have hem (x : SitePlane i j n) : z (e (.inl x)) = p.1 x := boxSplit_plane i j n p x
  have hep (x : SiteHalf i j n) : z (e (.inr (.inl x))) = p.2.1 x :=
    boxSplit_positive i j n p x
  have hen (x : SiteHalf i j n) : z (e (.inr (.inr x))) = p.2.2 x :=
    boxSplit_negative i j n p x
  have hmp (x : SitePlane i j n) : (e (.inl x)).1 = x.1.1 := rfl
  have hpp (x : SiteHalf i j n) : (e (.inr (.inl x))).1 = x.1.1 := rfl
  have hnp (x : SiteHalf i j n) : (e (.inr (.inr x))).1 = siteReflection i j x.1.1 := rfl
  change (∑ x, sitePotential mass g (z x)) -
    (∑ x, ∑ y, hopping x.1 y.1 * z x * z y) / 2 = _
  rw [← e.sum_comp (fun x => sitePotential mass g (z x)),
    ← e.sum_comp (fun x => ∑ y : box n, hopping x.1 y.1 * z x * z y)]
  simp_rw [← e.sum_comp (fun y : box n => hopping _ y.1 * _ * z y)]
  simp only [Fintype.sum_sum_type, hem, hep, hen, hmp, hpp, hnp, hopping_reflect,
    hopping_halves, hopping_plane_half, zero_mul, sum_const_zero, add_zero]
  have flip (a : SiteHalf i j n → ℝ) (r : SiteHalf i j n → Site)
      (hr : ∀ x (y : SitePlane i j n), hopping y.1.1 (r x) = hopping y.1.1 x.1.1) :
      ∑ x, ∑ y, hopping (r x) y.1.1 * a x * p.1 y =
        ∑ y, ∑ x, hopping y.1.1 x.1.1 * p.1 y * a x := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [hopping_symm (r x), hr, mul_right_comm]
  have hz (x y : SiteHalf i j n) : hopping (siteReflection i j x.1.1) y.1.1 = 0 :=
    (hopping_symm _ _).trans (hopping_halves i j n y x)
  simp only [sum_add_distrib, hz, zero_mul, sum_const_zero, zero_add,
    flip p.2.1 (fun x => x.1.1) (fun _ _ => rfl),
    flip p.2.2 (fun x => siteReflection i j x.1.1) (fun x y => hopping_plane_half i j n y x),
    planeEnergy, halfEnergy]
  ring

end Phi44.Proofs.Poisson
