module

public import SigmaModel.Statements.Bg.Gauss2.PinnedGaussian
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Pinned Gaussian translation

Splitting off the pin preserves volume and the tangent energy at L3187–3194.
-/

public section

open Matrix Finset MeasureTheory
open scoped Matrix

namespace SigmaModel.Bg

private theorem pin_restrict_volume {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι) (d : ℕ) :
    MeasurePreserving
      (fun z : (ι × Fin d) → ℝ =>
        ((fun j : Fin d => z (o, j)), (fun p : {x : ι // x ≠ o} × Fin d => z (p.1, p.2))))
      volume (volume.prod volume) := by
  let e : Fin d ⊕ ({x : ι // x ≠ o} × Fin d) ≃ ι × Fin d :=
    { toFun := Sum.elim (fun j => (o, j)) (fun p => (p.1, p.2))
      invFun := fun p => if h : p.1 = o then Sum.inl p.2 else Sum.inr (⟨p.1, h⟩, p.2)
      left_inv := by
        rintro (j | p)
        · simp
        · simp [p.1.property]
      right_inv := by
        rintro ⟨x, j⟩
        by_cases h : x = o
        · simp [h]
        · simp [h] }
  have hs := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin d ⊕ ({x : ι // x ≠ o} × Fin d) => ℝ)
  have hp := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e.symm
  have h := hs.comp hp
  convert h using 1
  funext z
  have hr (i : Fin d ⊕ ({x : ι // x ≠ o} × Fin d)) :
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm z i = z (e i) := by
    simpa only [Equiv.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ) z (e i)
  exact Prod.ext (funext fun j => (hr (.inl j)).symm) (funext fun p => (hr (.inr p)).symm)

private theorem pin_shear_volume {ι : Type*} [Fintype ι] (d : ℕ) :
    MeasurePreserving
      (fun z : (Fin d → ℝ) × (ι × Fin d → ℝ) =>
        (z.1, z.2 - fun p => z.1 p.2))
      (volume.prod volume) (volume.prod volume) := by
  let f (z : (Fin d → ℝ) × (ι × Fin d → ℝ)) := (z.1, z.2 - fun p => z.1 p.2)
  have hf : Measurable f := by
    unfold f
    fun_prop
  refine ⟨hf, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.prod_apply hs]
  congr 1
  funext x
  let g : (ι × Fin d → ℝ) → (ι × Fin d → ℝ) := fun y => y + (-fun p => x p.2)
  have hg : MeasurePreserving g volume volume := measurePreserving_add_right volume _
  have hslice : MeasurableSet ((fun y => (x, y)) ⁻¹' s) := measurable_prodMk_left hs
  simpa only [f, g, sub_eq_add_neg, Set.preimage_preimage, Function.comp_def] using
    hg.measure_preimage hslice.nullMeasurableSet

private theorem quadratic_eq_pinned {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (o : ι) (hK : K.IsHermitian) (hrow : ∀ i, ∑ j, K i j = 0)
    (u : ι → ℝ) :
    let v : {x : ι // x ≠ o} → ℝ := fun x => u x - u o
    u ⬝ᵥ (K *ᵥ u) = v ⬝ᵥ (pinnedMatrix K o *ᵥ v) := by
  intro v
  let c : ι → ℝ := fun _ => u o
  let w := u - c
  have hc : K *ᵥ c = 0 := by
    funext i
    change ∑ j, K i j * u o = 0
    rw [← sum_mul, hrow, zero_mul]
  have hw : K *ᵥ w = K *ᵥ u := by rw [show w = u - c from rfl, mulVec_sub, hc, sub_zero]
  have hleft : c ⬝ᵥ (K *ᵥ u) = 0 := by
    rw [← dotProduct_transpose_mulVec, hK.isSymm.eq, hc, dotProduct_zero]
  have hpin : w o = 0 := sub_self _
  have hmul (i : {x : ι // x ≠ o}) : (K *ᵥ w) i = (pinnedMatrix K o *ᵥ v) i := by
    change (∑ j, K i j * w j) = ∑ j : {x : ι // x ≠ o}, K i j * w j
    rw [Fintype.sum_eq_add_sum_subtype_ne _ o, hpin, mul_zero, zero_add]
  calc
    u ⬝ᵥ (K *ᵥ u) = w ⬝ᵥ (K *ᵥ w) := by
      rw [hw, show w = u - c from rfl, sub_dotProduct, hleft, sub_zero]
    _ = v ⬝ᵥ (pinnedMatrix K o *ᵥ v) := by
      rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ o, hpin, zero_mul, zero_add]
      exact sum_congr rfl fun i _ => by rw [hmul]; rfl

theorem PinnedGaussianTranslation.proof : PinnedGaussianTranslation.Stmt := by
  intro ι _ _ K o d hK hrow split
  refine ⟨(pin_shear_volume (ι := {x : ι // x ≠ o}) d).comp (pin_restrict_volume o d), ?_⟩
  intro z
  exact sum_congr rfl fun j _ => quadratic_eq_pinned K o hK hrow (fun x => z (x, j))

end SigmaModel.Bg
