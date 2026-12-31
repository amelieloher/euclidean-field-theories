module

public import SigmaModel.Statements.Count.Intrinsic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Observation reflection (L6944) -/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

private theorem swap_add (x y : Lattice) :
    swapAxes (x + y) = swapAxes x + swapAxes y := by
  funext i
  fin_cases i <;> rfl

private theorem mean_swap {n : ℕ} (g : StepGrid) (s : Lattice → Amb n) :
    g.swapGrid.mean (s ∘ swapAxes) = g.mean s := by
  unfold StepGrid.mean
  rw [g.block_swap, Finset.sum_image (fun x _ y _ h => swapAxes_injective h)]
  exact Finset.sum_congr rfl fun x _ => by
    rw [g.weight_swap, Function.comp_apply, swapAxes_swapAxes]

private theorem blockKernel_swap {n : ℕ} (g : StepGrid) (b : ℝ)
    (s : Lattice → Amb n) (v : Amb n) :
    g.swapGrid.blockKernel b (s ∘ swapAxes) v = g.blockKernel b s v := by
  unfold StepGrid.blockKernel
  dsimp only
  rw [mean_swap, g.block_swap, Finset.sum_image (fun x _ y _ h => swapAxes_injective h)]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun x _ => by
    rw [g.weight_swap, Function.comp_apply, swapAxes_swapAxes]

private theorem siteOf_swap {G G' H H' : Type} [AddCommGroup G] [AddCommGroup G']
    [AddCommGroup H] [AddCommGroup H'] (g : StepGrid)
    (T : Periods G) (T' : Periods G') (U : Periods H) (U' : Periods H')
    (e : G ≃+ H) (e' : G' ≃+ H')
    (hU : Periods.IsCoarse g.swapGrid U U')
    (he : ∀ x, e (T.proj x) = U.proj (swapAxes x))
    (he' : ∀ x, e' (T'.proj x) = U'.proj (swapAxes x))
    (Y : G') (k : Lattice) :
    e (T.siteOf g T' Y k) = U.siteOf g.swapGrid U' (e' Y) (swapAxes k) := by
  unfold Periods.siteOf
  rw [he, swap_add, ← g.swapGrid_mulVec, map_add, map_add]
  congr 1
  have hp : U'.proj (swapAxes (T'.lift Y) - U'.lift (e' Y)) = 0 := by
    rw [map_sub, ← he', T'.proj_lift, U'.proj_lift, sub_self]
  have h := (hU _).mpr ⟨_, hp, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at h
  exact h

theorem CountObserveReflection.proof : CountObserveReflection.Stmt := by
  intro n _ g b _ G G' H H' _ _ _ _ _ _ _ _ T T' U U' e e' _ hU he he' f V
  classical
  let E := MeasurableEquiv.piCongrLeft (fun _ : G => Sph n) e.symm.toEquiv
  have (i : G) : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  have hE : MeasurePreserving E (productUnif H n) (productUnif G n) :=
    measurePreserving_piCongrLeft (fun _ : G => sphUnif n) e.symm.toEquiv
  have hq (q : Config H n) (x : G) : E q x = q (e x) := by
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    rw [e.apply_symm_apply]
    change Equiv.piCongrLeft (fun _ : G => Sph n) e.symm.toEquiv q (e.symm.toEquiv y) = q y
    exact Equiv.piCongrLeft_apply_apply _ _ _ _
  unfold StepGrid.observe
  rw [← hE.integral_comp E.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [] with q
  simp only [Function.comp_apply]
  have hF : E q = q ∘ e := funext (hq q)
  rw [hF]
  congr 1
  rw [← e'.toEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro Y _
  change g.swapGrid.blockKernel b (fun k =>
    (q (U.siteOf g.swapGrid U' (e' Y) k) : Amb n)) (V (e' Y)) = _
  have hs : (fun k => (q (U.siteOf g.swapGrid U' (e' Y) k) : Amb n)) =
      (fun k => (q (e (T.siteOf g T' Y k)) : Amb n)) ∘ swapAxes := by
    funext k
    rw [Function.comp_apply, siteOf_swap g T T' U U' e e' hU he he',
      swapAxes_swapAxes]
  simp only [hs, blockKernel_swap, Function.comp_apply]

end SigmaModel
