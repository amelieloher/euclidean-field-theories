module

public import SigmaModel.Proofs.Drift.MapFolding.DiagramSums

/-!
# Absolute convergence of the bulk lift sums

L2435–L2438. Summable diagram weights imply absolute summability
of the periodization of the outer positions.
-/

public section

namespace SigmaModel.DriftMapFold

open Classical in
theorem family_outer_lifts_absolute {A J E X : Type} [AddCommGroup X]
    (P : Periods X) (D : A → DiagramOffsets J E Lattice) (join : Option J)
    (i₀ : E) (I : E → X)
    (f : A → (J → Lattice) × (E → Lattice) → ℝ)
    (hf : ∀ a, Summable fun z => |f a z|) (hB : Summable fun a => ∑' z, |f a z|) :
    let S := {x : E → Lattice | x i₀ = P.lift (I i₀) ∧ (fun i => P.proj (x i)) = I}
    Summable (fun x : S => |∑' a, (D a).planePointSum join i₀ x.val (f a)|) := by
  intro S
  let F (a : A) (x : S) := (D a).planePointSum join i₀ x.val (f a)
  have h (a : A) : Summable (fun x => |F a x|) ∧
      (∑' x, |F a x|) ≤ ∑' z, |f a z| :=
    outer_lifts_absolute P (D a) join i₀ I (f a) (hf a)
  have hb : Summable (fun a => ∑' x, |F a x|) :=
    hB.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun a => (h a).2
  let H : A × S → ℝ := fun z => |F z.1 z.2|
  have h₀ : 0 ≤ H := fun z => abs_nonneg _
  have hprod : Summable H :=
    (summable_prod_of_nonneg h₀).2 ⟨fun a => (h a).1, hb⟩
  let H' : S × A → ℝ := H ∘ Prod.swap
  have hswap : Summable H' := hprod.comp_injective Prod.swap_injective
  have h₀' : 0 ≤ H' := fun z => abs_nonneg _
  obtain ⟨ha, hsum⟩ := (summable_prod_of_nonneg h₀').1 hswap
  refine hsum.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  have hx : Summable (fun a => ‖F a x‖) := by
    simpa only [H', H, Function.comp_apply, Prod.swap_prod_mk, Real.norm_eq_abs] using ha x
  simpa only [H', H, Function.comp_apply, Prod.swap_prod_mk, Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm hx

end SigmaModel.DriftMapFold

