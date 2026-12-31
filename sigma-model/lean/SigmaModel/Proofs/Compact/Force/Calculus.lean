module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Directional second derivatives (P2:L1035–1047)

Chain rule evaluated on two directions, and evaluation on a finite product.
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

namespace SigmaModel.CompactForce

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem second_apply_eq {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (v w : E) :
    iteratedFDeriv ℝ 2 f z ![v, w] = fderiv ℝ (fun t => fderiv ℝ f t w) z v := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem second_comp_apply {f : E → F} {g : F → G} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g (f z)) (v w : E) :
    iteratedFDeriv ℝ 2 (g ∘ f) z ![v, w] =
      iteratedFDeriv ℝ 2 g (f z) ![fderiv ℝ f z v, fderiv ℝ f z w] +
      fderiv ℝ g (f z) (iteratedFDeriv ℝ 2 f z ![v, w]) := by
  rw [second_apply_eq (hg.comp z hf)]
  have he : (fun t => fderiv ℝ (g ∘ f) t w) =ᶠ[𝓝 z]
      (fun t => fderiv ℝ g (f t) (fderiv ℝ f t w)) := by
    filter_upwards [hf.eventually (by decide),
      hf.continuousAt.eventually (hg.eventually (by decide))] with t ht ht'
    rw [fderiv_comp t (ht'.differentiableAt (by decide)) (ht.differentiableAt (by decide))]
    rfl
  rw [he.fderiv_eq]
  have hdf := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hdg := (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  change fderiv ℝ (fun t => ((fderiv ℝ g) ∘ f) t (fderiv ℝ f t w)) z v = _
  rw [fderiv_clm_apply (hdg.comp z (hf.differentiableAt (by decide)))
    (hdf.clm_apply (differentiableAt_const w)),
    fderiv_comp z hdg (hf.differentiableAt (by decide))]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    comp_apply, add_apply, flip_apply]
  rw [fderiv_clm_apply hdf (differentiableAt_const w)]
  simp [add_comm]

theorem second_pi_apply {ι : Type*} [Fintype ι] {f : E → ι → F} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (v w : E) (i : ι) :
    iteratedFDeriv ℝ 2 f z ![v, w] i =
      iteratedFDeriv ℝ 2 (fun t => f t i) z ![v, w] := by
  have hp : ContDiffAt ℝ 2 (proj (R := ℝ) (φ := fun _ : ι => F) i) (f z) :=
    (proj (R := ℝ) (φ := fun _ : ι => F) i).contDiff.contDiffAt
  rw [← show (proj (R := ℝ) (φ := fun _ : ι => F) i) ∘ f = (fun t => f t i) from rfl,
    second_comp_apply hf hp]
  have h : fderiv ℝ (proj (R := ℝ) (φ := fun _ : ι => F) i) =
      fun _ => proj (R := ℝ) (φ := fun _ : ι => F) i := funext fun _ => ContinuousLinearMap.fderiv _
  simp [iteratedFDeriv_two_apply, h]

theorem second_inner_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : E → H} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (v w : E) :
    iteratedFDeriv ℝ 2 (fun t => inner ℝ (f t) (g t)) z ![v, w] =
      inner ℝ (f z) (iteratedFDeriv ℝ 2 g z ![v, w]) +
      inner ℝ (fderiv ℝ f z v) (fderiv ℝ g z w) +
      inner ℝ (fderiv ℝ f z w) (fderiv ℝ g z v) +
      inner ℝ (iteratedFDeriv ℝ 2 f z ![v, w]) (g z) := by
  rw [second_apply_eq (hf.inner ℝ hg)]
  have he : (fun t => fderiv ℝ (fun s => inner ℝ (f s) (g s)) t w) =ᶠ[𝓝 z]
      (fun t => inner ℝ (f t) (fderiv ℝ g t w) + inner ℝ (fderiv ℝ f t w) (g t)) := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with t ht ht'
    exact fderiv_inner_apply ℝ (ht.differentiableAt (by decide))
      (ht'.differentiableAt (by decide)) _
  rw [he.fderiv_eq]
  have hdf := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hdg := (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hf' := hf.differentiableAt (by decide)
  have hg' := hg.differentiableAt (by decide)
  have hwf := hdf.clm_apply (differentiableAt_const w)
  have hwg := hdg.clm_apply (differentiableAt_const w)
  rw [fderiv_fun_add (hf'.inner ℝ hwg) (hwf.inner ℝ hg')]
  simp only [add_apply]
  rw [fderiv_inner_apply ℝ hf' hwg, fderiv_inner_apply ℝ hwf hg',
    ← second_apply_eq hf, ← second_apply_eq hg]
  abel

end SigmaModel.CompactForce
