module

public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Termwise differentiation on an open set

A series with summable bounds on its derivatives on an open convex set has
the same derivatives as the termwise sums there.
-/

open Filter Set
open scoped Topology

namespace KPZ.Foundations

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem derivative_sum {f : ι → E → F} {D : ι → E → E →L[ℝ] F} {u : ι → ℝ}
    {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s) (hu : Summable u)
    (hf : ∀ i x, x ∈ s → HasFDerivAt (f i) (D i x) x)
    (hD : ∀ i x, x ∈ s → ‖D i x‖ ≤ u i)
    {x : E} (hx : x ∈ s) (hfx : Summable (fun i => f i x)) :
    HasFDerivAt (fun y => ∑' i, f i y) (∑' i, D i x) x :=
  hasFDerivAt_tsum_of_isPreconnected hu hs hconv.isPreconnected hf hD hx hfx hx

/-- An iterated derivative of a locally bounded smooth series is the sum of the
iterated derivatives. -/
public theorem flowMild_iterated_series {f : ι → E → F} {u : ℕ → ι → ℝ} {s : Set E}
    (hs : IsOpen s) (hconv : Convex ℝ s) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hu : ∀ n, Summable (u n))
    (hb : ∀ n i x, x ∈ s → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ u n i) :
    ∀ n x, x ∈ s →
      iteratedFDeriv ℝ n (fun y => ∑' i, f i y) x = ∑' i, iteratedFDeriv ℝ n (f i) x := by
  intro n
  induction n with
  | zero =>
    intro x _
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
  | succ n ih =>
    intro x hx
    let g (i : ι) := iteratedFDeriv ℝ n (f i)
    let G (y : E) := ∑' i, g i y
    have hg (i : ι) : Differentiable ℝ (g i) :=
      (hf i).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)
    have hG := derivative_sum hs hconv (hu (n + 1))
      (fun i y _ => (hg i y).hasFDerivAt)
      (fun i y hy => by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact hb (n + 1) i y hy)
      hx (Summable.of_norm_bounded (hu n) fun i => hb n i x hx)
    have he : iteratedFDeriv ℝ n (fun y => ∑' i, f i y) =ᶠ[𝓝 x] G :=
      (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).mono fun y hy => ih y hy
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq, hG.fderiv]
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
    exact L.toContinuousLinearEquiv.map_tsum

/-- Summable derivative bounds on an open convex region give smoothness there. -/
public theorem flowMild_smooth_series {f : ι → E → F} {u : ℕ → ι → ℝ} {s : Set E}
    (hs : IsOpen s) (hconv : Convex ℝ s) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hu : ∀ n, Summable (u n))
    (hb : ∀ n i x, x ∈ s → ‖iteratedFDeriv ℝ n (f i) x‖ ≤ u n i) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑' i, f i y) s := by
  let G (y : E) := ∑' i, f i y
  have he (n : ℕ) := flowMild_iterated_series hs hconv hf hu hb n
  have hcs (n : ℕ) : ContinuousOn (iteratedFDeriv ℝ n G) s := by
    refine ContinuousOn.congr (f := fun y => ∑' i, iteratedFDeriv ℝ n (f i) y) ?_
      (fun x hx => he n x hx)
    exact continuousOn_tsum (fun i =>
      ((hf i).continuous_iteratedFDeriv (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).continuousOn)
      (hu n) (fun i x hx => hb n i x hx)
  have hw (n : ℕ) (x : E) (hx : x ∈ s) :
      iteratedFDerivWithin ℝ n G s x = iteratedFDeriv ℝ n G x := by
    rw [← iteratedFDerivWithin_univ,
      ← iteratedFDerivWithin_inter_open hs hx (s := univ), univ_inter]
  change ContDiffOn ℝ (⊤ : ℕ∞) G s
  rw [contDiffOn_iff_continuousOn_differentiableOn hs.uniqueDiffOn]
  refine ⟨?_, ?_⟩
  · intro n _
    exact (hcs n).congr (fun x hx => hw n x hx)
  · intro n _
    apply DifferentiableOn.congr _ (fun x hx => hw n x hx)
    intro x hx
    let g (i : ι) := iteratedFDeriv ℝ n (f i)
    have hg (i : ι) : Differentiable ℝ (g i) :=
      (hf i).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top n)
    have hG := derivative_sum hs hconv (hu (n + 1))
      (fun i y _ => (hg i y).hasFDerivAt)
      (fun i y hy => by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact hb (n + 1) i y hy)
      hx (Summable.of_norm_bounded (hu n) fun i => hb n i x hx)
    exact (hG.congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).mono fun y hy =>
      he n y hy)).differentiableAt.differentiableWithinAt

end KPZ.Foundations
