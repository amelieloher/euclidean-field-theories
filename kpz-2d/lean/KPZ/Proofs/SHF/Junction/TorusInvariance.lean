module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# Corollary 3.5 of the SHF paper on a torus: lattice invariance of the kernels

For the noise of a torus `𝕋_l`, the kernel `K^I_{s,t}(x, y)` with any measurable active set `I`
is invariant under a common lattice translation of both ends (`torus_kernel_add_diag`): the
bridge from `x + a` to `y + a` is the bridge from `x` to `y` translated by `a`, and the profile
of a path translated by a lattice vector is unchanged (the noise test functions are periodised).
For `I = [s, t]` this is `Foundations.KernelProof.transitionKernel_add_diag`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier)
  {d v : ℝ}

private theorem torus_bridgePath_add (s t : ℝ) (x y a : Plane)
    (b : C(unitInterval, Plane)) (r : ℝ) :
    bridgePath s t (x + a) (y + a) b r = bridgePath s t x y b r + a := by
  simp only [bridgePath, ContinuousMap.coe_mk, add_sub_add_right_eq_sub]
  abel

/-- The profile of a path translated by a lattice vector is unchanged. -/
public theorem torus_profile_add (J : Set ℝ) {X X' : Path} {a : Plane} (ha : a ∈ lattice l)
    (h : ∀ r, X' r = X r + a) :
    pathProfile η d v l J X' = pathProfile η d v l J X := by
  have he : pathProfileFun η d v l J X' = pathProfileFun η d v l J X := by
    funext p
    unfold pathProfileFun
    rw [h, add_sub_right_comm, WeightAux.periodize_add_lattice l _ _ ha]
  classical
  exact congrArg (fun f : ℝ × Plane → ℝ =>
    if h : MemLp f 2 (spaceTimeMeasure l) then h.toLp f else 0) he

omit [MeasurableSpace Ω] in
/-- The weight of a path translated by a lattice vector is unchanged. -/
public theorem torus_weight_add (J : Set ℝ) {X X' : Path} {a : Plane} (ha : a ∈ lattice l)
    (h : ∀ r, X' r = X r + a) (ω : Ω) :
    weight η d v ξ J X' ω = weight η d v ξ J X ω := by
  simp only [weight, torus_profile_add η J ha h]

/-- **Lattice invariance of the kernel** for any measurable active set:
`K^I_{s,t}(x + a, y + a) = K^I_{s,t}(x, y)` for `a ∈ lℤ²`. -/
public theorem torus_kernel_add_diag (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (x y : Plane) {a : Plane} (ha : a ∈ lattice l) (ω : Ω) :
    transitionKernel η d v ξ I s t (x + a) (y + a) ω = transitionKernel η d v ξ I s t x y ω := by
  have hw : Measurable fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) :=
    ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv hl
      hξ (hI.inter measurableSet_Icc) ((Metric.isBounded_Icc s t).subset inter_subset_right) ω)
  have hb (x y : Plane) : Measurable (bridgePath s t x y) :=
    (Foundations.Measurability.measurable_bridgePath s t).comp
      (f := fun b : C(unitInterval, Plane) => ((x, y), b)) measurable_prodMk_left
  rw [transitionKernel, transitionKernel, bridge, bridge, lintegral_map hw (hb _ _),
    lintegral_map hw (hb _ _), add_sub_add_right_eq_sub]
  congr 1
  refine lintegral_congr fun b => ?_
  rw [torus_weight_add η _ ha (torus_bridgePath_add s t x y a b)]

end KPZ.SHF
