module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Regional
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.Lattice

/-!
# Periodicity of the bridge kernel

A common lattice translation leaves the test profile and the heat factor unchanged.
Reindexing the lattice sum permits translating the first endpoint independently.
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.KernelProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}

private theorem bridgePath_add_apply (s t : ℝ) (x y a : Plane)
    (b : C(unitInterval, Plane)) (r : ℝ) :
    bridgePath s t (x + a) (y + a) b r = bridgePath s t x y b r + a := by
  simp only [bridgePath, ContinuousMap.coe_mk, add_sub_add_right_eq_sub]
  abel

private theorem profile_bridge_add (s t : ℝ) (x y : Plane) (a : lattice l)
    (b : C(unitInterval, Plane)) :
    pathProfile η d v l (Icc s t) (bridgePath s t (x + a) (y + a) b) =
      pathProfile η d v l (Icc s t) (bridgePath s t x y b) := by
  have he : pathProfileFun η d v l (Icc s t) (bridgePath s t (x + a) (y + a) b) =
      pathProfileFun η d v l (Icc s t) (bridgePath s t x y b) := by
    funext p
    unfold pathProfileFun
    rw [bridgePath_add_apply, add_sub_right_comm,
      WeightAux.periodize_add_lattice l _ _ a.2]
  classical
  exact congrArg (fun f : ℝ × Plane → ℝ =>
    if h : MemLp f 2 (spaceTimeMeasure l) then h.toLp f else 0) he

theorem transitionKernel_add_diag (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (x y : Plane) (a : lattice l) (ω : Ω) :
    transitionKernel η d v ξ (Icc s t) s t (x + a) (y + a) ω =
      transitionKernel η d v ξ (Icc s t) s t x y ω := by
  rw [kernel_stdBridge hd hv hl hξ, kernel_stdBridge hd hv hl hξ, add_sub_add_right_eq_sub]
  congr 1
  apply lintegral_congr
  intro b
  rw [weight, weight, profile_bridge_add]

omit [MeasurableSpace Ω] in
/-- The torus kernel is periodic in the first endpoint. -/
theorem torusKernel_add_left (s t : ℝ) (x y : Plane) (a : lattice l) (ω : Ω) :
    torusKernel η d v ξ s t (x + a, y) ω = torusKernel η d v ξ s t (x, y) ω := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨(a : Plane) + β, KPZ.add_mem_lattice a.2 β.2⟩
      invFun := fun β => ⟨-(a : Plane) + β, KPZ.add_mem_lattice (WeightAux.neg_mem_lattice a.2) β.2⟩
      left_inv := fun β => Subtype.ext (neg_add_cancel_left _ _)
      right_inv := fun β => Subtype.ext (add_neg_cancel_left _ _) }
  unfold torusKernel
  rw [← e.tsum_eq (fun β => transitionKernel η d v ξ (Icc s t) s t (x + β) y ω)]
  apply tsum_congr
  intro β
  simp only [e, Equiv.coe_fn_mk, add_assoc]

/-- The torus kernel is periodic in the second endpoint. -/
theorem torusKernel_add_right (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (x y : Plane) (a : lattice l) (ω : Ω) :
    torusKernel η d v ξ s t (x, y + a) ω = torusKernel η d v ξ s t (x, y) ω := by
  have he : torusKernel η d v ξ s t (x + a, y + a) ω = torusKernel η d v ξ s t (x, y) ω := by
    unfold torusKernel
    apply tsum_congr
    intro β
    change transitionKernel η d v ξ (Icc s t) s t (x + a + β) (y + a) ω = _
    rw [add_right_comm, transitionKernel_add_diag hd hv hl hξ]
  rw [torusKernel_add_left] at he
  exact he

end KPZ.Foundations.KernelProof
