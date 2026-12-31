module

public import SigmaModel.Proofs.Obs.EdgeMap.Inverse
public import SigmaModel.Proofs.Obs.EdgeMap.InputAlgebra

/-! Fixed-side output lift inverse comparison, L978 and L6804. -/

public section

namespace SigmaModel.Tools.EdgeSide

open ObsEdgeMap ObsFold

private theorem edge_product {K J : EdgeOf Lattice → EdgeOf Lattice → ℝ} {c r s : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hK : KernelLe (fun e f => euclNorm (e.1-f.1)) c K r r)
    (hJ : KernelLe (fun e f => euclNorm (e.1-f.1)) c J s s) :
    KernelLe (fun e f => euclNorm (e.1-f.1)) c (kerMul K J) (r*s) (r*s) := by
  have tri (e f k : EdgeOf Lattice) :
      euclNorm (e.1-k.1) ≤ euclNorm (e.1-f.1) + euclNorm (f.1-k.1) := by
    rw [show e.1-k.1 = (e.1-f.1)+(f.1-k.1) by abel]
    exact ObsTorus.euclNorm_add_le _ _
  exact (Bg.KernelProduct.proof (EdgeOf Lattice) (EdgeOf Lattice) (EdgeOf Lattice) ℝ
    _ _ _ c K J r r s s hc hr hr hs hs
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) tri hK hJ).2

private theorem inverse_identity {κ₁ κ₂ : Lattice → ℝ} {β₁ β₂ I₁ I₂ : EdgeCoef} {c B t : ℝ}
    (hc : 0 ≤ c) (h₁ : β₁.IsLift κ₁ c B) (h₂ : β₂.IsLift κ₂ c B)
    (hd : β₁.DistLe β₂ c t)
    (hi₁ : I₁.DistLe 0 c B) (hi₂ : I₂.DistLe 0 c B)
    (he₁ : kerMul (edgeKer β₁) (edgeKer I₁) = kerOne)
    (he₂ : kerMul (edgeKer β₂) (edgeKer I₂) = kerOne) :
    (fun e f => edgeKer I₁ e f - edgeKer I₂ e f) =
      fun e f => -kerMul (kerMul (edgeKer I₁)
        (fun e f => edgeKer β₁ e f - edgeKer β₂ e f)) (edgeKer I₂) e f := by
  have absI₁ := lift_abs hc hi₁
  have absI₂ := lift_abs hc hi₂
  have absβ₁ := lift_abs hc h₁.bound
  have absβ₂ := lift_abs hc h₂.bound
  let D : EdgeOf Lattice → EdgeOf Lattice → ℝ :=
    fun e f => edgeKer β₁ e f - edgeKer β₂ e f
  have absD : AbsBound D := AbsBound.of_weighted hc
    (fun _ _ => Real.sqrt_nonneg _) (edgeKer_kernelLe hd)
  have hl := inverse_left_of_symmetric absβ₁ absI₁ (lift_symmetric h₁) he₁
  have hs : edgeKer β₁ = fun e f => edgeKer β₂ e f + D e f := by
    funext e f
    dsimp [D]
    ring
  exact ObsDifference.resolvent_difference absβ₁ absβ₂ absI₁ absI₂ absD hl he₂ hs

/-- The two bounded inverse kernels satisfy the resolvent estimate at the lift rate. -/
theorem inverse_diff {κ₁ κ₂ : Lattice → ℝ} {β₁ β₂ I₁ I₂ : EdgeCoef} {c B t : ℝ}
    (hc : 0 < c) (hB : 0 < B)
    (h₁ : β₁.IsLift κ₁ c B) (h₂ : β₂.IsLift κ₂ c B)
    (hd : β₁.DistLe β₂ c t)
    (hi₁ : I₁.DistLe 0 c B) (hi₂ : I₂.DistLe 0 c B)
    (he₁ : kerMul (edgeKer β₁) (edgeKer I₁) = kerOne)
    (he₂ : kerMul (edgeKer β₂) (edgeKer I₂) = kerOne) :
    KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c
      (fun e f => edgeKer I₁ e f - edgeKer I₂ e f) (B^2*t) (B^2*t) := by
  have ht : 0 ≤ t := by simpa using hd ∅
  rw [inverse_identity hc.le h₁ h₂ hd hi₁ hi₂ he₁ he₂]
  have h := edge_product hc.le (mul_nonneg hB.le ht) hB.le
    (edge_product hc.le hB.le ht (lift_kernel_bound hi₁) (edgeKer_kernelLe hd))
    (lift_kernel_bound hi₂)
  simpa only [Bg.KernelBound, norm_neg, show B*t*B = B^2*t by ring] using h

end SigmaModel.Tools.EdgeSide
