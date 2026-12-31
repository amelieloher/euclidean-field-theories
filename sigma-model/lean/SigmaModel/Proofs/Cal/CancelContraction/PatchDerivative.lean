module

public import SigmaModel.Proofs.Spin.Contraction.TangentAgreement
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# A patch-local test reads only velocities in its patch, P2:L4932–4938
-/

public section

namespace SigmaModel.CalCancelContraction

open Bg Compact

open Classical in
/-- For a function of the spins in a fixed set, velocities vanish from the derivative
outside that set. The extensions only need to be differentiable at the base point. -/
theorem tangent_derivative_restrict {X E : Type} [Fintype X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : Finset X) (F : Config X n → E) (q : Config X n)
    (hlocal : ∀ q₁ q₂, Set.EqOn q₁ q₂ (A : Set X) → F q₁ = F q₂)
    (hF : DifferentiableAt ℝ (normalizedExtension F) (ambientConfig q))
    (w : X → Amb n) (hw : ∀ x, inner ℝ (q x : Amb n) (w x) = 0) :
    fderiv ℝ (normalizedExtension F) (ambientConfig q) w =
      fderiv ℝ (normalizedExtension F) (ambientConfig q)
        (fun x => if x ∈ A then w x else 0) := by
  classical
  let p := ambientConfig q
  let R : (X → Amb n) →L[ℝ] (X → Amb n) := ContinuousLinearMap.pi fun x =>
    if x ∈ A then ContinuousLinearMap.proj x else 0
  have hR (v : X → Amb n) (x : X) : R v x = if x ∈ A then v x else 0 := by
    change (if x ∈ A then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x else 0)
      v = _
    split <;> rfl
  let k := fun v : X → Amb n => p + R (v - p)
  have hk : HasFDerivAt k R p := by
    convert (R.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).const_add p using 1
    · rfl
    · ext v x
      rfl
  have hkp : k p = p := by simp [k]
  have hG : HasFDerivAt (normalizedExtension F ∘ k)
      ((fderiv ℝ (normalizedExtension F) p).comp R) p := by
    apply HasFDerivAt.comp p _ hk
    rw [hkp]
    exact hF.hasFDerivAt
  have hEq (q' : Config X n) :
      normalizedExtension F (ambientConfig q') =
        (normalizedExtension F ∘ k) (ambientConfig q') := by
    let q'' : Config X n := fun x => if x ∈ A then q' x else q x
    have he : k (ambientConfig q') = ambientConfig q'' := by
      funext x
      change p x + R (ambientConfig q' - p) x = _
      rw [hR]
      by_cases h : x ∈ A
      · simp [h, q'', p, ambientConfig]
      · simp [h, q'', p, ambientConfig]
    rw [Function.comp_apply, he]
    change normalizedExtension F (fun x => (q' x : Amb n)) =
      normalizedExtension F (fun x => (q'' x : Amb n))
    rw [CompactMinimumComparison.normalizedExtension_coe,
      CompactMinimumComparison.normalizedExtension_coe]
    exact hlocal q' q'' fun x hx => (ite_eq_left hx).symm
  rw [SpinContraction.tangent_differential_agreement q w hw _ _ hF hG.differentiableAt hEq,
    hG.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  exact funext (hR w)

end SigmaModel.CalCancelContraction
