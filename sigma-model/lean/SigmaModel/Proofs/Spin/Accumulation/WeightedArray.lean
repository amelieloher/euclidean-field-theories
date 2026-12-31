module

public import SigmaModel.Proofs.Spin.Accumulation.Array

/-! Finite weighted arrays for the covariance sum, L3747 and L3774. -/

public section

namespace SigmaModel.SpinAccumulation

noncomputable section

/-- Pointwise multiplication by a scalar weight preserves finite support. -/
@[expose] def weightArray (u : Lattice →₀ ℝ) (w : Lattice → ℝ) : Lattice →₀ ℝ :=
  Finsupp.onFinset u.support (fun x => u x * w x) fun x hx =>
    Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])

theorem weightArray_apply (u : Lattice →₀ ℝ) (w : Lattice → ℝ) (x : Lattice) :
    weightArray u w x = u x * w x := Finsupp.onFinset_apply

theorem weightArray_support (u : Lattice →₀ ℝ) (w : Lattice → ℝ) :
    (weightArray u w).support ⊆ u.support := Finsupp.support_onFinset_subset

theorem weightArray_sum {E : Type} [AddCommMonoid E]
    (u : Lattice →₀ ℝ) (w : Lattice → ℝ) (f : Lattice → ℝ → E)
    (hf : ∀ x, f x 0 = 0) :
    (weightArray u w).sum f = ∑ x ∈ u.support, f x (u x*w x) := by
  rw [Finsupp.sum_of_support_subset _ (weightArray_support u w) f (fun x _ => hf x)]
  simp only [weightArray_apply]

theorem quadratic_weightArray (u : Lattice →₀ ℝ) (w : Lattice → ℝ)
    (V : Lattice → Lattice → ℝ) :
    spinQuadratic V (weightArray u w) =
      spinQuadratic (fun x y => w x*w y*V x y) u := by
  unfold spinQuadratic
  rw [weightArray_sum _ _ _ (fun x => by simp [Finsupp.sum])]
  simp only [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← show (weightArray u w).sum (fun y t => u x*w x*t*V x y) =
    ∑ y ∈ (weightArray u w).support, u x*w x*(weightArray u w y)*V x y from rfl,
    weightArray_sum _ _ _ (fun _ => by simp)]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem mass_zero_iff (u : Lattice →₀ ℝ) : mass u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext x
    have hs := Finset.sum_eq_zero_iff_of_nonneg (s := u.support) (f := fun x => |u x|)
      (fun _ _ => abs_nonneg _)
    by_cases hx : x ∈ u.support
    · exact abs_eq_zero.mp ((hs.mp h) x hx)
    · exact Finsupp.notMem_support_iff.mp hx
  · rintro rfl
    simp [mass,Finsupp.sum]

/-- The common-ancestor estimate extends from unit absolute mass by homogeneity. -/
theorem common_error_bound {n i : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {β : ℝ} {X : TorusChain}
    {D : SpinPredictionData n 1 g b 0} {c A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hc : SpinCovCommon C β X i D c A) (u : Lattice →₀ ℝ) (o : Lattice)
    (hu : u.sum (fun _ a => a) = 0)
    (hanc : ∀ x ∈ u.support, ancestor g 0 x i = o)
    (hrow : ∀ x ∈ u.support, ∀ y ∈ u.support,
      StarLe c o (fun z => predChain g C 0 i x z-predChain g C 0 i y z) R) :
    |spinQuadratic (spinCovError X g b β C (fun x q =>
      spinRankOne (D.eval (X.per (0+i)) i x q))) u| ≤
      mass u^2 * A*(spinNoise (b i)^4*R+spinNoise (b i)^5) := by
  by_cases hz : mass u = 0
  · rw [(mass_zero_iff u).mp hz]
    simp [mass,spinQuadratic,Finsupp.sum]
  have hp : 0 < mass u := lt_of_le_of_ne (mass_nonneg u) (Ne.symm hz)
  let v := weightArray u (fun _ => (mass u)⁻¹)
  have hmass : mass v ≤ 1 := by
    unfold mass
    rw [weightArray_sum _ _ _ (by simp)]
    simp_rw [abs_mul,abs_of_pos (inv_pos.mpr hp),← Finset.sum_mul]
    change mass u*(mass u)⁻¹ ≤ 1
    rw [mul_inv_cancel₀ hz]
  have hv : v.sum (fun _ a => a) = 0 := by
    rw [weightArray_sum _ _ _ (by simp),← Finset.sum_mul]
    change u.sum (fun _ a => a)*(mass u)⁻¹ = 0
    rw [hu,zero_mul]
  have hsub := weightArray_support u (fun _ => (mass u)⁻¹)
  have hd := spinCommonDelta_le (c := c) le_rfl hR i o v hv
    (fun x hx y hy => hrow x (hsub hx) y (hsub hy))
  have h := hc o v hmass (fun x hx => hanc x (hsub hx))
  change |spinQuadratic _ v| ≤ _ at h
  have hg : 0 ≤ spinNoise (b i)^4 := by
    rw [show spinNoise (b i)^4 = (spinNoise (b i)^2)^2 by ring]
    positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hd hg) le_rfl) hA)
  rw [quadratic_weightArray] at h'
  have he (V : Lattice → Lattice → ℝ) :
      spinQuadratic (fun x y => (mass u)⁻¹*(mass u)⁻¹*V x y) u =
        (mass u)⁻¹^2*spinQuadratic V u := by
    simp only [spinQuadratic,Finsupp.sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),inv_pow] at h'
  have h'' := mul_le_mul_of_nonneg_left h' (sq_nonneg (mass u))
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hz),one_mul] at h''
  exact h''.trans_eq (by ring)

end

end SigmaModel.SpinAccumulation
