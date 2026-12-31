module

public import YMFlow.M456.Proofs.GaussianEnergy.Energy
import YMFlow.Lib.Gaussian.PH1

/-!
# x.gaussianenergy, helper: the trace `T(𝔣,𝔣)` of the flat Hessian

`𝔣(x,y) = δ_{x₂y₂} t(x₁)t(y₁)` with `t = curl*1_p` supported in a finite set of links `L`:
`T(𝔣,𝔣) = dim(Lie) (Σ_{e,e'} t(e)C(e,e')t(e'))²`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.GaussianEnergy

open YMFlow

variable {N : ℕ}

theorem flat_supp {p : Plaq ℤ} {L : Finset (Link ℤ)} (ht : ∀ e ∉ L, curlTest p e = 0) :
    SuppIn (L ×ˢ (Finset.univ : Finset (LieIdx N))) (flatHess (N := N) p) := by
  intro x y h
  unfold flatHess at h
  split_ifs at h with hxy
  · refine ⟨Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩, Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩⟩
    · by_contra hx
      exact h (by rw [ht _ hx, zero_mul])
    · by_contra hy
      exact h (by rw [ht _ hy, mul_zero])
  · exact absurd rfl h

theorem flat_inner (C : Kern) (p : Plaq ℤ) (L : Finset (Link ℤ)) (x y : Link ℤ × LieIdx N) :
    ∑ z ∈ L ×ˢ (Finset.univ : Finset (LieIdx N)), ∑ w ∈ L ×ˢ (Finset.univ : Finset (LieIdx N)),
      scalarCov C y z * flatHess p z w * scalarCov C w x =
    if x.2 = y.2 then (∑ e ∈ L, C y.1 e * curlTest p e) * (∑ e ∈ L, curlTest p e * C e x.1) else 0 := by
  simp only [flatHess, Finset.sum_product, scalarCov, mul_ite, ite_mul, mul_zero, zero_mul]
  simp
  by_cases h : x.2 = y.2
  · rw [if_pos h.symm, if_pos h, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [if_neg (Ne.symm h), if_neg h]

theorem flat_outer (p : Plaq ℤ) (H1 H2 : Link ℤ → ℝ) (L : Finset (Link ℤ)) :
    ∑ x ∈ L ×ˢ (Finset.univ : Finset (LieIdx N)), ∑ y ∈ L ×ˢ (Finset.univ : Finset (LieIdx N)),
      flatHess p x y * (if x.2 = y.2 then H1 y.1 * H2 x.1 else 0) =
    (Module.finrank ℝ (Lie N)) * ((∑ e ∈ L, curlTest p e * H2 e) * (∑ e ∈ L, curlTest p e * H1 e)) := by
  simp only [flatHess, Finset.sum_product, mul_ite, ite_mul, mul_zero, zero_mul]
  simp
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e' _ => by ring

/-- `T(𝔣,𝔣) = dim(Lie) (Σ_{e,e' ∈ L} t(e)C(e,e')t(e'))²` (`C` symmetric and bounded). -/
theorem trT_flat {C : Kern} {M : ℝ} (hM : 0 ≤ M) (hCb : ∀ e e', |C e e'| ≤ M)
    {p : Plaq ℤ} {L : Finset (Link ℤ)} (ht : ∀ e ∉ L, curlTest p e = 0) :
    trT (scalarCov C) (flatHess (N := N) p) (flatHess p) =
      (Module.finrank ℝ (Lie N)) * (∑ e ∈ L, ∑ e' ∈ L, curlTest p e * C e e' * curlTest p e') ^ 2 := by
  have hf := flat_supp (N := N) ht
  have hfa := hf.absSummable
  rw [trT_eq_inner (Lib.Gaussian.abs_scalarCov_le hM hCb) hfa hfa, tsum_supp_eq hf (fun x y =>
    ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), scalarCov C y r.1 * flatHess p r.1 r.2 * scalarCov C r.2 x)]
  have hin : ∀ x y : Link ℤ × LieIdx N,
      ∑' r : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), scalarCov C y r.1 * flatHess p r.1 r.2 * scalarCov C r.2 x =
        if x.2 = y.2 then (∑ e ∈ L, C y.1 e * curlTest p e) * (∑ e ∈ L, curlTest p e * C e x.1) else 0 := by
    intro x y
    rw [← flat_inner C p L x y, ← Finset.sum_product']
    refine tsum_eq_sum fun r hr => ?_
    have : flatHess (N := N) p r.1 r.2 = 0 := by
      by_contra h
      exact hr (Finset.mem_product.2 (hf _ _ h))
    rw [this, mul_zero, zero_mul]
  simp only [hin]
  rw [flat_outer p (fun e => ∑ e' ∈ L, C e e' * curlTest p e') (fun e => ∑ e' ∈ L, curlTest p e' * C e' e) L, sq]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ => by ring
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ => by ring

end YMFlow.M456.Proofs.GaussianEnergy
