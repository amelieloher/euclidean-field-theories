module

public import YMFlow.M2.Proofs.Remainder.PChain
import YMFlow.Lib.Taylor.Taylor12

/-!
# The derivative of a term read at a periodic field is the sum over the lifts

`D^k(g ∘ per)(A)[X_i at e_i] = Σ_{r : Fin k → Z} D^k g(per A)[pDir at r]` by the chain rule for the linear map
`pM` and multilinearity; the terms with a zero direction (a choice not above `e_i`) vanish, and so do the
terms of `Σ_{lifts}` with a link outside `Z`; the two sums agree.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- `u ↦ Σ_l u_l δ_{(l, r l)}` in the enumeration of the pairs. -/
def pN (Z : Finset (Link ℤ)) {k : ℕ} (r : Fin k → Z) :
    (Fin k → ℝ) →L[ℝ] (Fin (Fintype.card (Fin k × Z)) → ℝ) :=
  ∑ l, (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ).smulRight
    (Pi.single ((pEnum Z).symm (l, r l)) 1)

theorem pN_apply (Z : Finset (Link ℤ)) {k : ℕ} (r : Fin k → Z) (u : Fin k → ℝ) (m) :
    pN Z r u m = ∑ l, if m = (pEnum Z).symm (l, r l) then u l else 0 := by
  simp only [pN, sum_apply, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem pN_single (Z : Finset (Link ℤ)) {k : ℕ} (r : Fin k → Z) (l : Fin k) :
    pN Z r (Pi.single l 1) = Pi.single ((pEnum Z).symm (l, r l)) 1 := by
  funext m
  rw [pN_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem pM_single (Z : Finset (Link ℤ)) {k : ℕ} (l : Fin k) :
    pM Z (Pi.single l 1 : Fin k → ℝ) = ∑ z : Z, Pi.single ((pEnum Z).symm (l, z)) 1 := by
  funext m
  simp only [pM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Finset.sum_apply,
    Pi.single_apply]
  rw [Fintype.sum_eq_single (pEnum Z m).2 fun z hz => if_neg fun h => hz (by
    rw [h, Equiv.apply_symm_apply])]
  by_cases h : (pEnum Z m).1 = l
  · rw [if_pos h, if_pos]
    rw [← h, Prod.mk.eta, Equiv.symm_apply_apply]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [h', Equiv.apply_symm_apply]

theorem pG_comp_pN (g : Field ℤ (Lie N) → ℝ) (Z : Finset (Link ℤ)) (A : Field (Torus L) (Lie N))
    {k : ℕ} (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N) (r : Fin k → Z) :
    (fun u : Fin k → ℝ => g (periodic L A + ∑ l, u l • atLink (r l).1 (pDir Z es Xs (l, r l)))) =
      pG Z es Xs g A ∘ pN Z r := by
  funext u
  simp only [Function.comp_apply, pG, pN_apply]
  congr 2
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_ite_eq' ((pEnum Z).symm (l, r l))]
  simp only [Equiv.apply_symm_apply]

/-- The chain rule and the expansion. -/
theorem dirDeriv_periodic_sum {n : ℕ} (g : Field ℤ (Lie N) → ℝ) (Z : Finset (Link ℤ))
    (hdep : DependsOn g (Z : Set (Link ℤ))) (hsm : SmoothSlices n g) (A : Field (Torus L) (Lie N))
    {k : ℕ} (es : Fin k → Link (Torus L)) (Xs : Fin k → Lie N) (hk : k ≤ n) :
    dirDeriv (fun A' => g (periodic L A')) A es Xs =
      ∑ r : Fin k → Z, dirDeriv g (periodic L A) (fun l => (r l).1)
        (fun l => pDir Z es Xs (l, r l)) := by
  classical
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hk
  show iteratedFDeriv ℝ k (fun t : Fin k → ℝ => g (periodic L (A + ∑ i, t i • atLink (es i) (Xs i))))
    0 (fun i => Pi.single i 1) = _
  rw [torusSlice_eq g Z hdep, (pM Z).iteratedFDeriv_comp_right (f := pG Z es Xs g A) (hsm _ _ _ _) 0 hk',
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  simp only [pM_single]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  show _ = iteratedFDeriv ℝ k (fun u : Fin k → ℝ => g (periodic L A +
    ∑ l, u l • atLink (r l).1 (pDir Z es Xs (l, r l)))) 0 (fun i => Pi.single i 1)
  rw [pG_comp_pN, (pN Z r).iteratedFDeriv_comp_right (f := pG Z es Xs g A) (hsm _ _ _ _) 0 hk',
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  simp only [pN_single]

/-- A derivative with a zero direction vanishes. -/
theorem dirDeriv_eq_zero_of_dir {n : ℕ} (g : Field ℤ (Lie N) → ℝ) (hsm : SmoothSlices n g)
    (B : Field ℤ (Lie N)) {k : ℕ} (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (hk : k ≤ n)
    (l : Fin k) (hl : Xs l = 0) : dirDeriv g B es Xs = 0 := by
  refine Lib.Taylor.iteratedFDeriv_units_eq_zero _ l (fun t => ?_)
    ((hsm k B es Xs).contDiffAt.of_le (by exact_mod_cast hk))
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = l
  · subst h
    simp [hl, atLink]
  · rw [Function.update_of_ne h]

/-- A derivative at a link outside the support vanishes. -/
theorem dirDeriv_eq_zero_of_not_mem {n : ℕ} (g : Field ℤ (Lie N) → ℝ) (Z : Finset (Link ℤ))
    (hdep : DependsOn g (Z : Set (Link ℤ))) (hsm : SmoothSlices n g) (B : Field ℤ (Lie N)) {k : ℕ}
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) (hk : k ≤ n) (l : Fin k) (hl : es l ∉ Z) :
    dirDeriv g B es Xs = 0 := by
  refine Lib.Taylor.iteratedFDeriv_units_eq_zero _ l (fun t => hdep _ _ fun f hf => ?_)
    ((hsm k B es Xs).contDiffAt.of_le (by exact_mod_cast hk))
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = l
  · subst h
    have hne : f ≠ es i := fun h' => hl (h' ▸ hf)
    simp [atLink, hne]
  · rw [Function.update_of_ne h]

end YMFlow.M2.Proofs.Remainder
