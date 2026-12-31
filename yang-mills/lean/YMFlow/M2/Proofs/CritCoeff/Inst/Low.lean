module

public import YMFlow.M2.Proofs.CritCoeff.Inst.Compare
public import YMFlow.M2.Proofs.CritCoeff.Lat.FlatEx
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Critical.Critical07

/-!
# The flat lower bound from x.critfield

The lower bounds of the second derivative at `V = 1`, `U = 1` (x.critfield) are the lower bounds of the flat form on
`ℤ⁴` and on the tori, with one constant.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {h : Lib.Critical.SUFacts N c₁}
  {W0 : LocalAction N c Cj} {D : Lib.Critical.JetC K h}

theorem region_one_Z {r : ℝ} (hr : 0 ≤ r) (h : Lib.Critical.SUFacts N c₁) : InLaplaceRegionZ K r (1 : Field ℤ (SU N)) :=
  ⟨fun _ _ => rfl, fun e _ => (absSU_one_le h e).trans hr⟩

theorem region_one_T {L : ℕ+} {r : ℝ} (hr : 0 ≤ r) (h : Lib.Critical.SUFacts N c₁) :
    InLaplaceRegionT K r (1 : Field (Torus L) (SU N)) :=
  ⟨fun _ _ => rfl, fun e _ => (absSU_one_le h e).trans hr⟩

/-- The lower bound for finitely supported vectors, with sums over finite sets. -/
theorem hessGe_sets {b : ℕ} {H : FreeLinkZ b N → FreeLinkZ b N → ℝ} {cH : ℝ} (hH : HessGe H cH)
    (s : Finset (FreeLinkZ b N)) (x : FreeLinkZ b N → ℝ) :
    cH * ∑ p ∈ s, x p ^ 2 ≤ ∑ p ∈ s, ∑ q ∈ s, x p * H p q * x q := by
  classical
  have h1 := hH (Finsupp.indicator s fun p _ => x p)
  have hsub := Finsupp.support_indicator_subset s fun p _ => x p
  have hv : ∀ p ∈ s, (Finsupp.indicator s fun p _ => x p) p = x p := fun p hp => Finsupp.indicator_of_mem hp _
  rw [Finsupp.sum_of_support_subset _ hsub _ fun p _ => by norm_num,
    Finsupp.sum_of_support_subset _ hsub _ fun p _ => by simp] at h1
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
  · exact congrArg (cH * ·) (Finset.sum_congr rfl fun p hp => by rw [hv p hp])
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finsupp.sum_of_support_subset _ hsub _ fun p _ => by simp]
    exact Finset.sum_congr rfl fun q hq => by rw [hv p hp, hv q hq]

theorem hessGeT_sets {b : ℕ} {L : ℕ+} {H : Matrix (FreeLinkT b L N) (FreeLinkT b L N) ℝ} {cH : ℝ} (hH : HessGeT H cH)
    (s : Finset (FreeLinkT b L N)) (x : FreeLinkT b L N → ℝ) :
    cH * ∑ p ∈ s, x p ^ 2 ≤ ∑ p ∈ s, ∑ q ∈ s, x p * H p q * x q := by
  classical
  refine (le_of_eq ?_).trans ((hH fun p => if p ∈ s then x p else 0).trans (le_of_eq ?_))
  · refine congrArg (cH * ·) ?_
    rw [← Finset.sum_subset (Finset.subset_univ s) fun p _ hp => by rw [if_neg hp]; norm_num]
    exact Finset.sum_congr rfl fun p hp => by rw [if_pos hp]
  · rw [← Finset.sum_subset (Finset.subset_univ s) fun p _ hp => by
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg hp, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_subset (Finset.subset_univ s) fun q _ hq => by rw [if_neg hq, mul_zero]]
    exact Finset.sum_congr rfl fun q hq => by rw [if_pos hp, if_pos hq]

theorem low_Z {cH : ℝ} (hH : HessGe (critHessZ K W0 1 1) cH) : FlatLow K W0.toLocalTerms D (Lib.Critical.LZ K) cH := fun s x => by
  refine (hessGe_sets hH s x).trans (le_of_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_))
  have h1 : critHessZ K W0 1 1 p q = H0 K W0.toLocalTerms D (Lib.Critical.LZ K) p q := lcH_flat (Lib.Critical.LZ K) (Lib.Critical.phiOf_Z W0 D) p q
  rw [h1]

theorem low_T {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) {cH : ℝ}
    (hH : HessGeT (critHessT K W0 (1 : Field (Torus Lc) (SU N)) (1 : Field (Torus Lf) (SU N))) cH) :
    FlatLow K W0.toLocalTerms D (Lib.Critical.LT K Lc Lf hL) cH := fun s x => by
  refine (hessGeT_sets hH s x).trans (le_of_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_))
  have h1 : critHessT K W0 (1 : Field (Torus Lc) (SU N)) (1 : Field (Torus Lf) (SU N)) p q =
      H0 K W0.toLocalTerms D (Lib.Critical.LT K Lc Lf hL) p q :=
    (Lib.Critical.lcH_T hL 1 1 p q).trans (lcH_flat (Lib.Critical.LT K Lc Lf hL) (Lib.Critical.phiOf_T W0 D hL) p q)
  rw [h1]

end YMFlow.M2.Proofs.CritCoeff
