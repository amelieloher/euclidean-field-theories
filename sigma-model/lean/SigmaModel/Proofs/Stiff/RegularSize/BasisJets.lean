module

public import SigmaModel.Defs.Compact.Energy

/-! # From coordinate partials to spin jets in RegularSizeEstimate (P2:L2637–2641). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact

/-- Extend a coordinate estimate at a fixed tuple of sites to arbitrary unit
directions. Repeated site labels are allowed. -/
theorem abs_jet_le_of_coordinate {X : Type*} [Fintype X] [DecidableEq X] {n m : ℕ}
    (U : Config X n → ℝ) (q : Config X n) (I : Fin m → X)
    {B : ℝ}
    (h : ∀ J : Fin m → Fin n,
      |jet U q I (fun i => EuclideanSpace.single (J i) 1)| ≤ B)
    (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |jet U q I v| ≤ (n : ℝ)^m * B := by
  classical
  let H := iteratedFDeriv ℝ m (normalizedExtension U) (fun x => (q x : Amb n))
  let s (i : Fin m) (k : Fin n) : X → Amb n := Pi.single (I i) (EuclideanSpace.single k (v i k))
  have he (i : Fin m) : (∑ k, s i k) = Pi.single (I i) (v i) := by
    funext x
    simp only [s, Finset.sum_apply, Pi.single_apply]
    by_cases hx : x = I i
    · subst x
      simp only [ite_true]
      ext k
      simp
    · simp [hx]
  have hs (i : Fin m) (k : Fin n) :
      s i k = (v i k) • Pi.single (I i) (EuclideanSpace.single k 1) := by
    rw [← Pi.single_smul]
    unfold s
    congr 1
    ext j
    by_cases hj : j = k
    · subst j
      simp
    · simp [hj]
  have ht (J : Fin m → Fin n) : |H (fun i => s i (J i))| ≤ B := by
    simp only [hs, H.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
    have hcoeff (i : Fin m) : |v i (J i)| ≤ 1 := by
      have h := PiLp.norm_apply_le (v i) (J i)
      exact (by simpa only [Real.norm_eq_abs] using h : |v i (J i)| ≤ ‖v i‖).trans (hv i)
    have hp := Finset.prod_le_one₀ (fun i (_ : i ∈ Finset.univ) => abs_nonneg (v i (J i)))
      (fun i _ => hcoeff i)
    refine (mul_le_mul hp (h J) (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).trans_eq ?_
    rw [one_mul]
  unfold jet
  change |H _| ≤ _
  rw [show (fun i => Pi.single (I i) (v i)) = fun i => ∑ k, s i k from
    funext fun i => (he i).symm, H.map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun J _ => ht J)).trans_eq
    (by simp [nsmul_eq_mul]))

end SigmaModel.RegularSizeEstimate

