module

public import KPZ.Statements.Foundations.Noise
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Sanity

/-!
# Moments of products of weights

The Gaussian Laplace transform and the covariance of the profiles give
Section 8.3. The time integrals are over the intersections of the active sets.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

private theorem ae_eval_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {ι : Type*} (s : Finset ι) (f : ι → NoiseSpace l) :
    ξ (∑ i ∈ s, f i) =ᵐ[P] fun ω => ∑ i ∈ s, ξ (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω h
      simp only [one_smul, add_zero, one_mul] at h
      linarith
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [hξ.ae_eval_smul_add 1 (f i) (∑ j ∈ s, f j), ih] with ω hadd hsum
      simpa only [one_smul, one_mul, hsum] using hadd

private theorem sum_symmetric {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] (g : ι → ι → ℝ) (hg : ∀ i j, g i j = g j i) :
    (∑ i, ∑ j, g i j) = (∑ i, g i i) + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, g i j := by
  classical
  have hrow (i : ι) : (∑ j, g i j) =
      g i i + (∑ j, if i < j then g i j else 0) + ∑ j, if j < i then g i j else 0 := by
    have hg' (j : ι) : g i j =
        (if j = i then g i i else 0) + (if i < j then g i j else 0) +
          (if j < i then g i j else 0) := by
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h.ne, h, h.not_gt]
      · simp
      · simp [h.ne', h, h.not_gt]
    calc
      _ = ∑ j, ((if j = i then g i i else 0) + (if i < j then g i j else 0) +
          (if j < i then g i j else 0)) := Finset.sum_congr rfl fun j _ => hg' j
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hswap : (∑ i, ∑ j, if j < i then g i j else 0) =
      ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hg j i]
  simp_rw [hrow, Finset.sum_add_distrib, hswap]
  have hIoi (i : ι) : (∑ j, if i < j then g i j else 0) = ∑ j ∈ Finset.Ioi i, g i j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp
  simp_rw [hIoi]
  ring

theorem moments : Moments.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ n I hIm hIf X
  classical
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let f (i : Fin n) := pathProfile η d v l (I i) (X i)
  let c (i : Fin n) := pairPotential η d v 0 * (volume (I i)).toReal
  let a := ∑ i, c i / 2
  have hdiag (i : Fin n) : ⟪f i, f i⟫_ℝ = c i := by
    rw [Profile.inner_profile η hd hv hl (hIm i) (hIf i) (hIm i) (hIf i)]
    simp only [Set.inter_self, sub_self, setIntegral_const, smul_eq_mul, measureReal_def,
      periodize_pairPotential_zero η v hd hdl, c, mul_comm]
  have hcross (i j : Fin n) :
      ⟪f i, f j⟫_ℝ = ∫ r in I i ∩ I j, periodize l (pairPotential η d v) (X i r - X j r) :=
    Profile.inner_profile η hd hv hl (hIm i) (hIf i) (hIm j) (hIf j) (X i) (X j)
  have hvariance : ‖∑ i, f i‖ ^ 2 / 2 - a =
      ∑ i, ∑ j ∈ Finset.Ioi i,
        ∫ r in I i ∩ I j, periodize l (pairPotential η d v) (X i r - X j r) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    rw [sum_symmetric _ (fun i j => real_inner_comm _ _)]
    simp_rw [hdiag, hcross]
    rw [show a = (∑ i, c i) / 2 from (Finset.sum_div _ _ _).symm]
    ring
  have he :
      (fun ω => ∏ i, weight η d v ξ (I i) (X i) ω) =ᵐ[P]
        fun ω => Real.exp (-a) * Real.exp (ξ (∑ i, f i) ω) := by
    filter_upwards [ae_eval_sum hξ Finset.univ f] with ω hω
    simp only [weight, ← Real.exp_sum, ← Real.exp_add, hω, f, a, c, Finset.sum_sub_distrib]
    ring_nf
  have hint := (hξ.integrable_exp_eval (∑ i, f i)).const_mul (Real.exp (-a))
  refine ⟨hint.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, hξ.integral_exp_eval, ← Real.exp_add,
    add_comm, ← sub_eq_add_neg, hvariance]

end KPZ.Foundations
