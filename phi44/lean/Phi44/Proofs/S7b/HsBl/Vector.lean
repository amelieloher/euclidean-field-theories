module

public import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The vector-field operator in the covariance formula of paper line 1267.
For a smooth compactly supported scalar test, the weak action of the operator
on its gradient is the gradient of its scalar generator. -/

public section

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.HsBl

variable {X : Type*} [Fintype X] [DecidableEq X]

@[expose] noncomputable def vectorOperator (W : (X → ℝ) → ℝ)
    (v : X → (X → ℝ) → ℝ) (i : X) (z : X → ℝ) : ℝ :=
  scalarOperator W (v i) z + ∑ j, sitePartial i (sitePartial j W) z * v j z

theorem hsOperator_one (W : (X → ℝ) → ℝ) (v : (X → ℝ) → (Fin 1 → X) → ℝ) (z : X → ℝ)
    (i : X) :
    hsOperator W v z (fun _ => i) = vectorOperator W (fun j y => v y (fun _ => j)) i z := by
  have he (j : X) : Function.update (fun _ : Fin 1 => i) 0 j = fun _ => j := by
    funext a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    exact Function.update_self ..
  simp only [hsOperator, vectorOperator, scalarOperator, adjPartial, Fin.sum_univ_one, he]

omit [DecidableEq X] in
theorem sum_fin_one (f : (Fin 1 → X) → ℝ) :
    ∑ I, f I = ∑ i : X, f (fun _ => i) := by
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) X)
  intro I
  congr 1
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

omit [DecidableEq X] in
theorem component_contDiff {v : (X → ℝ) → (Fin 1 → X) → ℝ} (hv : ContDiff ℝ ∞ v) (i : X) :
    ContDiff ℝ ∞ (fun z => v z (fun _ => i)) :=
  (contDiff_apply ℝ ℝ _).comp hv

omit [Fintype X] [DecidableEq X] in
theorem component_compact {v : (X → ℝ) → (Fin 1 → X) → ℝ} (hv : HasCompactSupport v) (i : X) :
    HasCompactSupport (fun z => v z (fun _ => i)) :=
  hv.mono' fun _ hz => subset_tsupport _ fun hz' => hz (congrFun hz' (fun _ => i))

theorem vectorOperator_memLp {W : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)]
    (hW : ContDiff ℝ 2 W) {v : X → (X → ℝ) → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hvc : ∀ i, HasCompactSupport (v i)) (i : X) :
    MemLp (vectorOperator W v i) 2 (gibbsLaw W) := by
  refine (scalar_memLp hW (hv i) (hvc i)).add (memLp_finsetSum _ fun j _ => ?_)
  have hc := (partial_contDiff (partial_contDiff hW (m := 1) (by norm_num) j)
    (m := 0) (by norm_num) i).continuous
  exact (hc.mul (hv j).continuous).memLp_of_hasCompactSupport (hvc j).mul_left

theorem adjPartial_memLp {W g : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)] (hW : ContDiff ℝ 1 W)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (i : X) :
    MemLp (adjPartial W i g) 2 (gibbsLaw W) :=
  (adjPartial_contDiff hW hg (m := 0) (by norm_num) i).continuous.memLp_of_hasCompactSupport
    (adjPartial_compact W hgc i)

theorem scalar_vector_adjoint {W q : (X → ℝ) → ℝ} [IsFiniteMeasure (gibbsLaw W)]
    (hW : ContDiff ℝ 2 W) (hq : ContDiff ℝ ∞ q) (hqc : HasCompactSupport q)
    {v : X → (X → ℝ) → ℝ} (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hvc : ∀ i, HasCompactSupport (v i)) :
    (∑ i, ∫ z, sitePartial i q z * vectorOperator W v i z ∂gibbsLaw W) =
      ∑ i, ∫ z, scalarOperator W q z * adjPartial W i (v i) z ∂gibbsLaw W := by
  have hW₁ : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hp (i : X) := partial_contDiff hq (m := ∞) (by simp) i
  have hp₁ (i : X) : ContDiff ℝ 1 (sitePartial i q) := (hp i).of_le (by simp)
  have hv₁ (i : X) : ContDiff ℝ 1 (v i) := (hv i).of_le (by simp)
  have hl := scalar_contDiff_one hW hq
  have hpLp (i : X) := partial_memLp (W := W) hq hqc i
  have hvLp (i : X) : MemLp (v i) 2 (gibbsLaw W) :=
    (hv i).continuous.memLp_of_hasCompactSupport (hvc i)
  have hL₁ (i : X) : Integrable (fun z => sitePartial i q z * scalarOperator W (v i) z) (gibbsLaw W) :=
    (hpLp i).integrable_mul (scalar_memLp hW (hv i) (hvc i))
  have hL₂ (i : X) : Integrable (fun z => scalarOperator W (sitePartial i q) z * v i z) (gibbsLaw W) :=
    (scalar_memLp hW (hp i) (partial_compact hqc i)).integrable_mul (hvLp i)
  let A (i j : X) (z : X → ℝ) := sitePartial i (sitePartial j W) z
  have hA (i j : X) : Continuous (A i j) :=
    (partial_contDiff (partial_contDiff hW (m := 1) (by norm_num) j)
      (m := 0) (by norm_num) i).continuous
  have hi (i j : X) : Integrable (fun z => sitePartial i q z * (A i j z * v j z)) (gibbsLaw W) :=
    ((hp₁ i).continuous.mul ((hA i j).mul (hv j).continuous)).integrable_of_hasCompactSupport
      (hvc j).mul_left.mul_left
  have hj (i j : X) : Integrable (fun z => (A i j z * sitePartial j q z) * v i z) (gibbsLaw W) :=
    (((hA i j).mul (hp₁ j).continuous).mul (hv i).continuous).integrable_of_hasCompactSupport (hvc i).mul_left
  have hsym (i : X) :
      (∫ z, sitePartial i q z * scalarOperator W (v i) z ∂gibbsLaw W) =
        ∫ z, scalarOperator W (sitePartial i q) z * v i z ∂gibbsLaw W := by
    rw [scalar_integral hW₁ ((hp₁ i).differentiable one_ne_zero) (hv i) (hvc i)
      (hpLp i) (continuous_partial_locallyBounded (hp₁ i))]
    simp_rw [mul_comm (scalarOperator W (sitePartial i q) _)]
    rw [scalar_integral hW₁ ((hv₁ i).differentiable one_ne_zero) (hp i) (partial_compact hqc i)
      (hvLp i) (continuous_partial_locallyBounded (hv₁ i))]
    exact Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  have hAdj (i : X) := adjPartial_integral hW₁ (hl.differentiable one_ne_zero) (hv₁ i)
    (hvc i) i (continuous_partial_locallyBounded hl i)
  have hLeft (i : X) :
      (∫ z, sitePartial i q z * vectorOperator W v i z ∂gibbsLaw W) =
        (∫ z, scalarOperator W (sitePartial i q) z * v i z ∂gibbsLaw W) +
        ∑ j, ∫ z, sitePartial i q z * (A i j z * v j z) ∂gibbsLaw W := by
    simp only [vectorOperator, mul_add, Finset.mul_sum]
    change (∫ z, sitePartial i q z * scalarOperator W (v i) z +
      (∑ j, sitePartial i q z * (A i j z * v j z)) ∂gibbsLaw W) = _
    rw [integral_add (hL₁ i) (integrable_finsetSum _ fun j _ => hi i j),
      integral_finsetSum _ (fun j _ => hi i j), hsym]
  have hRight (i : X) :
      (∫ z, scalarOperator W q z * adjPartial W i (v i) z ∂gibbsLaw W) =
        (∫ z, scalarOperator W (sitePartial i q) z * v i z ∂gibbsLaw W) +
        ∑ j, ∫ z, (A i j z * sitePartial j q z) * v i z ∂gibbsLaw W := by
    rw [hAdj i]
    simp only [partial_scalarOperator hW hq, add_mul, Finset.sum_mul]
    change (∫ z, scalarOperator W (sitePartial i q) z * v i z +
      (∑ j, (A i j z * sitePartial j q z) * v i z) ∂gibbsLaw W) = _
    rw [integral_add (hL₂ i) (integrable_finsetSum _ fun j _ => hj i j),
      integral_finsetSum _ (fun j _ => hj i j)]
  simp only [hLeft, hRight, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    integral_congr_ae (ae_of_all _ fun z => by
      change sitePartial j q z * (A j i z * v i z) = (A i j z * sitePartial j q z) * v i z
      rw [show A j i z = A i j z from congrFun (partial_comm hW j i) z]
      ring)

end Phi44.Proofs.HsBl
