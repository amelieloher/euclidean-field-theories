module

public import YMFlow.M1.Proofs.Covariance.GField
public import YMFlow.M1.Proofs.Covariance.Lin
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc10

/-!
# Covariance: finite linear combinations of the coordinates of a Gaussian field
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The combination `Σ_e f_e ⟨t_a, Y_e⟩` of a finitely supported `f`. -/
def gcomb (Y : Ω → Field ℤ (Lie N)) (f : Link ℤ →₀ ℝ) (a : LieIdx N) (ω : Ω) : ℝ :=
  ∑ e ∈ f.support, f e * Lib.Misc.yc Y e a ω

theorem testCoord_finsupp (f : Link ℤ →₀ ℝ) (a : LieIdx N) (X : Field ℤ (Lie N)) :
    Covariance.testCoord ⇑f a X = ∑ e ∈ f.support, f e * inner ℝ (lieBasis N a) (X e) := by
  unfold Covariance.testCoord
  exact tsum_eq_sum fun e he => by rw [Finsupp.notMem_support_iff.1 he, zero_mul]

theorem measurable_gcomb {Y : Ω → Field ℤ (Lie N)} (hY : Measurable Y) (f : Link ℤ →₀ ℝ)
    (a : LieIdx N) : Measurable (gcomb Y f a) := by
  unfold gcomb
  exact Finset.measurable_sum _ fun e _ => (Lib.Misc.measurable_yc hY e a).const_mul _

theorem memLp_gcomb [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) (f : Link ℤ →₀ ℝ) (a : LieIdx N) :
    MemLp (gcomb Y f a) 2 P := by
  unfold gcomb
  have := memLp_finsetSum (μ := P) (p := 2) f.support
    (fun e _ => (Lib.Misc.yc_memLp hY e a).const_mul (f e))
  convert this using 1

/-- The vector of finite combinations of the coordinates of a Gaussian field is Gaussian. -/
theorem gauss_combo [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {l : ℕ} (f : Fin l → Link ℤ →₀ ℝ) :
    ∃ S : Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ, S.PosSemidef ∧
      P.map (fun ω => (WithLp.toLp 2 (fun p : Fin l × LieIdx N => gcomb Y (f p.1) p.2 ω) :
        EuclideanSpace ℝ (Fin l × LieIdx N))) = multivariateGaussian 0 S := by
  classical
  set T : Finset (Link ℤ) := Finset.univ.biUnion fun i => (f i).support with hT
  set es : Fin T.card → Link ℤ := fun j => (T.equivFin.symm j).1 with hes
  obtain ⟨hpsd, hlaw⟩ := hY.2 T.card es
  set A : Matrix (Fin l × LieIdx N) (Fin T.card × LieIdx N) ℝ :=
    fun p q => if p.2 = q.2 then f p.1 (es q.1) else 0 with hA
  have hsum : ∀ (i : Fin l) (a : LieIdx N) (ω : Ω),
      gcomb Y (f i) a ω = ∑ j : Fin T.card, f i (es j) * Lib.Misc.yc Y (es j) a ω := by
    intro i a ω
    have h1 : ∑ j : Fin T.card, f i (es j) * Lib.Misc.yc Y (es j) a ω =
        ∑ e ∈ T, f i e * Lib.Misc.yc Y e a ω := by
      rw [← Finset.sum_coe_sort T (fun e => f i e * Lib.Misc.yc Y e a ω)]
      exact Fintype.sum_equiv T.equivFin.symm _ _ fun j => rfl
    rw [h1]
    unfold gcomb
    refine Finset.sum_subset ?_ fun e he he' => ?_
    · intro e he
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, he⟩
    · rw [Finsupp.notMem_support_iff.1 he', zero_mul]
  have hmap : (fun ω => (WithLp.toLp 2 (fun p : Fin l × LieIdx N => gcomb Y (f p.1) p.2 ω) :
      EuclideanSpace ℝ (Fin l × LieIdx N))) = matCLM A ∘ fun ω => coordVec (Y ω) es := by
    funext ω
    ext p
    simp only [Function.comp_apply, matCLM_apply, Matrix.mulVec, dotProduct, coordVec, hA,
      Fintype.sum_prod_type, hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Lib.Misc.yc]
  refine ⟨A * covMatGen Γ es * Aᵀ, ?_, ?_⟩
  · have h := hpsd.mul_mul_conjTranspose_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · rw [hmap, ← Measure.map_map (matCLM A).continuous.measurable (Lib.Misc.measurable_coordVecC hY.1 es), hlaw,
      map_matCLM_multivariateGaussian hpsd]

end YMFlow.M1.Covariance
