module

public import SigmaModel.Proofs.Bg.Process.Polynomial.LinearPolynomialFlow
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# LinearPolynomialHeat

Stone–Weierstrass extension of the free polynomial flow used at L224–L226.

-/

public section

open MvPolynomial Set
open scoped NNReal

namespace SigmaModel.Bg

noncomputable section

namespace PolynomialHeat

variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
variable {K : Set (κ → ℝ)} [CompactSpace K]
variable {A : τ → (κ → ℝ) →L[ℝ] (κ → ℝ)}
variable (hK : ∀ i (t : ℝ) x, x ∈ K → NormedSpace.exp (t • A i) x ∈ K)

omit [Fintype κ] [DecidableEq κ] in
private theorem dense_evalAlg : DenseRange (evalAlg K) := by
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (evalAlg K).range (by
      intro x y hxy
      have hv : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      refine ⟨_, ⟨evalAlg K (X i), ⟨_, rfl⟩, rfl⟩, ?_⟩
      simpa [linearHeatEval] using hi)
  change Dense ((evalAlg K).range : Set C(K, ℝ))
  rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, h]
  rfl

variable {u : MvPolynomial κ ℝ → ℝ → C(K, ℝ)}
variable (h0 : ∀ p, u p 0 = evalAlg K p)
variable (hu : ∀ p, IsDegreeOrbit A p.totalDegree (u p))

include hK h0 hu in
private theorem orbit_add (p q : MvPolynomial κ ℝ) (t : ℝ) :
    u (p + q) t = u p t + u q t := by
  have he := degreeOrbit_unique hK ((hu (p + q)).mono (totalDegree_add p q))
    (((hu p).mono (le_max_left _ _)).add ((hu q).mono (le_max_right _ _)))
    (by simp only [h0, map_add])
  exact congrFun he t

include hK h0 hu in
private theorem orbit_smul (c : ℝ) (p : MvPolynomial κ ℝ) (t : ℝ) :
    u (c • p) t = c • u p t := by
  have he := degreeOrbit_unique hK ((hu (c • p)).mono (totalDegree_smul_le c p))
    ((hu p).smul c) (by simp only [h0, map_smul])
  exact congrFun he t

omit [Fintype κ] [DecidableEq κ] in
private theorem ext_on_polynomials {P Q : C(K, ℝ) →L[ℝ] C(K, ℝ)}
    (h : ∀ p, P (evalAlg K p) = Q (evalAlg K p)) : P = Q := by
  apply ContinuousLinearMap.ext
  intro f
  exact dense_evalAlg.induction_on f (isClosed_eq P.continuous Q.continuous) h

omit [Fintype κ] [DecidableEq κ] in
private theorem positive_of_contractive_unital (B : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hn : ‖B‖ ≤ 1) (h1 : B 1 = 1) (f : C(K, ℝ)) (hf : ∀ x, 0 ≤ f x) (x : K) :
    0 ≤ B f x := by
  let g := ‖f‖ • (1 : C(K, ℝ)) - f
  have hg : ‖g‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro y
    simp only [g, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, Real.norm_eq_abs]
    have hy : f y ≤ ‖f‖ := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm f y)
    exact abs_le.2 ⟨(neg_nonpos.2 (norm_nonneg f)).trans (sub_nonneg.2 hy), sub_le_self _ (hf y)⟩
  have hBg : B g x ≤ ‖f‖ := (le_abs_self _).trans
    ((ContinuousMap.norm_coe_le_norm _ _).trans
      ((by simpa only [one_mul] using B.le_of_opNorm_le hn g : ‖B g‖ ≤ ‖g‖).trans hg))
  have he : B g x = ‖f‖ - B f x := by
    simp [g, map_sub, map_smul, h1, ContinuousMap.smul_apply, smul_eq_mul]
  exact (sub_le_self_iff _).1 (he ▸ hBg)

include hu in
private theorem extension_continuous (P : ℝ≥0 → C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hn : ∀ t, ‖P t‖ ≤ 1) (hP : ∀ t p, P t (evalAlg K p) = u p t)
    (f : C(K, ℝ)) : Continuous fun t => P t f := by
  apply continuous_of_uniform_approx_of_continuous
  intro s hs
  obtain ⟨ε, hε, hdist⟩ := Metric.mem_uniformity_dist.1 hs
  obtain ⟨p, hp⟩ := (dense_evalAlg (K := K)).exists_dist_lt f hε
  refine ⟨fun t : ℝ≥0 => u p t, (hu p).continuous.comp continuous_subtype_val, fun t => ?_⟩
  apply hdist
  change dist (P t f) (u p t) < ε
  rw [← hP, dist_eq_norm, ← map_sub]
  have h := (P t).le_of_opNorm_le (hn t) (f - evalAlg K p)
  exact (by simpa only [one_mul] using h : ‖P t (f - evalAlg K p)‖ ≤ ‖f - evalAlg K p‖).trans_lt
    (by simpa only [dist_eq_norm] using hp)

include hK h0 hu in
omit [CompactSpace K] in
private theorem extension_orbit (P : ℝ≥0 → C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hP : ∀ t p, P t (evalAlg K p) = u p t) (p : MvPolynomial κ ℝ) :
    ∃ q : ℝ → MvPolynomial κ ℝ, q 0 = p ∧
      (∀ t : ℝ≥0, P t (evalAlg K p) = evalAlg K (q t)) ∧
      ∀ t, (q t).totalDegree ≤ p.totalDegree ∧
        HasDerivAt (fun s => evalAlg K (q s)) (evalAlg K (generator A (q t))) t := by
  classical
  choose r hr he hd using hu p
  let q := fun t : ℝ => if t = 0 then p else r t
  have hq (t : ℝ) : evalAlg K (q t) = u p t := by
    by_cases ht : t = 0
    · simp [q, ht, h0]
    · simpa [q, ht] using (he t).symm
  refine ⟨q, by simp [q], fun t => (hP t p).trans (hq t).symm, fun t => ⟨?_, ?_⟩⟩
  · by_cases ht : t = 0
    · simp [q, ht]
    · simpa [q, ht] using hr t
  · rw [show (fun s => evalAlg K (q s)) = u p from funext hq,
      generator_eq_of_eval_eq hK (q t) (r t) ((hq t).trans (he t))]
    exact hd t

include hK h0 hu in
private theorem extension_feller (P : ℝ≥0 → C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hn : ∀ t, ‖P t‖ ≤ 1) (hP : ∀ t p, P t (evalAlg K p) = u p t) :
    IsProcessFeller P := by
  have h1 (t : ℝ≥0) : P t 1 = 1 := by
    have he := degreeOrbit_unique hK (D := 0) (by simpa using hu (1 : MvPolynomial κ ℝ))
      (one_isDegreeOrbit A) (by simp only [h0, map_one])
    simpa only [map_one] using (hP t (1 : MvPolynomial κ ℝ)).trans (congrFun he t)
  refine ⟨⟨?_, ?_, extension_continuous hu P hn hP⟩, hn,
    fun t => positive_of_contractive_unital (P t) (hn t) (h1 t), h1⟩
  · apply ext_on_polynomials
    intro p
    simpa [h0] using hP 0 p
  · intro s t
    apply ext_on_polynomials
    intro p
    obtain ⟨q, hq, he, _⟩ := hu p t
    have hshift := degreeOrbit_unique hK ((hu q).mono hq) ((hu p).shift (t : ℝ))
      (by simpa [h0] using he.symm)
    rw [mul_apply_eq_comp, hP (s + t) p, hP t p, he, hP s q]
    exact (congrFun hshift (s : ℝ)).symm

end PolynomialHeat

theorem LinearPolynomialHeat.proof : LinearPolynomialHeat.Stmt := by
  intro κ τ _ _ _ K A hcompact
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  intro hK
  have hexists (p : MvPolynomial κ ℝ) :=
    PolynomialHeat.exists_contractive_degreeOrbit hK p.totalDegree p le_rfl
  choose u h0 hu hn _ using hexists
  let core (t : ℝ≥0) : MvPolynomial κ ℝ →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun p => u p t
      map_add' := fun p q => PolynomialHeat.orbit_add hK h0 hu p q t
      map_smul' := fun c p => PolynomialHeat.orbit_smul hK h0 hu c p t }
  let e := (PolynomialHeat.evalAlg K).toLinearMap
  let P (t : ℝ≥0) := (core t).extendOfNorm e
  have hbound (t : ℝ≥0) (p : MvPolynomial κ ℝ) : ‖core t p‖ ≤ 1 * ‖e p‖ := by
    rw [one_mul]
    exact hn p t t.2
  have hP (t : ℝ≥0) (p : MvPolynomial κ ℝ) : P t (PolynomialHeat.evalAlg K p) = u p t :=
    LinearMap.extendOfNorm_eq PolynomialHeat.dense_evalAlg ⟨1, hbound t⟩ p
  have hnorm (t : ℝ≥0) : ‖P t‖ ≤ 1 :=
    LinearMap.opNorm_extendOfNorm_le PolynomialHeat.dense_evalAlg zero_le_one (hbound t)
  refine ⟨P, PolynomialHeat.extension_feller hK h0 hu P hnorm hP, fun p => ?_⟩
  simpa only [PolynomialHeat.evalAlg_apply, PolynomialHeat.generator_apply] using
    PolynomialHeat.extension_orbit hK h0 hu P hP p

end

end SigmaModel.Bg

