module

public import SigmaModel.Proofs.Screen.PairScore.Variance
public import SigmaModel.Proofs.Screen.PairScore.Scale
public import SigmaModel.Proofs.Cost.PathLength.Rotations
import SigmaModel.Proofs.Tools.SphereBasics.Fibres
import SigmaModel.Proofs.Tools.SphereBasics.Box
import Mathlib.Tactic.Positivity

/-! The averaged score variance and rotation norm bounds, L5952–L5960. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenPairScore

open FormCalc Bg CostPathLength PathGeometry

variable {n t w : ℕ}

/-- The conditional score uses the prescribed exterior field after gluing. -/
theorem box_score_glue (β : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ)
    (η : Config (Site t w) n) (q : Config X n) :
    screenBoxScore β X A f (glue X q η) =
      rotScore β (bondCount (Subtype.val : X → Site t w)) (exteriorField X η)
        (fun x => f x) A (ambient q) := by
  have he : exteriorField X (glue X q η) = exteriorField X η := by
    funext x
    unfold exteriorField
    apply Finset.sum_congr rfl
    intro i _
    congr 1 <;> split <;> simp [glue, *]
  have hr : X.restrict (glue X q η) = q := by
    funext x
    simp [glue, x.property]
  rw [screenBoxScore, he, hr]

theorem rotation_skew_clm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) :
    SpinSkew (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A) := by
  have hs : star A = -A := by
    change A.conjTranspose = -A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have h := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) A
  rw [hs, map_neg, ContinuousLinearMap.star_eq_adjoint] at h
  intro u v
  rw [← ContinuousLinearMap.adjoint_inner_right, ← h]
  simp

theorem plane_rotation_norm (A : Fin n × Fin n) (hA : A ∈ planes n) (q : Sph n) :
    ‖Matrix.toEuclideanLin (planeGen A.1 A.2) (q : Amb n)‖ ≤ 1 := by
  have hskew := plane_skew A.1 A.2
  have hn := plane_norm A.1 A.2 (Finset.mem_filter.mp hA).2
  have h := (LabelBasis.proof Unit n).2.2.2 _ (q : Amb n) hskew
  rw [hn, mem_sphere_zero_iff_norm.mp q.property] at h
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (planeGen A.1 A.2) (q : Amb n))]

/-- The squared score under a fixed exterior is bounded by its bond Dirichlet sum. -/
theorem box_variance (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (X : Finset (Site t w))
    (η : Config (Site t w) n) (A : Fin n × Fin n) (hA : A ∈ planes n)
    (f : Site t w → ℝ) (hf : ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0) :
    (∫ q, screenBoxScore β X (planeGen A.1 A.2) f (glue X q η) ^ 2
        ∂condLaw β X η) ≤ β/2 *
      ∑ x : X, ∑ y : X, bondCount Subtype.val x y * (f x - f y)^2 := by
  let c := bondCount (Subtype.val : X → Site t w)
  let g := exteriorField X η
  let F := fun x : X => f x
  let R := planeGen A.1 A.2
  let R' := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) R
  have hR : R.transpose = -R := plane_skew _ _
  have hg (x : X) : F x = 0 ∨ g x = 0 := by
    by_cases h : f x = 0
    · exact Or.inl h
    right
    have hp (i : Fin 2) : x.val + step t w i ∈ X := by
      by_contra hn
      exact h (hf x ⟨_, hn, dist_step_le (x.val,i)⟩)
    have hm (i : Fin 2) : x.val - step t w i ∈ X := by
      by_contra hn
      have ht := dist_step_le (x.val - step t w i,i)
      simp only [sub_add_cancel] at ht
      exact h (hf x ⟨_, hn, (dist_comm _ _).trans_le ht⟩)
    simp [g, exteriorField, hp, hm]
  obtain ⟨C,hC⟩ := (LawInstances.proof n t w hn β).1 X η
  have hν : condLaw β X η = expLaw (fun u => pairPotential β c g u + C) := by
    simpa [c,g] using hC (fun _ => 0) continuous_const
  let ν := condLaw β X η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β X η
  have hi := score_variance_identity (ι := X) hn β c g C R R' (fun _ => rfl)
    (rotation_skew_clm hR) F hg
  dsimp only at hi
  rw [← hν] at hi
  simp_rw [box_score_glue]
  rw [hi]
  let K := β/2 * ∑ x : X, ∑ y : X, c x y * (F x - F y)^2
  have hc (q : Config X n) : β/2 * ∑ x : X, ∑ y : X, c x y * (F x - F y)^2 *
      ⟪R' (q x : Amb n), R' (q y : Amb n)⟫_ℝ ≤ K := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    apply mul_le_of_le_one_right (mul_nonneg (Tools.bondCount_nonneg _ _ _) (sq_nonneg _))
    have h1 : ‖R' (q x : Amb n)‖ ≤ 1 := plane_rotation_norm A hA (q x)
    have h2 : ‖R' (q y : Amb n)‖ ≤ 1 := plane_rotation_norm A hA (q y)
    exact (real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
  have hcont : Continuous fun q : Config X n =>
      β/2 * ∑ x : X, ∑ y : X, c x y * (F x - F y)^2 *
        ⟪R' (q x : Amb n), R' (q y : Amb n)⟫_ℝ := by
    have hr (x : X) : Continuous fun q : Config X n => R' (q x : Amb n) :=
      R'.continuous.comp (continuous_subtype_val.comp (continuous_apply x))
    have hxy (x y : X) := (hr x).inner (𝕜 := ℝ) (hr y)
    fun_prop
  calc
    _ ≤ ∫ _ : Config X n, K ∂ν :=
      integral_mono (Tools.integrable_continuous_config hcont) (integrable_const _) hc
    _ = _ := by simp [ν,K,c,F]

/-- Average the variance bound over the original Gibbs law. -/
theorem averaged_variance (hn : 0 < n) {β : ℝ} (hβ : 0 < β) (X : Finset (Site t w))
    (A : Fin n × Fin n) (hA : A ∈ planes n)
    (f : Site t w → ℝ) (hf : ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) :
    (∫ q, screenBoxScore β X (planeGen A.1 A.2) f q ^ 2 ∂μ) ≤
      β/2 * ∑ x : X, ∑ y : X, bondCount Subtype.val x y * (f x - f y)^2 := by
  let S := screenBoxScore β X (planeGen A.1 A.2) f
  have hc : Continuous fun q => S q ^ 2 := (box_score_continuous β X _ f).pow 2
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun q => S q^2) μ :=
    Integrable.of_bound hc.aestronglyMeasurable B (.of_forall fun q => hB q (Set.mem_univ _))
  have h := (CondLawFubini.proof n t w hn β μ X hμ ℝ (fun q => S q ^ 2) hi).2
  rw [← h.2]
  calc
    _ ≤ ∫ _ : Config (Site t w) n, β/2 *
        ∑ x : X, ∑ y : X, bondCount Subtype.val x y * (f x - f y)^2 ∂μ :=
      integral_mono h.1 (integrable_const _) (fun η => box_variance hn hβ X η A hA f hf)
    _ = _ := by simp

end SigmaModel.ScreenPairScore
