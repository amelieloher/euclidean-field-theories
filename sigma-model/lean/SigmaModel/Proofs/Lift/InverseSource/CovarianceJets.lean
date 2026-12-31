module

public import SigmaModel.Proofs.Lift.GaussianCompare.Root
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Tools.Jet.Conversions
public import SigmaModel.Proofs.Bg.Gauss.Charts.Difference

/-!
# Uniform jets of finite covariance polynomials

For the comparison in L4036–L4039, the finite inverse-root polynomial
has bounded jets on a fixed contraction ball, uniformly in its truncation degree.
-/

public section

namespace SigmaModel.LiftInverseSource

open LiftFlatScore
open scoped NNReal

noncomputable section

/-- Scalar-coefficient polynomials in a normed algebra have uniform finite jets
on every fixed contraction ball, independent of the truncation degree. -/
theorem finite_series_jets (ρ : ℝ≥0) (hρ : ρ < 1) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
        [CompleteSpace A] (b : ℕ → ℝ) (_hb : ∀ k, ‖b k‖ ≤ 1)
        (N : ℕ) (x : A), ‖x‖₊ ≤ ρ →
        JetAt r (fun y => ∑ k ∈ Finset.range (N + 1), b k • y ^ k) x K := by
  obtain ⟨K, hK, h⟩ := LiftGaussianCompareAnalysis.boundedScalarSeriesJets ρ hρ r
  refine ⟨K, hK, ?_⟩
  intro A _ _ _ _ b hb N x hx
  let c : ℕ → ℝ := fun k => if k < N + 1 then b k else 0
  have hc (k : ℕ) : ‖c k‖ ≤ 1 := by
    by_cases hk : k < N + 1
    · simpa only [c, ite_eq_left hk] using hb k
    · simp only [c, ite_eq_right hk, norm_zero, zero_le_one]
  have he : (FormalMultilinearSeries.ofScalars A c).sum =
      fun y => ∑ k ∈ Finset.range (N + 1), b k • y ^ k := by
    funext y
    unfold FormalMultilinearSeries.sum
    simp only [FormalMultilinearSeries.ofScalars_apply_eq]
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · exact Finset.sum_congr rfl fun k hk => by simp only [c, ite_eq_left (Finset.mem_range.mp hk)]
    · intro k hk
      simp only [c, ite_eq_right (Finset.mem_range.not.mp hk), zero_smul]
  obtain ⟨hs, hj⟩ := h c hc x hx
  rw [he] at hs hj
  exact ⟨hs.of_le (by simp), hj⟩

/-- Uniform jets of the squared inverse-root polynomial in the shifted precision.
The contraction bound is in the norm of the ambient algebra. -/
theorem finite_covariance_jets (ρ : ℝ≥0) (hρ : ρ < 1) (r : ℕ) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
        [CompleteSpace A] (N : ℕ) (x : A), ‖x‖₊ ≤ ρ →
        JetAt r (fun y =>
          (∑ k ∈ Finset.range (N + 1), ((Real.sqrt C)⁻¹ * Bg.invSqrtCoeff k) • y ^ k) *
          (∑ k ∈ Finset.range (N + 1), ((Real.sqrt C)⁻¹ * Bg.invSqrtCoeff k) • y ^ k))
          x K := by
  obtain ⟨K, hK, h⟩ := finite_series_jets ρ hρ r
  refine ⟨1 + 2 ^ r * (‖(Real.sqrt C)⁻¹‖ * K) ^ 2, by positivity, ?_⟩
  intro A _ _ _ _ N x hx
  have hb (k : ℕ) : ‖Bg.invSqrtCoeff k‖ ≤ 1 := by
    obtain ⟨hp, hl⟩ := Bg.InverseSqrtPolynomial.proof.1 k
    rwa [Real.norm_of_nonneg hp.le]
  have hf := (h Bg.invSqrtCoeff hb N x hx).smul (Real.sqrt C)⁻¹
  have he : (fun y : A => (Real.sqrt C)⁻¹ •
      ∑ k ∈ Finset.range (N + 1), Bg.invSqrtCoeff k • y ^ k) =
      fun y => ∑ k ∈ Finset.range (N + 1),
        ((Real.sqrt C)⁻¹ * Bg.invSqrtCoeff k) • y ^ k := by
    funext y
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
  rw [he] at hf
  refine (hf.bilinear hf (ContinuousLinearMap.mul ℝ A)).mono ?_
  have hmul : ‖ContinuousLinearMap.mul ℝ A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro b
    exact norm_mul_le a b
  calc
    _ ≤ 2 ^ r * 1 * (‖(Real.sqrt C)⁻¹‖ * K) * (‖(Real.sqrt C)⁻¹‖ * K) := by gcongr
    _ ≤ _ := by ring_nf; linarith

/-- A uniform comparison of the covariance polynomial along two parameter maps. -/
theorem finite_covariance_compare (ρ : ℝ≥0) (hρ : ρ < 1) (r : ℕ) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
        [CompleteSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
        (N : ℕ) (g h : E → A) (x : E) (T δ : ℝ), 1 ≤ T →
        ‖g x‖₊ ≤ ρ → ‖h x‖₊ ≤ ρ →
        JetAt r g x T → JetAt r h x T → JetAt r (fun y => g y - h y) x δ →
        let F := fun y : A =>
          (∑ k ∈ Finset.range (N + 1), ((Real.sqrt C)⁻¹ * Bg.invSqrtCoeff k) • y ^ k) *
          (∑ k ∈ Finset.range (N + 1), ((Real.sqrt C)⁻¹ * Bg.invSqrtCoeff k) • y ^ k)
        JetAt r (fun y => F (g y) - F (h y)) x (K * T ^ r * δ) := by
  obtain ⟨B, hB, hF⟩ := finite_covariance_jets ρ hρ (r + 1) C
  obtain ⟨J, hJ, hcmp⟩ := Bg.JetNormCompDifference.proof r
  let a := Real.exp 1
  refine ⟨r.factorial * J * (a * B) * (1 + 4 * a) ^ r * a, by positivity, ?_⟩
  intro A E _ _ _ _ _ _ N g h x T δ hT hg₀ hh₀ hg hh hδ F
  have hseg (z : A) (hz : z ∈ segment ℝ (g x) (h x)) : ‖z‖₊ ≤ ρ := by
    have hg' : g x ∈ Metric.closedBall (0 : A) (ρ : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact_mod_cast hg₀
    have hh' : h x ∈ Metric.closedBall (0 : A) (ρ : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact_mod_cast hh₀
    have hz' := (convex_closedBall (0 : A) (ρ : ℝ)).segment_subset hg' hh' hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    exact_mod_cast hz'
  have hjet z (hz : z ∈ segment ℝ (g x) (h x)) :
      ContDiffAt ℝ (r + 1 : ℕ) F z ∧ Bg.jetNorm (r + 1) F z ≤ a * B := by
    have hf := hF N z (hseg z hz)
    exact ⟨hf.smooth, Tools.jetAt_jetNorm_le hf⟩
  have hgval : ‖g x‖ ≤ T := by simpa [norm_iteratedFDeriv_zero] using hg.norm_le 0 (Nat.zero_le _)
  have hhval : ‖h x‖ ≤ T := by simpa [norm_iteratedFDeriv_zero] using hh.norm_le 0 (Nat.zero_le _)
  have hgc := (hg.sub (JetAt.const r (g x) x)).mono
    (show T + ‖g x‖ ≤ 2 * T by linarith)
  have hhc := (hh.sub (JetAt.const r (h x) x)).mono
    (show T + ‖h x‖ ≤ 2 * T by linarith)
  have hs : ContDiffAt ℝ r (fun y => F (g y) - F (h y)) x := by
    exact (((hF N (g x) hg₀).smooth.of_le (by exact_mod_cast Nat.le_succ r)).comp x
      hg.smooth).sub (((hF N (h x) hh₀).smooth.of_le
        (by exact_mod_cast Nat.le_succ r)).comp x hh.smooth)
  refine (Tools.jetAt_of_jetNorm hs).mono ?_
  have hc := hcmp F g h x (a * B) hg.smooth hh.smooth hjet
  have hg1 := Tools.jetAt_jetNorm_le hgc
  have hh1 := Tools.jetAt_jetNorm_le hhc
  have hd1 := Tools.jetAt_jetNorm_le hδ
  calc
    _ ≤ r.factorial * (J * (a * B) *
        (1 + Bg.jetNorm r (fun y => g y - g x) x +
          Bg.jetNorm r (fun y => h y - h x) x) ^ r *
        Bg.jetNorm r (fun y => g y - h y) x) := by gcongr
    _ ≤ r.factorial * (J * (a * B) * ((1 + 4 * a) * T) ^ r * (a * δ)) := by
      have hn (f : E → A) : 0 ≤ Bg.jetNorm r f x := by
        unfold Bg.jetNorm Bg.jetNormOver
        positivity
      change Bg.jetNorm r (fun y => g y - g x) x ≤ a * (2 * T) at hg1
      change Bg.jetNorm r (fun y => h y - h x) x ≤ a * (2 * T) at hh1
      gcongr
      · exact hn _
      · exact add_nonneg (add_nonneg zero_le_one (hn _)) (hn _)
      · linarith
    _ = _ := by rw [mul_pow]; ring

end
end SigmaModel.LiftInverseSource
