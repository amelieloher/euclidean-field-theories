module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
public import Phi44Eps.Proofs.Foundations.SmoothNoise.GaussianSpan
public import Phi44Eps.Proofs.Foundations.SmoothNoise.Kernels
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The derivatives of the noise as elements of `L²(Ω)`

Let `M₀` be a centred Gaussian process with the covariance `spectralNoiseCov`. In the closed span of its variables there are
`ξ_α(r,z)`, `α` a word in the three coordinates, with the scalar products of the kernels `κ_α(r,z)`. They are the derivatives of
`M₀` in the mean square, and `ξ_∅(r,z) = M₀(r,z)`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Phi44Eps.Proofs.SmoothNoise

variable {K : ℕ → ℝ} {a b : ℝ} {ν : Measure Space} [SigmaFinite ν] {w : ℝ → Space → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The closed span as a graph over the space of the kernels. -/
private theorem exists_second (hw : IsDensity K a b ν w) {X : Icc a b × Space → Lp ℝ 2 P}
    (h : ∀ i j, ⟪X i, X j⟫_ℝ = ⟪kernel hw [] i.1 i.2, kernel hw [] j.1 j.2⟫_ℝ) (α : List (Fin 3)) :
    ∀ r ∈ Icc a b, ∀ z, ∃ x, (kernel hw α r z, x) ∈ graph (fun i : Icc a b × Space => kernel hw [] i.1 i.2) X := by
  induction α with
  | nil => exact fun r hr z => ⟨X (⟨r, hr⟩, z), mem_graph (fun i : Icc a b × Space => kernel hw [] i.1 i.2) X (⟨r, hr⟩, z)⟩
  | cons i α ih =>
    intro r hr z
    choose y hy using ih r hr
    let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    let A := Real.sqrt ((b - a) * max (K (2 * (α.length + 2))) 0)
    let u (n : ℕ) : Lp ℂ 2 (slab a b ν) × Lp ℝ 2 P :=
      (δ n)⁻¹ • ((kernel hw α r (z + δ n • unitVec i), y (z + δ n • unitVec i)) - (kernel hw α r z, y z))
    refine exists_mem_graph_of_tendsto (u := u) h
      (fun n => Submodule.smul_mem _ _ (Submodule.sub_mem _ (hy _) (hy _))) ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun n => 3 * δ n * A) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have e : (u n).1 - kernel hw (i :: α) r z = (δ n)⁻¹ • (kernel hw α r (z + δ n • unitVec i) - kernel hw α r z -
          δ n • kernel hw (i :: α) r z) := by
        rw [smul_sub (δ n)⁻¹ _ (δ n • _), inv_smul_smul₀ (hδ n).ne']
        rfl
      have h1 := Real.le_sqrt_of_sq_le (norm_kernel_taylor_le hw α i hr z (δ n))
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h1
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg (hδ n).le]
      calc
        _ ≤ (δ n)⁻¹ * (3 * δ n ^ 2 * A) := by gcongr
        _ = _ := by field_simp [(hδ n).ne']
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3 |>.mul_const A
      simpa [δ] using this

/-- The derivatives in the mean square, with their properties. -/
public structure IsLift (hw : IsDensity K a b ν w) (P : Measure Ω) (ξ : List (Fin 3) → ℝ → Space → Lp ℝ 2 P) : Prop where
  norm_sub : ∀ α, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ z z', ‖ξ α r z - ξ α s z'‖ = ‖kernel hw α r z - kernel hw α s z'‖
  norm : ∀ α, ∀ r ∈ Icc a b, ∀ z, ‖ξ α r z‖ = ‖kernel hw α r z‖
  moment : ∀ α, ∀ r ∈ Icc a b, ∀ z, ∀ n : ℕ,
    ∫⁻ ω, ‖ξ α r z ω‖ₑ ^ n ∂P = ENNReal.ofReal ‖kernel hw α r z‖ ^ n * gaussianMoment n
  moment_sub : ∀ α, ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ z z', ∀ n : ℕ,
    ∫⁻ ω, ‖ξ α r z ω - ξ α s z' ω‖ₑ ^ n ∂P = ENNReal.ofReal ‖kernel hw α r z - kernel hw α s z'‖ ^ n * gaussianMoment n
  hasDerivAt : ∀ α i, ∀ r ∈ Icc a b, ∀ (z : Space) (θ : ℝ),
    HasDerivAt (fun θ : ℝ => ξ α r (z + θ • unitVec i)) (ξ (i :: α) r (z + θ • unitVec i)) θ

/-- The derivatives of a given Gaussian process with the covariance `spectralNoiseCov`. -/
public theorem exists_lift (hw : IsDensity K a b ν w) {M₀ : Ω → ℝ → Space → ℝ}
    (hG : IsGaussianProcess (fun (i : Icc a b × Space) ω => M₀ ω i.1 i.2) P)
    (h0 : ∀ r ∈ Icc a b, ∀ z, ∫ ω, M₀ ω r z ∂P = 0)
    (hcov : ∀ i j : ℝ × Space, i.1 ∈ Icc a b → j.1 ∈ Icc a b →
      ∫ ω, M₀ ω i.1 i.2 * M₀ ω j.1 j.2 ∂P = spectralNoiseCov ν w b i j) :
    ∃ ξ : List (Fin 3) → ℝ → Space → Lp ℝ 2 P, IsLift hw P ξ ∧
      ∀ r ∈ Icc a b, ∀ z, (fun ω => ξ [] r z ω) =ᵐ[P] fun ω => M₀ ω r z := by
  classical
  have hmem (i : Icc a b × Space) : MemLp (fun ω => M₀ ω i.1 i.2) 2 P := (hG.hasGaussianLaw_eval i).memLp_two
  let X (i : Icc a b × Space) : Lp ℝ 2 P := (hmem i).toLp _
  have hX (i) : (X i : Ω → ℝ) =ᵐ[P] fun ω => M₀ ω i.1 i.2 := (hmem i).coeFn_toLp
  have hinner (i j) : ⟪X i, X j⟫_ℝ = ⟪kernel hw [] i.1 i.2, kernel hw [] j.1 j.2⟫_ℝ := by
    rw [inner_kernel hw i.1.2 j.1.2, L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (hcov (i.1, i.2) (j.1, j.2) i.1.2 j.1.2)
    filter_upwards [hX i, hX j] with ω h1 h2
    rw [h1, h2]
    exact mul_comm _ _
  have hGX : IsGaussianProcess (fun i ω => X i ω) P := hG.congr fun i => (hX i).symm
  have hX0 (i) : ∫ ω, X i ω ∂P = 0 := (integral_congr_ae (hX i)).trans (h0 _ i.1.2 _)
  choose! ξ hξ using exists_second hw hinner
  have hsub (α : List (Fin 3)) {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (z z' : Space) :=
    (graph (fun i : Icc a b × Space => kernel hw [] i.1 i.2) X).sub_mem (hξ α r hr z) (hξ α s hs z')
  have hnorm_sub (α : List (Fin 3)) (r : ℝ) (hr : r ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc a b) (z z' : Space) :
      ‖ξ α r z - ξ α s z'‖ = ‖kernel hw α r z - kernel hw α s z'‖ := by
    have e := norm_eq_of_mem_graph hinner (hsub α hr hs z z')
    rwa [Prod.snd_sub, Prod.fst_sub] at e
  refine ⟨ξ, ⟨hnorm_sub, fun α r hr z => norm_eq_of_mem_graph hinner (hξ α r hr z),
    fun α r hr z n => lintegral_pow_of_mem_graph hinner hGX hX0 (hξ α r hr z) n, ?_, ?_⟩, ?_⟩
  · intro α r hr s hs z z' n
    have e := lintegral_pow_of_mem_graph hinner hGX hX0 (hsub α hr hs z z') n
    rw [Prod.snd_sub, Prod.fst_sub] at e
    rw [← e]
    refine lintegral_congr_ae ((Lp.coeFn_sub (ξ α r z) (ξ α s z')).mono fun ω hω => ?_)
    dsimp only
    rw [hω, Pi.sub_apply]
  · intro α i r hr z θ
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    let A := Real.sqrt ((b - a) * max (K (2 * (α.length + 2))) 0)
    have hb (h : ℝ) : ‖ξ α r (z + (θ + h) • unitVec i) - ξ α r (z + θ • unitVec i) - h • ξ (i :: α) r (z + θ • unitVec i)‖ ≤
        3 * A * ‖h ^ 2‖ := by
      have hm := (graph (fun i : Icc a b × Space => kernel hw [] i.1 i.2) X).sub_mem
        (hsub α hr hr (z + θ • unitVec i + h • unitVec i) (z + θ • unitVec i))
        (Submodule.smul_mem _ h (hξ (i :: α) r hr (z + θ • unitVec i)))
      have e := norm_eq_of_mem_graph hinner hm
      rw [Prod.snd_sub, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst] at e
      rw [add_smul, ← add_assoc]
      refine e.trans_le ((Real.le_sqrt_of_sq_le (norm_kernel_taylor_le hw α i hr (z + θ • unitVec i) h)).trans_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.norm_of_nonneg (by positivity)]
      ring
    refine (Asymptotics.IsBigO.of_bound _ (Eventually.of_forall hb)).trans_isLittleO ?_
    exact Asymptotics.isLittleO_pow_id one_lt_two
  · intro r hr z
    have hm := (graph (fun i : Icc a b × Space => kernel hw [] i.1 i.2) X).sub_mem (hξ [] r hr z)
      (mem_graph (fun i : Icc a b × Space => kernel hw [] i.1 i.2) X (⟨r, hr⟩, z))
    have e := norm_eq_of_mem_graph hinner hm
    rw [Prod.snd_sub, Prod.fst_sub, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at e
    change (ξ [] r z : Ω → ℝ) =ᵐ[P] _
    rw [show ξ [] r z = X (⟨r, hr⟩, z) from e]
    exact hX (⟨r, hr⟩, z)

end Phi44Eps.Proofs.SmoothNoise
