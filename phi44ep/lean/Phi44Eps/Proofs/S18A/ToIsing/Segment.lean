module

public import Phi44Eps.Proofs.S18A.ToIsing.Mean
public import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.Foundations.HeatBathForm.Segment
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.SpectralCost.Graph
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# The heat-bath form of the conditional mean of a function of the observation

Paper `paper/phi44eps.tex`, lines 9424–9437, for the proof of Lemma A.3(i). Let `η = m + S φ + ζ` with the Ising spins `φ` and a centred Gaussian field `ζ` with the covariance `S`, and let `F(φ) = E[u(η) | φ]`. Then
`𝓗(F) ≤ 4b e^{bs/2} 𝔼[|S ∂u(η)|²]` if `S(x,x) ≤ s` for all `x`. For a test function this is `gaussianSegment` for each spin. Both sides are continuous in the norm of the form domain, since the law of the
spins gives a positive weight to each of the finitely many configurations.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs.ToIsing

open HeatBath FormDomain

variable {X : Type} [Fintype X] [DecidableEq X] {b : ℝ} {J : Matrix X X ℝ} {S : Matrix X X ℝ} {m : X → ℝ} {ν : Measure (X → ℝ)}

/-- The bound for a test function. -/
private theorem heatBathForm_test_le (hb : 0 < b) (hJ : J.IsSymm) (h : X → ℝ) (hS : S.PosDef) {s : ℝ} (hs : ∀ x, S x x ≤ s)
    (hτ : MeasurePreserving (fun p : (X → ℝ) × (X → ℝ) => m + S *ᵥ p.1 + p.2) ((ferroLaw ⊤ b J h).prod (centredGaussian S)) ν) (u : SpinTestFunction X) :
    heatBathForm (ferroLaw ⊤ b J h) (fun φ => ∫ z, u.1 (m + S *ᵥ φ + z) ∂centredGaussian S) ≤
      4 * b * Real.exp (b * s / 2) * ∫ η, ∑ x, (S *ᵥ spinGradient u.1 η) x ^ 2 ∂ν := by
  have hμ := Signs.isProbabilityMeasure_ferroLaw_top b J h
  have hγ := ObsEnergy.isGaussian_centredGaussian S
  have hP : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [← hτ.map_eq, Measure.map_apply hτ.measurable MeasurableSet.univ]
    exact measure_univ
  have hc : 0 ≤ 4 * b * Real.exp (b * s / 2) := by positivity
  let G : X → (X → ℝ) → ℝ := fun x η => (S *ᵥ spinGradient u.1 η) x ^ 2
  have hG (x : X) : Continuous (G x) := by
    have h1 : Continuous (spinGradient u.1) := continuous_pi fun _ => ((u.2.1.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((continuous_apply x).comp (continuous_const.matrix_mulVec h1)).pow 2
  have hGc (x : X) : HasCompactSupport (G x) := by
    refine u.2.2.fderiv ℝ |>.mono' fun η hη => ?_
    by_contra hn
    refine hη ?_
    have h1 : spinGradient u.1 η = 0 := by
      funext y
      rw [spinGradient, image_eq_zero_of_notMem_tsupport hn]
      rfl
    simp [G, h1]
  have hGi (x : X) : Integrable (G x) ν := (hG x).integrable_of_hasCompactSupport (hGc x)
  have hF : Measurable fun φ : X → ℝ => ∫ z, u.1 (m + S *ᵥ φ + z) ∂centredGaussian S := by
    have h1 : Continuous fun p : (X → ℝ) × (X → ℝ) => u.1 (m + S *ᵥ p.1 + p.2) := u.2.1.continuous.comp (by fun_prop)
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := centredGaussian S)).measurable
  refine (heatBathForm_le_of_flip hb hJ h hF hc (A := fun x φ => ∫ z, G x (m + S *ᵥ φ + z) ∂centredGaussian S) (fun x φ => integral_nonneg fun z => sq_nonneg _) fun x σ => ?_).trans_eq ?_
  · have e (t : ℝ) : m + S *ᵥ Function.update (spinField b σ) x t = m + S *ᵥ Function.update (spinField b σ) x 0 + t • (S *ᵥ Pi.single x 1) := by
      have h1 : Function.update (spinField b σ) x t = Function.update (spinField b σ) x 0 + t • Pi.single x 1 := by
        funext y
        rcases eq_or_ne y x with rfl | hy
        · simp
        · simp [hy]
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, add_assoc]
    have h1 := gaussianSegment X S (m + S *ᵥ Function.update (spinField b σ) x 0) x b hS hb u
    simp only [← e] at h1
    simp only [spinField_update, spinValue, ite_true, Bool.false_eq_true, ite_false]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (integral_nonneg fun z => sq_nonneg _) (integral_nonneg fun z => sq_nonneg _)))
    have h2 := mul_le_mul_of_nonneg_left (hs x) hb.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  · congr 1
    rw [integral_finsetSum _ fun x _ => hGi x]
    exact Finset.sum_congr rfl fun x _ => integral_slice hτ (hGi x)

/-- What converges in `L²` has convergent conditional means at every configuration. -/
private theorem tendsto_mean (hb : 0 < b) (h : X → ℝ) (hτ : MeasurePreserving (fun p : (X → ℝ) × (X → ℝ) => m + S *ᵥ p.1 + p.2) ((ferroLaw ⊤ b J h).prod (centredGaussian S)) ν)
    {f : ℕ → (X → ℝ) → ℝ} {u : (X → ℝ) → ℝ} (hf : ∀ n, MemLp (f n) 2 ν) (hu : MemLp u 2 ν) (hlim : Tendsto (fun n => ∫ η, (f n η - u η) ^ 2 ∂ν) atTop (𝓝 0)) (σ : X → Bool) :
    Tendsto (fun n => ∫ z, f n (m + S *ᵥ spinField b σ + z) ∂centredGaussian S) atTop (𝓝 (∫ z, u (m + S *ᵥ spinField b σ + z) ∂centredGaussian S)) := by
  have hμ := Signs.isProbabilityMeasure_ferroLaw_top b J h
  have hγ := ObsEnergy.isGaussian_centredGaussian S
  have hp := gibbs_pos b J h σ
  have a1 := of_ae_law J h hb (ae_memLp_slice hτ hu) σ
  have a2 (n : ℕ) := of_ae_law J h hb (ae_memLp_slice hτ (hf n)) σ
  have h1 (n : ℕ) : (∫ z, f n (m + S *ᵥ spinField b σ + z) ∂centredGaussian S - ∫ z, u (m + S *ᵥ spinField b σ + z) ∂centredGaussian S) ^ 2 ≤
      (gibbs b J h σ)⁻¹ * ∫ η, (f n η - u η) ^ 2 ∂ν := by
    have h2 := sq_mean_le hτ ((hf n).sub hu)
    rw [integral_law] at h2
    have h3 := (Finset.single_le_sum (f := fun σ => gibbs b J h σ * (∫ z, (f n - u) (m + S *ᵥ spinField b σ + z) ∂centredGaussian S) ^ 2)
      (fun τ _ => mul_nonneg (gibbs_pos b J h τ).le (sq_nonneg _)) (Finset.mem_univ σ)).trans h2
    have h4 : ∫ z, (f n - u) (m + S *ᵥ spinField b σ + z) ∂centredGaussian S =
        ∫ z, f n (m + S *ᵥ spinField b σ + z) ∂centredGaussian S - ∫ z, u (m + S *ᵥ spinField b σ + z) ∂centredGaussian S :=
      integral_sub ((a2 n).integrable one_le_two) (a1.integrable one_le_two)
    rw [h4] at h3
    rw [le_inv_mul_iff₀ hp]
    exact h3
  have h5 : Tendsto (fun n => (gibbs b J h σ)⁻¹ * ∫ η, (f n η - u η) ^ 2 ∂ν) atTop (𝓝 0) := by simpa using hlim.const_mul (gibbs b J h σ)⁻¹
  have h6 := squeeze_zero (fun n => sq_nonneg _) h1 h5
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h7 := (Real.continuous_sqrt.tendsto 0).comp h6
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using h7

omit [Fintype X] [DecidableEq X] in
private theorem norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 ν) : ‖g‖ ^ 2 = ∫ φ, ‖g φ‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun φ => real_inner_self_eq_norm_sq _)

/-- **The heat-bath form of a conditional mean** (line 9437): `𝓗(F) ≤ 4b e^{bs/2} 𝔼[|S ∂u(η)|²]` for `F(φ) = E[u(η) | φ]` and `u` in the form domain. -/
theorem heatBathForm_mean_le (hb : 0 < b) (hJ : J.IsSymm) (h : X → ℝ) (hS : S.PosDef) {s : ℝ} (hs : ∀ x, S x x ≤ s)
    (hτ : MeasurePreserving (fun p : (X → ℝ) × (X → ℝ) => m + S *ᵥ p.1 + p.2) ((ferroLaw ⊤ b J h).prod (centredGaussian S)) ν)
    {u : (X → ℝ) → ℝ} {V : (X → ℝ) → EuclideanSpace ℝ X} (huV : HasFormGradient ν u V) {F : (X → ℝ) → ℝ} (hF : Measurable F)
    (hFu : ∀ σ : X → Bool, F (spinField b σ) = ∫ z, u (m + S *ᵥ spinField b σ + z) ∂centredGaussian S) :
    heatBathForm (ferroLaw ⊤ b J h) F ≤ 4 * b * Real.exp (b * s / 2) * ∫ η, ∑ x, (S *ᵥ (V η).ofLp) x ^ 2 ∂ν := by
  have hμ := Signs.isProbabilityMeasure_ferroLaw_top b J h
  have hγ := ObsEnergy.isGaussian_centredGaussian S
  have hP : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [← hτ.map_eq, Measure.map_apply hτ.measurable MeasurableSet.univ]
    exact measure_univ
  obtain ⟨f, hf1, hf2⟩ := huV.exists_seq
  obtain ⟨hu, hV, -⟩ := huV
  choose hfu hfV _ using fun n => hasFormGradient_testFunction (μ := ν) (f n)
  have t1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hfu _ hu).2 hf1
  have t2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hfV _ hV).2 hf2
  -- the right side
  have e2 {W : (X → ℝ) → EuclideanSpace ℝ X} (hW : MemLp W 2 ν) : ‖SpectralCost.matMul ν S (hW.toLp W)‖ ^ 2 = ∫ η, ∑ x, (S *ᵥ (W η).ofLp) x ^ 2 ∂ν := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [SpectralCost.coeFn_matMul S (hW.toLp W), hW.coeFn_toLp] with η h1 h2
    rw [h1, h2, EuclideanSpace.real_norm_sq_eq]
  have r1 := (((SpectralCost.matMul ν S).continuous.tendsto _).comp t2).norm.pow 2
  simp only [Function.comp_def, e2] at r1
  -- the left side
  have l1 : Tendsto (fun n => ∫ η, ((f n).1 η - u η) ^ 2 ∂ν) atTop (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 t1).pow 2
    rw [zero_pow two_ne_zero] at h1
    refine h1.congr fun n => ?_
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hfu n).toLp (f n).1) (hu.toLp u), (hfu n).coeFn_toLp, hu.coeFn_toLp] with η h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, sq_abs]
  have l2 := tendsto_mean hb h hτ hfu hu l1
  have hm (n : ℕ) : Measurable fun φ : X → ℝ => ∫ z, (f n).1 (m + S *ᵥ φ + z) ∂centredGaussian S := by
    have h1 : Continuous fun p : (X → ℝ) × (X → ℝ) => (f n).1 (m + S *ᵥ p.1 + p.2) := (f n).2.1.continuous.comp (by fun_prop)
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := centredGaussian S)).measurable
  have l3 : Tendsto (fun n => heatBathForm (ferroLaw ⊤ b J h) (fun φ => ∫ z, (f n).1 (m + S *ᵥ φ + z) ∂centredGaussian S)) atTop (𝓝 (heatBathForm (ferroLaw ⊤ b J h) F)) := by
    rw [heatBathForm_eq hb hJ h hF, funext fun n => heatBathForm_eq hb hJ h (hm n)]
    simp only [hFu, resample]
    refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun σ _ => ((((l2 σ).sub (((l2 _).const_mul _).add ((l2 _).const_mul _))).pow 2).const_mul _)
  exact le_of_tendsto_of_tendsto' l3 (r1.const_mul _) fun n => heatBathForm_test_le hb hJ h hS hs hτ (f n)

end Phi44Eps.Proofs.ToIsing
