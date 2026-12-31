module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Covariances of the linear observables

Paper `paper/phi44eps.tex`, e.obs.Xi (line 6035). The target is `obsCovariance`. The law of `η = h + D φ + ζ`, `D = D_{s₀,R}`, is the image of the product of the law of `φ` and of the
Gaussian law with the covariance `D`, so `cov(η) = D + D G_R(h) D`, and `X_x = θ⁻¹ η(x)`, `Σ_R = θ⁻¹ D`. The entries of `D` are nonnegative and `0 ≤ G_R(h) ≤ G_R(0)` by Lemma 5.5(ii).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace ObsLaws

/-- At zero field the mean vanishes, so the second moments are the covariances. -/
private theorem pairMoment_eq_fieldCov {X : Type} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (hL : ∀ x : X, MemLp (fun φ : X → ℝ => φ x) 2 (ferroLaw g b J 0))
    (x y : X) : pairMoment (ferroLaw g b J 0) x y = fieldCov (ferroLaw g b J 0) x y := by
  have hμ : IsProbabilityMeasure (ferroLaw g b J 0) := isProbabilityMeasure_ferroLaw hg _ _ _
  have h0 : ∫ φ : X → ℝ, φ x ∂ferroLaw g b J 0 = 0 := by
    have h1 := integral_map (μ := ferroLaw g b J 0) (φ := fun φ : X → ℝ => -φ) measurable_neg.aemeasurable (f := fun φ : X → ℝ => φ x) (measurable_pi_apply x).aestronglyMeasurable
    rw [Sources.ferroLaw_map_neg hg, neg_zero] at h1
    simp only [Pi.neg_apply, integral_neg] at h1
    linarith
  rw [fieldCov, covariance_eq_sub (hL x) (hL y), h0, zero_mul, sub_zero]
  rfl

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

private theorem memLp_spin (hg : 0 < g) (R : ℝ≥0∞) (h : TorusField N) (x : TorusSite N) : MemLp (fun φ : TorusField N => φ x) 2 (torusCutLawTop N ε g lam R h) := by
  have hE := (hasExpMoments_ferroLaw hg (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε R)) h).2
  refine memLp_of_mem_interior_integrableExpSet ?_ 2
  have hset : integrableExpSet (fun φ : TorusField N => φ x) (torusCutLawTop N ε g lam R h) = Set.univ := Set.eq_univ_of_forall fun t => by
    refine (hE {x} |t|).mono' (by fun_prop : Continuous fun φ : TorusField N => Real.exp (t * φ x)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Finset.sum_singleton, ← abs_mul]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  rw [hset, interior_univ]
  trivial

/-- `0 ≤ G_R(h) ≤ G_R(0)`. -/
private theorem fieldCov_bounds (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (h : TorusField N) (x y : TorusSite N) :
    0 ≤ fieldCov (torusCutLawTop N ε g lam R h) x y ∧ fieldCov (torusCutLawTop N ε g lam R h) x y ≤ fieldCov (torusCutLawTop N ε g lam R 0) x y := by
  have hJ : IsFerromagnetic (torusMatrix N ε lam (torusCutKernelTop N ε R)) := ((interactionIncreases ε ⟨hε, hε1⟩ lam).2.2 N).1 R hR
  have h1 := (arbitraryFieldCovariance (TorusSite N) g (-lam) _ h hg hJ).2.2 x y
  rwa [pairMoment_eq_fieldCov hg.1 (-lam) _ (memLp_spin hg.1 R 0)] at h1

theorem centredGaussian_cov {X : Type} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (x y : X) :
    cov[fun ζ : X → ℝ => ζ x, fun ζ => ζ y; centredGaussian S] = S x y := by
  rw [centredGaussian, covariance_map_fun (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable (WithLp.measurable_ofLp 2 _).aemeasurable]
  exact covariance_eval_multivariateGaussian hS x y

/-- The covariance of `h + S φ + ζ` is `S + S cov(φ) S`, for `ζ` with the law `centredGaussian S`, independent of `φ`. -/
private theorem cov_affine {X : Type} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {S : Matrix X X ℝ} (hS : S.PosSemidef) (h : X → ℝ)
    (hφ : ∀ z, MemLp (fun φ : X → ℝ => φ z) 2 μ) (x y : X) :
    cov[fun η : X → ℝ => η x, fun η => η y; (μ.prod (centredGaussian S)).map fun p => h + S *ᵥ p.1 + p.2] = (S + S * Matrix.of (fieldCov μ) * S) x y := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  set ν := centredGaussian S with hνdef
  let A (z : X) (φ : X → ℝ) : ℝ := (S *ᵥ φ) z
  have hAc (z : X) : Continuous (A z) := by fun_prop
  have hSφ (z : X) : MemLp (A z) 2 μ := memLp_finsetSum _ fun w _ => (hφ w).const_mul (S z w)
  have hζ (z : X) : MemLp (fun ζ : X → ℝ => ζ z) 2 ν := (memLp_pi_iff.1 (IsGaussian.memLp_id ν 2 (by simp))) z
  let a (z : X) (p : (X → ℝ) × (X → ℝ)) : ℝ := A z p.1
  let b (z : X) (p : (X → ℝ) × (X → ℝ)) : ℝ := p.2 z
  have ha (z : X) : MemLp (a z) 2 (μ.prod ν) := (hSφ z).comp_fst _
  have hb (z : X) : MemLp (b z) 2 (μ.prod ν) := (hζ z).comp_snd _
  have hm : Measurable fun p : (X → ℝ) × (X → ℝ) => h + S *ᵥ p.1 + p.2 := (by fun_prop : Continuous fun p : (X → ℝ) × (X → ℝ) => h + S *ᵥ p.1 + p.2).measurable
  have e (z : X) : (fun p : (X → ℝ) × (X → ℝ) => (h + S *ᵥ p.1 + p.2) z) = fun p => h z + (a z + b z) p := by
    funext p
    simp only [Pi.add_apply, add_assoc, a, b, A]
  have hSS : Sᵀ = S := by simpa using hS.isHermitian.eq
  have h0 (z w : X) : cov[a z, b w; μ.prod ν] = 0 := covariance_fst_snd_prod (hSφ z) (hζ w)
  have h1 : cov[a x, a y; μ.prod ν] = cov[A x, A y; μ] := by
    have h2 := covariance_map_fun (μ := μ.prod ν) (Z := Prod.fst) (X := A x) (Y := A y) (hAc x).aestronglyMeasurable (hAc y).aestronglyMeasurable measurable_fst.aemeasurable
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h2
    exact h2.symm
  have h3 : cov[b x, b y; μ.prod ν] = S x y := by
    have h2 := covariance_map_fun (μ := μ.prod ν) (Z := Prod.snd) (X := fun ζ : X → ℝ => ζ x) (Y := fun ζ : X → ℝ => ζ y)
      (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable measurable_snd.aemeasurable
    rw [Measure.map_snd_prod, measure_univ, one_smul, hνdef, centredGaussian_cov hS] at h2
    exact h2.symm
  have h4 : cov[A x, A y; μ] = (S * Matrix.of (fieldCov μ) * S) x y := by
    have h5 := covariance_fun_sum_fun_sum (μ := μ) (X := fun z (φ : X → ℝ) => S x z * φ z) (Y := fun z (φ : X → ℝ) => S y z * φ z) (fun z => (hφ z).const_mul _)
      fun z => (hφ z).const_mul _
    refine h5.trans ?_
    simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply, Finset.sum_mul, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
    have h6 : S y w = S w y := congrFun (congrFun hSS w) y
    rw [h6, fieldCov]
    ring
  rw [covariance_map_fun (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable hm.aemeasurable, e x, e y,
    covariance_const_add_left (((ha x).add (hb x)).integrable one_le_two), covariance_const_add_right (((ha y).add (hb y)).integrable one_le_two),
    covariance_add_left (ha x) (hb x) ((ha y).add (hb y)), covariance_add_right (ha x) (ha y) (hb y), covariance_add_right (hb x) (ha y) (hb y),
    h0 x y, covariance_comm (b x) (a y), h0 y x, h1, h3, h4, Matrix.add_apply]
  ring

/-- The covariance of an observation is `D + D G D`. -/
theorem cov_obsLaw (hg : 0 < g) {s : ℝ} {R : ℝ≥0∞} (hS : (torusWindowMatrix N ε s R).PosSemidef) (h : TorusField N) (x y : TorusSite N) :
    cov[fun η : TorusField N => η x, fun η => η y; torusObsLaw N ε g lam s R h] =
      (torusWindowMatrix N ε s R + torusWindowMatrix N ε s R * Matrix.of (fieldCov (torusCutLawTop N ε g lam R h)) * torusWindowMatrix N ε s R) x y := by
  have hμ : IsProbabilityMeasure (torusCutLawTop N ε g lam R h) := isProbabilityMeasure_cutLawTop hg R h
  rw [ObsEnergy.torusObsLaw_eq_map]
  exact cov_affine hS h (memLp_spin hg R h) x y

private theorem mul_apply_mono {X : Type} [Fintype X] {A B C : Matrix X X ℝ} (hA : ∀ x y, 0 ≤ A x y) (hBC : ∀ x y, B x y ≤ C x y) (x y : X) : (A * B * A) x y ≤ (A * C * A) x y := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hBC w z) (hA x w)) (hA z y)

end ObsLaws

/-- **Covariances of the linear observables** (`Phi44Eps.ObsCovariance.Stmt`, line 6035). -/
theorem obsCovariance : Phi44Eps.ObsCovariance.Stmt := by
  intro M hM R h hb
  have hg := hM.param
  have hθ := ObsLaws.θ_pos hM
  have hμ : IsProbabilityMeasure (M.etaLaw R h) := ObsLaws.isProbabilityMeasure_obsLaw hg.1 M.s₀ R h
  have hS : (M.window M.s₀ R).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hb.lt
  have hS0 (x y : TorusSite M.N) : 0 ≤ M.window M.s₀ R x y := ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hb.lt x y
  have hMob (x y : TorusSite M.N) : 0 ≤ M.mobility R x y := mul_nonneg (inv_nonneg.2 hθ.le) (hS0 x y)
  have hG := ObsLaws.fieldCov_bounds (N := M.N) hM.ε_nonneg hM.ε_le hg hb.chain.pos h
  refine ⟨fun b m hm => ?_, fun x y => ?_⟩
  · have h1 : MemLp (fun η : M.Fld => η) m (M.etaLaw R h) := by
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hm
      have h2 : MemLp (fun η : M.Fld => η) n (M.etaLaw R h) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp at hn
        refine (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable (by exact_mod_cast hn0) (ENNReal.natCast_ne_top n)).1 ?_
        simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
        exact ObsEnergy.integrable_norm_pow_torusObsLaw (N := M.N) hg.1 M.ε M.lam M.s₀ R h n
      exact h2.mono_exponent hn.le
    have h3 : MemLp (fun η : M.Fld => b ⬝ᵥ η) m (M.etaLaw R h) := memLp_finsetSum _ fun z _ => (memLp_pi_iff.1 h1 z).const_mul (b z)
    exact h3.const_mul M.θ⁻¹
  · have e (z : TorusSite M.N) : M.obs (Pi.single z 1) = fun η => M.θ⁻¹ * η z := by
      funext η
      rw [ObsModel.obs, single_one_dotProduct]
    have hcov : cov[M.obs (Pi.single x 1), M.obs (Pi.single y 1); M.etaLaw R h] = (M.θ⁻¹ • M.mobility R + M.mobility R * M.covAt R h * M.mobility R) x y := by
      rw [e x, e y, covariance_const_mul_left, covariance_const_mul_right]
      refine (congrArg (fun t => M.θ⁻¹ * (M.θ⁻¹ * t)) (ObsLaws.cov_obsLaw hg.1 hS.posSemidef h x y)).trans ?_
      change M.θ⁻¹ * (M.θ⁻¹ * (M.window M.s₀ R + M.window M.s₀ R * M.covAt R h * M.window M.s₀ R) x y) = _
      simp only [ObsModel.mobility, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    refine ⟨hcov, ?_, ?_⟩
    · rw [hcov, Matrix.add_apply]
      refine add_nonneg (mul_nonneg (inv_nonneg.2 hθ.le) (hMob x y)) ?_
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (hMob x w) (hG w z).1) (hMob z y)
    · rw [hcov, ObsModel.xi, Matrix.add_apply, Matrix.add_apply]
      exact add_le_add le_rfl (ObsLaws.mul_apply_mono hMob (fun w z => (hG w z).2) x y)

end Phi44Eps.Proofs
