module

public import Phi44Eps.Statements.Foundations.FndB.Energies
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.SpinEnergy.Calculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The energy of the finite spin system

Paper `paper/phi44eps.tex`, lines 5673 and 5867. The target is `spinEnergy`. For `0 < g < ∞` the product of the single-spin measures has the density `exp(-(g/4)∑φ⁴)`, so the law of the
finite system is `e^{-U} dφ`; the logarithm of the partition function in `U` is the normalisation. The moments are those of the law. The Langevin equation is the diffusion with `B = 1`,
because `-∂U` is the drift `-(Aφ + mφ + gφ³)` if `J = -(A + m)` and `h = 0`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X]

/-! ### The density -/

/-- The sites are independent under a product of densities. (As in `Foundations/OneSite/ByParts.lean`, where it is private.) -/
private theorem pi_withDensity_ofReal (μ : Measure ℝ) [SigmaFinite μ] {w : ℝ → ℝ} (hw : Integrable w μ) (h0 : ∀ x, 0 ≤ w x)
    (hσ : SigmaFinite (μ.withDensity fun u => ENNReal.ofReal (w u))) :
    Measure.pi (fun _ : X => μ.withDensity fun u => ENNReal.ofReal (w u)) =
      (Measure.pi fun _ : X => μ).withDensity fun φ => ENNReal.ofReal (∏ x, w (φ x)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hr : ∀ x, Integrable w (μ.restrict (s x)) := fun x => hw.restrict
  have hp : Integrable (fun φ : X → ℝ => ∏ x, w (φ x)) (Measure.pi fun x => μ.restrict (s x)) := Integrable.fintype_prod hr
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun φ => Finset.prod_nonneg fun x _ => h0 (φ x)),
    integral_fintype_prod_eq_prod (fun _ => w), ENNReal.ofReal_prod_of_nonneg fun x _ => integral_nonneg h0]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [withDensity_apply _ (hs x)]
  exact ofReal_integral_eq_lintegral_ofReal (hr x) (ae_of_all _ h0)

/-- The weight of one spin is integrable, for `0 < g < ∞`. -/
private theorem integrable_quartic {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) :
    Integrable fun x : ℝ => Real.exp (-(g.toReal / 4 * x ^ 4)) := by
  have h := integrable_exp_singleSpin hg 0 0
  rw [singleSpin, ite_eq_right ht.ne, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- For `0 < g < ∞` the product of the single-spin measures has the density `exp(-(g/4)∑φ⁴)`. -/
private theorem ferroRef_eq_withDensity {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) :
    ferroRef g b X = (volume : Measure (X → ℝ)).withDensity fun φ => ENNReal.ofReal (Real.exp (-(g.toReal / 4 * ∑ x, φ x ^ 4))) := by
  have hs : singleSpin g b = volume.withDensity fun x => ENNReal.ofReal (Real.exp (-(g.toReal / 4 * x ^ 4))) := by
    rw [singleSpin, ite_eq_right ht.ne]
  have hσ := singleSpin_sigmaFinite g b
  rw [hs] at hσ
  unfold ferroRef
  rw [hs, pi_withDensity_ofReal volume (integrable_quartic hg ht) (fun _ => (Real.exp_pos _).le) hσ, volume_pi]
  simp only [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]

/-- The law of the finite system has the density `e^{-U}`. -/
theorem ferroLaw_eq_gibbsMeasure {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroLaw g b J h = gibbsMeasure (spinEnergy g b J h) := by
  have hZ : 0 < (ferroPartition g b J h).toReal := ENNReal.toReal_pos (ferroPartition_pos hg b J h).ne' (ferroPartition_lt_top hg b J h).ne
  have hZ' : (ferroPartition g b J h)⁻¹ = ENNReal.ofReal (ferroPartition g b J h).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hZ, ENNReal.ofReal_toReal (ferroPartition_lt_top hg b J h).ne]
  rw [ferroLaw, ferroMeasure_eq, ferroRef_eq_withDensity hg ht, gibbsMeasure, ← withDensity_mul _ (by fun_prop) (by fun_prop),
    ← withDensity_smul _ (by fun_prop), hZ']
  congr 1
  funext φ
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_pos.mpr hZ).le, ← Real.exp_add]
  congr 1
  rw [← Real.exp_log (inv_pos.mpr hZ), Real.log_inv, ← Real.exp_add]
  congr 1
  rw [spinEnergy]
  ring

/-- Powers of the norm are of exponential growth. -/
private theorem expBounded_norm_pow (p : ℕ) : ExpBounded fun φ : X → ℝ => ‖φ‖ ^ p := by
  have hp : (1 : ℝ) ≤ p.factorial := by exact_mod_cast p.factorial_pos
  refine ⟨p.factorial, fun φ => ?_⟩
  have hS : 0 ≤ ∑ x, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hn : ‖φ‖ ≤ ∑ x, |φ x| := (pi_norm_le_iff_of_nonneg hS).mpr fun x =>
    Finset.single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  rw [abs_of_nonneg (by positivity)]
  calc ‖φ‖ ^ p ≤ (∑ x, |φ x|) ^ p := by gcongr
    _ ≤ p.factorial * Real.exp (∑ x, |φ x|) := by
      rw [← div_le_iff₀' (by positivity)]
      exact Real.pow_div_factorial_le_exp _ hS p
    _ ≤ p.factorial * Real.exp (p.factorial * ∑ x, |φ x|) := by
      gcongr
      exact le_mul_of_one_le_left hS hp

variable [DecidableEq X]

theorem isGibbsEnergy_spinEnergy {g : ℝ≥0∞} (hg : 0 < g) (ht : g < ⊤) (b : ℝ) {J : Matrix X X ℝ} (hJ : J.IsSymm) (h : X → ℝ) :
    IsGibbsEnergy (spinEnergy g b J h) where
  contDiff := contDiff_spinEnergy g b J h
  semiconvex := ⟨_, spinEnergy_semiconvex g b hJ h⟩
  growth_gradient := spinEnergy_growth_gradient g b hJ h
  isProbabilityMeasure := ferroLaw_eq_gibbsMeasure hg ht b J h ▸ isProbabilityMeasure_ferroLaw hg b J h
  moments p := ferroLaw_eq_gibbsMeasure hg ht b J h ▸ integrable_ferroLaw hg b J h (by fun_prop) (expBounded_norm_pow p)

/-! ### The Langevin equation -/

/-- For `J = -(A + m)` and `h = 0` the drift of the diffusion with `B = 1` is the drift of the Langevin equation. -/
theorem diffusionDrift_spinEnergy (g : ℝ≥0∞) (b : ℝ) {A : Matrix X X ℝ} {m : ℝ} (hJ : (-(A + Matrix.diagonal fun _ => m)).IsSymm) :
    diffusionDrift 1 (spinEnergy g b (-(A + Matrix.diagonal fun _ => m)) 0) = langevinDrift A m g.toReal := by
  funext φ x
  change _ = -((∑' y, A x y * φ y) + m * φ x + g.toReal * φ x ^ 3)
  rw [diffusionDrift, Matrix.transpose_one, Matrix.one_mul, Matrix.one_mulVec, Pi.neg_apply, spinGradient_spinEnergy g b hJ, Matrix.neg_mulVec,
    Matrix.add_mulVec, Pi.neg_apply, Pi.add_apply, Matrix.mulVec_diagonal, tsum_fintype, Pi.zero_apply]
  simp only [Matrix.mulVec, dotProduct]
  ring

omit [DecidableEq X] in
/-- In a finite system a continuous path is in the class of line 364. -/
private theorem interaction_integrable_of_continuous (A : Matrix X X ℝ) {u : ℝ≥0 → X → ℝ} (hu : Continuous u) (x : X) (T : ℝ≥0) :
    ∫⁻ s in Set.Icc (0 : ℝ) T, ∑' y, ‖A x y * u s.toNNReal y‖ₑ < ⊤ := by
  have hc (y : X) : Continuous fun s : ℝ => A x y * u s.toNNReal y :=
    continuous_const.mul ((continuous_apply y).comp (hu.comp continuous_real_toNNReal))
  simp_rw [tsum_fintype]
  rw [lintegral_finsetSum _ fun y _ => (hc y).enorm.measurable]
  exact ENNReal.sum_lt_top.mpr fun y _ => ((hc y).continuousOn.integrableOn_compact isCompact_Icc).hasFiniteIntegral

/-- The Langevin equation is the diffusion of the energy with `B = 1`. -/
theorem isLangevinPath_iff_isDiffusionPath (g : ℝ≥0∞) (b : ℝ) {A : Matrix X X ℝ} {m : ℝ} (hJ : (-(A + Matrix.diagonal fun _ => m)).IsSymm)
    {w : X → ℝ≥0 → ℝ} (u : ℝ≥0 → X → ℝ) (hw : ∀ x, w x 0 = 0) :
    IsLangevinPath A m g.toReal w u ↔ IsDiffusionPath 1 (spinEnergy g b (-(A + Matrix.diagonal fun _ => m)) 0) w u := by
  have hf : (fun t : ℝ≥0 => √2 • ((1 : Matrix X X ℝ)ᵀ *ᵥ fun y => w y t)) = fun t x => √2 * w x t := by
    funext t x
    rw [Matrix.transpose_one, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [IsDiffusionPath, diffusionDrift_spinEnergy g b hJ, hf]
  refine ⟨isForcedPath_of_isLangevinPath hw, fun hu => ⟨fun x => (continuous_apply x).comp hu.continuous,
    interaction_integrable_of_continuous A hu.continuous, fun t x => ?_⟩⟩
  simpa only [hw x, mul_zero, sub_zero] using hu.integral_eq t x

/-- **The energy of the spins** (lines 5673, 5867). -/
theorem spinEnergy : Phi44Eps.SpinEnergy.Stmt := by
  intro X _ _ g b J h hg ht hJ
  refine ⟨isGibbsEnergy_spinEnergy hg ht b hJ h, ferroLaw_eq_gibbsMeasure hg ht b J h, spinGradient_spinEnergy g b hJ h, spinHessian_spinEnergy g b hJ h, ?_⟩
  rintro A m rfl rfl w u hw
  exact isLangevinPath_iff_isDiffusionPath g b hJ u hw

end Phi44Eps.Proofs
