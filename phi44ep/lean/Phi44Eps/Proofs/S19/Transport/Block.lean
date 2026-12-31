module

public import Phi44Eps.Statements.S19.TransportStatements
public import Phi44Eps.Statements.Foundations.FndB.Energies
public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Sources.Finite

/-!
# The matrices of a block

Paper `paper/phi44eps.tex`, lines 8090–8112. For a block as in Lemma 19.3: the rows of `D_{r,R}` have the sum `(1-ρ) d_r`, those of `G_r` the sum `χ_r`, `0 ≤ G_r(k) ≤ G_r` (Lemma 5.5(ii)), and the energy of the
law of `h_r` given `h_R = h` is a positive perturbation with `Pbar = D_{r,R} G_r = 1 - 𝒮`, whose rows have the sum `(1-ρ) y_r < 1`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Transport

variable {B : UpperBlock}

/-- The energy of the law of `h_r` given `h_R = h`. -/
@[expose] noncomputable def blockEnergy (B : UpperBlock) (h : B.Fld) : B.Fld → ℝ := Phi44Eps.observationEnergy B.N B.ε B.g B.lam B.r (.ofReal B.R) h

theorem mem_eps (hB : B.IsContractive) : B.ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hB.nonneg, hB.le⟩

theorem length_lt (hB : B.IsContractive) : ENNReal.ofReal B.r < .ofReal B.R := (ENNReal.ofReal_lt_ofReal_iff (hB.pos.trans hB.lt)).2 hB.lt

theorem isChainBase (hB : B.IsContractive) (h : B.Fld) : IsChainBase (.ofReal B.R) h := ⟨ENNReal.ofReal_pos.2 (hB.pos.trans hB.lt), fun h0 => absurd h0 ENNReal.ofReal_ne_top⟩

theorem isFerromagnetic (hB : B.IsContractive) : IsFerromagnetic (torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε B.r)) :=
  ObsEnergy.isFerromagnetic_torusMatrix_cut (mem_eps hB) B.lam hB.pos

/-! ### The numbers `d_r` and `ρ` -/

private theorem cutMass_pos (hB : B.IsContractive) {s : ℝ} (hs : 0 < s) : 0 < cutMass B.ε s := by
  refine div_pos (Real.rpow_pos_of_pos hs _) (Real.Gamma_pos_of_pos ?_)
  rw [alphaExp]
  linarith only [hB.le]

theorem d_pos (hB : B.IsContractive) : 0 < B.d := cutMass_pos hB hB.pos

theorem rho_mul (hB : B.IsContractive) : B.ρ * B.d = B.dR := div_mul_cancel₀ _ (d_pos hB).ne'

theorem rho_nonneg (hB : B.IsContractive) : 0 ≤ B.ρ := div_nonneg (cutMass_pos hB (hB.pos.trans hB.lt)).le (d_pos hB).le

/-! ### The matrix `D_{r,R}` -/

theorem D_nonneg (hB : B.IsContractive) (x y : TorusSite B.N) : 0 ≤ B.D x y :=
  ObsEnergy.torusWindowMatrix_nonneg hB.nonneg (by linarith only [hB.le]) hB.pos (length_lt hB) x y

theorem D_posDef (hB : B.IsContractive) : B.D.PosDef := ObsEnergy.torusWindowMatrix_posDef hB.nonneg (by linarith only [hB.le]) hB.pos (length_lt hB)

theorem isUnit_D (hB : B.IsContractive) : IsUnit B.D.det := isUnit_iff_ne_zero.2 (D_posDef hB).det_pos.ne'

theorem D_transpose (hB : B.IsContractive) : B.Dᵀ = B.D := by simpa using (D_posDef hB).isHermitian.eq

/-- The columns of `D_{r,R}` have the sum `(1-ρ) d_r` (line 8095). -/
theorem D_col_sum (hB : B.IsContractive) (y : TorusSite B.N) : ∑ x, B.D x y = (1 - B.ρ) * B.d := by
  have hR := hB.pos.trans hB.lt
  have h1 := ((kernelRowSums B.ε (mem_eps hB)).2.2.2 B.N).2
  have h2 : ∑ x, B.D x y = ∑ x, torusWindowKernel B.N B.ε B.r (.ofReal B.R) x := (Equiv.subRight y).sum_comp fun x => torusWindowKernel B.N B.ε B.r (.ofReal B.R) x
  rw [h2]
  simp only [torusWindowKernel_ofReal B.N B.ε B.r hR]
  rw [Finset.sum_sub_distrib, (h1 _ hB.pos).2, (h1 _ hR).2, sub_mul, one_mul, rho_mul hB]
  rfl

/-- The rows of `D_{r,R}` have the sum `(1-ρ) d_r` (line 8095). -/
theorem D_row_sum (hB : B.IsContractive) (x : TorusSite B.N) : ∑ y, B.D x y = (1 - B.ρ) * B.d := by
  rw [← D_col_sum hB x]
  exact Finset.sum_congr rfl fun y _ => (congrFun (congrFun (D_transpose hB) x) y).symm

theorem one_sub_rho_nonneg (hB : B.IsContractive) : 0 ≤ 1 - B.ρ :=
  nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun y _ => D_nonneg hB 0 y).trans_eq (D_row_sum hB 0)) (d_pos hB)

/-! ### The matrices `G_r(k)` -/

theorem G_symm (B : UpperBlock) (k : B.Fld) (x y : TorusSite B.N) : B.G k x y = B.G k y x := covariance_comm _ _

private theorem G_bounds (hB : B.IsContractive) (k : B.Fld) (x y : TorusSite B.N) : 0 ≤ B.G k x y ∧ B.G k x y ≤ pairMoment (B.law 0) x y :=
  (arbitraryFieldCovariance (TorusSite B.N) B.g (-B.lam) _ k hB.ferroParam (isFerromagnetic hB)).2.2 x y

/-- Without a source the mean is zero. -/
private theorem mean_zero (hB : B.IsContractive) (x : TorusSite B.N) : ∫ φ, φ x ∂B.law 0 = 0 := by
  have h1 : (B.law 0).map (fun φ => -φ) = B.law 0 := by
    have h2 := Sources.ferroLaw_map_neg hB.ferroParam.1 (-B.lam) (torusMatrix B.N B.ε B.lam (torusCutKernel B.N B.ε B.r)) 0
    rwa [neg_zero] at h2
  have h3 : ∫ φ, φ x ∂(B.law 0).map (fun φ => -φ) = ∫ φ : B.Fld, -φ x ∂B.law 0 :=
    integral_map (by fun_prop : Measurable fun φ : B.Fld => -φ).aemeasurable (measurable_pi_apply x).aestronglyMeasurable
  rw [h1, integral_neg] at h3
  linarith only [h3]

private theorem G_zero (hB : B.IsContractive) (x y : TorusSite B.N) : B.G 0 x y = pairMoment (B.law 0) x y := by
  have hP : IsProbabilityMeasure (B.law 0) := isProbabilityMeasure_ferroLaw hB.ferroParam.1 _ _ _
  have hL (z : TorusSite B.N) : MemLp (fun φ : B.Fld => φ z) 2 (B.law 0) := FieldCovariance.memLp_apply hB.ferroParam.1 _ _ _ z
  change cov[fun φ => φ x, fun φ => φ y; B.law 0] = _
  rw [covariance_eq_sub (hL x) (hL y), mean_zero hB x, zero_mul, sub_zero]
  rfl

theorem G_nonneg (hB : B.IsContractive) (k : B.Fld) (x y : TorusSite B.N) : 0 ≤ B.G k x y := (G_bounds hB k x y).1

/-- `G_r(k) ≤ G_r` for every entry (Lemma 5.5(ii)). -/
theorem G_le (hB : B.IsContractive) (k : B.Fld) (x y : TorusSite B.N) : B.G k x y ≤ B.G 0 x y := (G_bounds hB k x y).2.trans_eq (G_zero hB x y).symm

/-- All rows of `G_r` have the same sum `χ_r`. -/
private theorem G_row_sum (B : UpperBlock) (x : TorusSite B.N) : ∑ y, B.G 0 x y = ∑ y, B.G 0 0 y := by
  have h (y : TorusSite B.N) : B.G 0 x y = B.G 0 0 (y - x) := by
    have h1 : (B.law 0).map (fun φ z => φ (z + x)) = B.law 0 := freeStateInvariant.2 B.N B.ε B.g B.lam (torusCutKernel B.N B.ε B.r) 0 x
    change cov[fun φ => φ x, fun φ => φ y; B.law 0] = cov[fun φ => φ 0, fun φ => φ (y - x); B.law 0]
    conv_rhs => rw [← h1]
    rw [covariance_map_fun (measurable_pi_apply _).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable
      (by fun_prop : Measurable fun (φ : B.Fld) z => φ (z + x)).aemeasurable]
    simp only [zero_add, sub_add_cancel]
  simp only [h]
  exact (Equiv.subRight x).sum_comp fun y => B.G 0 0 y

/-- The rows of `D_{r,R} G_r` have the sum `(1-ρ) y_r` (line 8111). -/
private theorem DG_row_sum (hB : B.IsContractive) (x : TorusSite B.N) : ∑ y, (B.D * B.G 0) x y = (1 - B.ρ) * B.y := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, G_row_sum B]
  rw [← Finset.sum_mul, D_row_sum hB, mul_assoc]
  rfl

/-! ### The energy -/

private theorem energy_facts (hB : B.IsContractive) (h : B.Fld) : IsGibbsEnergy (blockEnergy B h) ∧ B.obs h = gibbsMeasure (blockEnergy B h) ∧
    ∀ k, spinGradient (blockEnergy B h) k = B.D⁻¹ *ᵥ (k - h) - fieldMean (B.law k) ∧ spinHessian (blockEnergy B h) k = B.D⁻¹ - B.G k := by
  obtain ⟨-, -, h1, -, h2, h3⟩ := observationEnergy B.N B.ε B.g B.lam (.ofReal B.R) h B.r hB.nonneg hB.le hB.ferroParam (isChainBase hB h) hB.pos (length_lt hB)
  exact ⟨h1, h2, fun k => ⟨(h3 k).1, (h3 k).2.1⟩⟩

/-- The law of `h_r` given `h_R = h` has the density `e^{-U}` (e.upper.density, line 8099). -/
theorem obs_eq (hB : B.IsContractive) (h : B.Fld) : B.obs h = gibbsMeasure (blockEnergy B h) := (energy_facts hB h).2.1

/-- The energy has the Hessian `D⁻¹ - G_r(k)`, and `0 ≤ D G_r(k) ≤ D G_r` (line 8142). -/
theorem isPerturbation (hB : B.IsContractive) (h : B.Fld) : IsPositivePerturbation B.D (B.D * B.G 0) B.G (blockEnergy B h) where
  energy := (energy_facts hB h).1
  posDef := D_posDef hB
  hessian k := ((energy_facts hB h).2.2 k).2
  nonneg k x y := Finset.sum_nonneg fun z _ => mul_nonneg (D_nonneg hB x z) (G_nonneg hB k z y)
  le k x y := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (G_le hB k z y) (D_nonneg hB x z)
  row_sum := ⟨(1 - B.ρ) * B.y, hB.mass_lt, fun x => (DG_row_sum hB x).le⟩

theorem isProbabilityMeasure_obs (hB : B.IsContractive) (h : B.Fld) : IsProbabilityMeasure (B.obs h) := by
  rw [obs_eq hB]
  exact (isPerturbation hB h).energy.isProbabilityMeasure

theorem isProbabilityMeasure_law (hB : B.IsContractive) (k : B.Fld) : IsProbabilityMeasure (B.law k) := isProbabilityMeasure_ferroLaw hB.ferroParam.1 _ _ _

theorem isProbabilityMeasure_lawR (hB : B.IsContractive) (h : B.Fld) : IsProbabilityMeasure (B.lawR h) := isProbabilityMeasure_ferroLaw hB.ferroParam.1 _ _ _

/-- The gradient `D⁻¹(k - h) - m_r(k)` is continuous in `(h,k)`. -/
theorem continuous_gradient (hB : B.IsContractive) : Continuous fun p : B.Fld × B.Fld => spinGradient (blockEnergy B p.1) p.2 := by
  have hg (h k : B.Fld) : spinGradient (blockEnergy B h) k = B.D⁻¹ *ᵥ (k - h) - fieldMean (B.law k) := ((energy_facts hB h).2.2 k).1
  have h0 : Continuous fun k => spinGradient (blockEnergy B 0) k :=
    continuous_pi fun x => ((isPerturbation hB 0).energy.contDiff.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have e : (fun p : B.Fld × B.Fld => spinGradient (blockEnergy B p.1) p.2) = fun p => spinGradient (blockEnergy B 0) p.2 - B.D⁻¹ *ᵥ p.1 := by
    funext p
    rw [hg, hg, sub_zero, Matrix.mulVec_sub]
    abel
  rw [e]
  exact (h0.comp continuous_snd).sub (continuous_const.matrix_mulVec continuous_fst)

/-- `G_r(k)` is continuous in `k`. -/
theorem continuous_G (hB : B.IsContractive) : Continuous B.G := by
  have hU := (isPerturbation hB 0).energy.contDiff
  have e : B.G = fun k => B.D⁻¹ - spinHessian (blockEnergy B 0) k := funext fun k => by rw [(isPerturbation hB 0).hessian k, sub_sub_cancel]
  rw [e]
  refine continuous_const.sub (continuous_pi fun x => continuous_pi fun y => ?_)
  have h1 : ContDiff ℝ 1 fun φ => spinGradient (blockEnergy B 0) φ y := (hU.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const

end Phi44Eps.Proofs.Transport
