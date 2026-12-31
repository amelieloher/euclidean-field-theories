module

public import Phi44Eps.Statements.S16.Mobility
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.Partition.Torus
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Windows.Bounds

/-!
# Lemma 16.1: the kernel and the multiplier of the mobility

Paper `paper/phi44eps.tex`, lines 6042–6049 and 6058–6066. `Σ_R = θ⁻¹ D_{s₀,R}` is a mixture of the heat kernels `K_t`, `s₀ < t ≤ R`.

* `obsMobilityKernel`: the statements before (i) without constants. The upper bound `Σ_R ≤ 1` is `D_{s₀,R} ≤ θ K_{s₀} ≤ θ`, the monotonicity is `D_{s₀,R'} = D_{s₀,R} + D_{R,R'}`, and the sum over the
  sites is `(d_{s₀} - d_R)/θ`.
* `sub_smul_smoothMatrix_le_window`: `(d_r - d_s) K_s ≤ D_{r,s}` for `0 < r ≤ s`, the bound of line 6062 for the part of the mixture up to `t = s`. The proof does not use the integral: the function
  `r ↦ ⟨f, D_r f⟩ - d_r ⟨f, K_s f⟩` has the derivative `-α d_r r⁻¹ ⟨f, (K_r - K_s) f⟩ ≤ 0` for `r ≤ s`.
-/

public section

open Finset
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace Mobility

/-! ### The heat kernels as quadratic forms -/

section Heat

variable {N : ℕ} [NeZero N]

/-- The form of a kernel on the torus as a double sum. -/
private theorem form_eq (k : TorusField N) (f : TorusField N) : f ⬝ᵥ (Matrix.of (fun x y => k (x - y)) *ᵥ f) = ∑ x, ∑ y, f x * k (x - y) * f y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum, mul_assoc]

/-- `⟨f, e^{tΔ} f⟩` does not increase in the time `t`. -/
private theorem heatForm_antitone (f : TorusField N) : Antitone fun t : ℝ => ∑ x, ∑ y, f x * torusHeatKernel N t (x - y) * f y := by
  intro s t hst
  have h (r : ℝ) := (torusFourier N).2.2.2.1 (fun u => Real.exp (-r * u)) f
  change (∑ x, ∑ y, f x * torusLaplaceKernel N (fun u => Real.exp (-t * u)) (x - y) * f y) ≤ ∑ x, ∑ y, f x * torusLaplaceKernel N (fun u => Real.exp (-s * u)) (x - y) * f y
  rw [h t, h s]
  gcongr with k
  exact Fourier.lapSymbol_nonneg _

private theorem heatForm_zero (f : TorusField N) : ∑ x, ∑ y, f x * torusHeatKernel N 0 (x - y) * f y = ∑ x, f x ^ 2 := by
  have h := (torusFourier N).2.2.2.1 (fun u => Real.exp (-0 * u)) f
  change (∑ x, ∑ y, f x * torusLaplaceKernel N (fun u => Real.exp (-0 * u)) (x - y) * f y) = _
  rw [h, (torusFourier N).2.1 f]
  simp

theorem smoothMatrix_isHermitian (s : ℝ) : (smoothMatrix N s).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext x y
  rw [Matrix.transpose_apply, smoothMatrix, Matrix.circulant_apply, Matrix.circulant_apply, ← neg_sub]
  exact (torusFourier N).2.2.2.2.2.1 (fun u => Real.exp (-s ^ 2 * u)) _

private theorem smooth_form (s : ℝ) (f : TorusField N) : f ⬝ᵥ (smoothMatrix N s *ᵥ f) = ∑ x, ∑ y, f x * torusHeatKernel N (s ^ 2) (x - y) * f y :=
  form_eq (torusSmoothingKernel N s) f

/-- `K_s ≤ 1` as quadratic forms. -/
theorem smoothMatrix_le_one (s : ℝ) : smoothMatrix N s ≤ 1 := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub (smoothMatrix_isHermitian s)) fun f => ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, smooth_form, sub_nonneg]
  refine (heatForm_antitone f (sq_nonneg s)).trans ?_
  simp only [heatForm_zero, dotProduct, pow_two, le_refl]

theorem smoothMatrix_posSemidef (s : ℝ) : (smoothMatrix N s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (smoothMatrix_isHermitian s) fun f => ?_
  rw [star_trivial, smooth_form]
  change 0 ≤ ∑ x, ∑ y, f x * torusLaplaceKernel N (fun u => Real.exp (-s ^ 2 * u)) (x - y) * f y
  rw [(torusFourier N).2.2.2.1]
  positivity

end Heat

/-! ### The lower bound of the window -/

section Lower

variable {N : ℕ} [NeZero N] {ε : ℝ}

private theorem hasDerivAt_cutMass (ε : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (cutMass ε) (-(alphaExp ε * cutMass ε r) / r) r := by
  have h := (Real.hasDerivAt_rpow_const (p := -alphaExp ε) (.inl hr.ne')).div_const (Real.Gamma (1 - alphaExp ε / 2))
  refine h.congr_deriv ?_
  rw [cutMass, Real.rpow_sub_one hr.ne']
  ring

theorem cutMass_nonneg (hε1 : ε < 1) {r : ℝ} (hr : 0 < r) : 0 ≤ cutMass ε r :=
  div_nonneg (Real.rpow_nonneg hr.le _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)).le

/-- `(d_r - d_s) K_s ≤ D_{r,s}` as quadratic forms, for `0 < r ≤ s` (line 6062). -/
theorem sub_smul_smoothMatrix_le_window (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (cutMass ε r - cutMass ε s) • smoothMatrix N s ≤ torusWindowMatrix N ε r (.ofReal s) := by
  have hs := hr.trans_le hrs
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((ObsLaws.posSemidef_window hε hε1 hr (ENNReal.ofReal_le_ofReal hrs)).isHermitian.sub
    ((smoothMatrix_isHermitian s).smul (IsSelfAdjoint.all _))) fun f => ?_
  let q (t : ℝ) : ℝ := ∑ x, ∑ y, f x * torusHeatKernel N t (x - y) * f y
  let G (u : ℝ) : ℝ := (∑ x, ∑ y, f x * torusCutKernel N ε u (x - y) * f y) - cutMass ε u * q (s ^ 2)
  have hG (u : ℝ) (hu : 0 < u) : HasDerivAt G (-(alphaExp ε * cutMass ε u) / u * (q (u ^ 2) - q (s ^ 2))) u := by
    have h1 := (HasDerivAt.fun_sum (u := univ) fun x _ => HasDerivAt.fun_sum (u := univ) fun y _ =>
      ((Partition.hasDerivAt_torusCutKernel N hε (by linarith) hu (x - y)).const_mul (f x)).mul_const (f y)).sub ((hasDerivAt_cutMass ε hu).mul_const (q (s ^ 2)))
    refine h1.congr_deriv ?_
    rw [mul_sub]
    congr 1
    simp only [q, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [torusSmoothingKernel]
    ring
  have hanti : AntitoneOn G (Set.Icc r s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc r s) (fun u hu => (hG u (hr.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => ?_) fun u hu => ?_
    all_goals rw [interior_Icc] at hu
    · exact (hG u (hr.trans hu.1)).differentiableAt.differentiableWithinAt
    · have hu0 := hr.trans hu.1
      rw [(hG u hu0).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.2 (heatForm_antitone f (pow_le_pow_left₀ hu0.le hu.2.le 2)))
      rw [neg_div]
      exact neg_nonpos.2 (div_nonneg (mul_nonneg hα (cutMass_nonneg (by linarith) hu0)) hu0.le)
  have h := hanti (Set.left_mem_Icc.2 hrs) (Set.right_mem_Icc.2 hrs) hrs
  have hw : f ⬝ᵥ (torusWindowMatrix N ε r (.ofReal s) *ᵥ f) =
      (∑ x, ∑ y, f x * torusCutKernel N ε r (x - y) * f y) - ∑ x, ∑ y, f x * torusCutKernel N ε s (x - y) * f y := by
    rw [← sum_sub_distrib]
    simp only [dotProduct, Matrix.mulVec, torusWindowMatrix, torusWindowKernel_ofReal N ε r hs, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smooth_form, hw, smul_eq_mul]
  simp only [G, q] at h
  linarith

end Lower

/-! ### The mobility -/

variable {M : ObsModel}

/-- `d_ρ = (s₀/ρ)^α θ`. -/
theorem d_eq (h0 : 0 < M.s₀) {ρ : ℝ} (hρ : 0 < ρ) : M.d ρ = (M.s₀ / ρ) ^ M.α * M.θ := by
  change ρ ^ (-M.α) / _ = (M.s₀ / ρ) ^ M.α * (M.s₀ ^ (-M.α) / _)
  rw [Real.div_rpow h0.le hρ.le, Real.rpow_neg h0.le, Real.rpow_neg hρ.le]
  have h1 := (Real.rpow_pos_of_pos h0 M.α).ne'
  have h2 := (Real.rpow_pos_of_pos hρ M.α).ne'
  field_simp

/-- `Σ_R` increases with `R`, for `s₀ < R`. -/
theorem mobility_mono (hM : M.IsAdmissible) {R R' : ℝ≥0∞} (hR : .ofReal M.s₀ < R) (hRR : R ≤ R') : M.mobility R ≤ M.mobility R' := by
  rcases eq_or_ne R ⊤ with rfl | htop
  · rw [top_le_iff.1 hRR]
  have hr : 0 < R.toReal := ENNReal.toReal_pos (pos_of_gt hR).ne' htop
  have h := Chain.window_add (N := M.N) M.ε M.s₀ hr R'
  have hp := ObsLaws.posSemidef_window (N := M.N) hM.ε_nonneg hM.ε_le hr ((ENNReal.ofReal_toReal htop).trans_le hRR)
  rw [ENNReal.ofReal_toReal htop] at h
  rw [Matrix.le_iff, ObsModel.mobility, ObsModel.mobility, ← smul_sub, ObsModel.window, ObsModel.window, h, add_sub_cancel_left]
  exact hp.smul (inv_nonneg.2 (ObsLaws.θ_pos hM).le)

/-- `Σ_R ≤ 1` as quadratic forms. -/
theorem mobility_le_one (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : .ofReal M.s₀ < R) : M.mobility R ≤ 1 := by
  have h0 := hM.s₀_pos
  have hθ := ObsLaws.θ_pos hM
  have h1 : M.window M.s₀ R ≤ M.θ • smoothMatrix M.N M.s₀ := (obsWindowBounds M hM (M.s₀ / 2) M.s₀ R (by linarith) (by linarith) hR.le).2.1
  have h2 := (Matrix.le_iff.1 h1).smul (inv_nonneg.2 hθ.le)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul] at h2
  exact (Matrix.le_iff.2 h2 : M.mobility R ≤ smoothMatrix M.N M.s₀).trans (smoothMatrix_le_one _)

/-- `∑ₓ Σ_R(x) = 1 - (s₀/R)^α`. -/
theorem sum_mobility (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : .ofReal M.s₀ < R) : ∑ x, M.mobility R x 0 = 1 - (M.s₀ / R.toReal) ^ M.α := by
  have h0 := hM.s₀_pos
  have hθ := ObsLaws.θ_pos hM
  have hε1 : M.ε < 1 := by linarith [hM.ε_le]
  have h1 : ∑ x, M.mobility R x 0 = M.θ⁻¹ * (M.θ - ∑ x, torusCutKernelTop M.N M.ε R x) := by
    rw [show M.θ = ∑ x, torusCutKernel M.N M.ε M.s₀ x from (Periodisation.sum_torusCutKernel M.N hM.ε_nonneg hε1 h0).symm, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Periodisation.sum_torusCutKernel M.N hM.ε_nonneg hε1 h0]
    simp only [ObsModel.mobility, ObsModel.window, Matrix.smul_apply, torusWindowMatrix, torusWindowKernel, sub_zero, smul_eq_mul]
    rfl
  rw [h1]
  rcases eq_or_ne R ⊤ with rfl | htop
  · have hα : M.α ≠ 0 := by
      have := hM.ε_nonneg
      unfold ObsModel.α alphaExp
      linarith
    simp [torusCutKernelTop, hθ.ne', Real.zero_rpow hα]
  · have hr : 0 < R.toReal := ENNReal.toReal_pos (pos_of_gt hR).ne' htop
    have h2 : ∑ x, torusCutKernelTop M.N M.ε R x = M.d R.toReal := by
      simp only [torusCutKernelTop, htop, ite_false]
      exact Periodisation.sum_torusCutKernel M.N hM.ε_nonneg hε1 hr
    rw [h2, d_eq h0 hr]
    field_simp

end Mobility

/-- **Lemma 16.1, the statements before (i) without constants** (`l.obs.mob`, line 6042). -/
theorem obsMobilityKernel : ObsMobility.partKernel.Stmt := by
  intro M hM R hR
  have hθ := ObsLaws.θ_pos hM
  have hε1 : M.ε < 1 := by linarith [hM.ε_le]
  exact ⟨(ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg hε1 hM.s₀_pos hR).smul (inv_pos.2 hθ), Mobility.mobility_le_one hM hR, fun R' h => Mobility.mobility_mono hM hR h,
    fun x => mul_nonneg (inv_nonneg.2 hθ.le) (ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg hε1 hM.s₀_pos hR x 0), Mobility.sum_mobility hM hR⟩

end Phi44Eps.Proofs
