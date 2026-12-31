module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Mobility.Form
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Bounds
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Noise.Algebra
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.Windows.Bounds

/-!
# The matrices and the forms of one layer

Paper `paper/phi44eps.tex`, proof of Lemma 16.6, Steps 1 and 2 (lines 6407–6437), for the lengths `s₀ < s < s' = es ≤ ρ < R`. The field `ζ̂` is split in three noises (`hatNoise_split`). The three quadratic forms of the
second step are at most a multiple of `d_ρ |K_s^{1/2}v|²`, since `D_{ρ,R} ≤ d_ρ K_ρ ≤ d_ρ K_s` (`form_coarse`, `form_middle`, `sq_deriv_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.NoiseLayer

variable {M : ObsModel} {R : ℝ≥0∞}

/-- The lengths of one layer. -/
structure Lengths (M : ObsModel) (s s' ρ : ℝ) (R : ℝ≥0∞) : Prop where
  hs : 4 * M.s₀ ≤ s
  hs' : s' = Real.exp 1 * s
  hρ : s' ≤ ρ
  hR : .ofReal ρ < R

/-- The matrix `D_{ρ,R}Σ_sΣ_ρ⁻¹(D_s - D_{s'})⁻¹` in front of `ζ_{s'|s}`. -/
noncomputable def midMat (M : ObsModel) (s s' ρ : ℝ) (R : ℝ≥0∞) : M.Mat :=
  M.window ρ R * (M.window M.s₀ (.ofReal ρ))⁻¹ * M.window M.s₀ (.ofReal s) * (M.window s (.ofReal s'))⁻¹

/-- The matrix in front of the noise of `h_s` for the base `(s',h_{s'})`. -/
noncomputable def fineMat (M : ObsModel) (s s' ρ : ℝ) (R : ℝ≥0∞) : M.Mat :=
  M.window ρ R * (M.window M.s₀ (.ofReal ρ))⁻¹ * M.window M.s₀ (.ofReal s') * (M.window s (.ofReal s'))⁻¹

section Lengths

variable {s s' ρ : ℝ}

theorem Lengths.basic (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) : 0 < M.s₀ ∧ M.s₀ < s ∧ s < s' ∧ 0 < s ∧ 0 < s' ∧ 0 < ρ ∧ 4 * M.s₀ ≤ ρ := by
  have h0 := hM.s₀_pos
  have h1 := H.hs
  have h2 : s < s' := by
    rw [H.hs']
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 := H.hρ
  exact ⟨h0, by linarith, h2, by linarith, by linarith, by linarith, by linarith⟩

private theorem window_posDef (hM : M.IsAdmissible) {r : ℝ} (hr : 0 < r) (hR : .ofReal r < R) : (M.window r R).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hr hR

private theorem Lengths.windows (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) :
    Windows (M.window M.s₀ (.ofReal s)) (M.window s (.ofReal s')) (M.window s' (.ofReal ρ)) (M.window ρ R) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := H.basic hM
  exact ⟨window_posDef hM h0 ((ENNReal.ofReal_lt_ofReal_iff h3).2 h1), window_posDef hM h3 ((ENNReal.ofReal_lt_ofReal_iff h4).2 h2),
    ObsLaws.posSemidef_window hM.ε_nonneg hM.ε_le h4 (ENNReal.ofReal_le_ofReal H.hρ), window_posDef hM h5 H.hR, ObsLaws.commute_window _ _ _ _, ObsLaws.commute_window _ _ _ _, ObsLaws.commute_window _ _ _ _,
    ObsLaws.commute_window _ _ _ _, ObsLaws.commute_window _ _ _ _, ObsLaws.commute_window _ _ _ _⟩

/-- All windows as sums of the four windows. -/
private theorem Lengths.sums (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) :
    M.window M.s₀ (.ofReal s') = M.window M.s₀ (.ofReal s) + M.window s (.ofReal s') ∧
    M.window M.s₀ (.ofReal ρ) = M.window M.s₀ (.ofReal s) + M.window s (.ofReal s') + M.window s' (.ofReal ρ) ∧
    M.window M.s₀ R = M.window M.s₀ (.ofReal s) + M.window s (.ofReal s') + M.window s' (.ofReal ρ) + M.window ρ R ∧
    M.window s' R = M.window s' (.ofReal ρ) + M.window ρ R ∧ M.window s R = M.window s (.ofReal s') + M.window s' (.ofReal ρ) + M.window ρ R := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := H.basic hM
  have e1 : M.window M.s₀ (.ofReal s') = M.window M.s₀ (.ofReal s) + M.window s (.ofReal s') := Chain.window_add M.ε M.s₀ h3 _
  have e2 : M.window M.s₀ (.ofReal ρ) = M.window M.s₀ (.ofReal s') + M.window s' (.ofReal ρ) := Chain.window_add M.ε M.s₀ h4 _
  have e3 : M.window M.s₀ R = M.window M.s₀ (.ofReal ρ) + M.window ρ R := Chain.window_add M.ε M.s₀ h5 _
  have e4 : M.window s' R = M.window s' (.ofReal ρ) + M.window ρ R := Chain.window_add M.ε s' h5 _
  have e5 : M.window s R = M.window s (.ofReal s') + M.window s' R := Chain.window_add M.ε s h4 _
  exact ⟨e1, by rw [e2, e1], by rw [e3, e2, e1], e4, by rw [e5, e4, add_assoc]⟩

private theorem hat_eq (hM : M.IsAdmissible) {ρ : ℝ} (h0 : M.s₀ < ρ) (R : ℝ≥0∞) : M.mobility R * (M.mobility (.ofReal ρ))⁻¹ = M.window M.s₀ R * (M.window M.s₀ (.ofReal ρ))⁻¹ := by
  have hθ := ObsLaws.θ_pos hM
  have hu := ObsLaws.isUnit_det (window_posDef hM hM.s₀_pos ((ENNReal.ofReal_lt_ofReal_iff (hM.s₀_pos.trans h0)).2 h0))
  rw [ObsModel.mobility, ObsModel.mobility, ObsLaws.inv_smul_smul hu hθ.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]

/-- **The noise `ζ̂` in three parts** (lines 6410 and 6420), for all values `k`, `k'`, `q`, `η` of `h_ρ`, `h_{s'}`, `h_s`, `h_{s₀}`. -/
theorem hatNoise_split (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) (h k k' q η : M.Fld) :
    M.hatNoise ρ R h k η = (M.mobility R * (M.mobility (.ofReal ρ))⁻¹) *ᵥ noiseAt M s ρ R h k q + midMat M s s' ρ R *ᵥ noiseAt M s s' R h k' q +
      fineMat M s s' ρ R *ᵥ noiseAt M M.s₀ s (.ofReal s') k' q η := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  obtain ⟨e1, e2, e3, e4, e5⟩ := H.sums hM
  have key := noise_split (H.windows hM) (k - h) (η - h) (q - h) (k' - h)
  rw [← e3, ← e2, ← e5, ← e4, ← e1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at key
  rw [ObsModel.hatNoise, hat_eq hM (by linarith)]
  exact key

/-- The matrix in front of the derivative `∂_{h_s}f_i` is `D_{ρ,R}Σ_ρ⁻¹Σ_s` (line 6417). -/
private theorem Lengths.coeff (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) :
    backCov M M.s₀ s (.ofReal s') * (fineMat M s s' ρ R)ᵀ = M.window ρ R * (M.window M.s₀ (.ofReal ρ))⁻¹ * M.window M.s₀ (.ofReal s) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := H.sums hM
  rw [backCov, fineMat, e1, e2]
  exact coeff_eq (H.windows hM)

/-! ### Comparison of the windows -/

theorem d_nonneg (hM : M.IsAdmissible) {r : ℝ} (hr : 0 < r) : 0 ≤ M.d r := Mobility.cutMass_nonneg (by linarith [hM.ε_le]) hr

private theorem form_mono {A B : M.Mat} (h : A ≤ B) (v : M.Fld) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  have h1 := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg v
  rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h1

/-- `K_ρ ≤ K_s` for `s ≤ ρ`. -/
private theorem smoothMatrix_anti {N : ℕ} [NeZero N] {s ρ : ℝ} (hs : 0 ≤ s) (hsρ : s ≤ ρ) : smoothMatrix N ρ ≤ smoothMatrix N s := by
  have h1 : 0 ≤ ρ ^ 2 - s ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hs hsρ 2)
  have e : smoothMatrix N ρ = smoothMatrix N s * smoothMatrix N (√(ρ ^ 2 - s ^ 2)) := by
    rw [← MobilityBounds.heat_sq, ← MobilityBounds.heat_sq, ← MobilityBounds.heat_sq, MobilityBounds.heat_mul, Real.sq_sqrt h1, add_sub_cancel]
  have hc : Commute (smoothMatrix N s) (smoothMatrix N (√(ρ ^ 2 - s ^ 2))) := (MobilityBounds.isConv_heat (s ^ 2)).commute (MobilityBounds.isConv_heat _)
  have h2 := ObsLaws.posSemidef_mul_of_commute (Mobility.smoothMatrix_posSemidef s) (Matrix.le_iff.1 (Mobility.smoothMatrix_le_one (N := N) (√(ρ ^ 2 - s ^ 2)))) ((Commute.one_right _).sub_right hc)
  rw [Matrix.le_iff, e]
  rwa [Matrix.mul_sub, Matrix.mul_one] at h2

/-- `|K_s^{1/2}v|² = ⟨v, K_s v⟩`. -/
private theorem sqNorm_smooth (M : ObsModel) (s : ℝ) (v : M.Fld) : sqNorm (M.smooth s *ᵥ v) = v ⬝ᵥ (smoothMatrix M.N s *ᵥ v) := by
  have e : M.smooth s * M.smooth s = smoothMatrix M.N s := by rw [← MobilityBounds.heat_half, MobilityBounds.heat_mul, add_halves, MobilityBounds.heat_sq]
  rw [← e, ← Matrix.mulVec_mulVec, ← SmoothGrad.smooth_dotProduct]
  exact Finset.sum_congr rfl fun x _ => sq _

theorem sqNorm_nonneg (v : M.Fld) : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `D_{ρ,R} ≤ d_ρ K_s` (line 6425). -/
private theorem Lengths.window_form_le (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) (v : M.Fld) : v ⬝ᵥ (M.window ρ R *ᵥ v) ≤ M.d ρ * sqNorm (M.smooth s *ᵥ v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  have b1 := form_mono (obsWindowBounds M hM (ρ / 2) ρ R (by positivity) (by linarith) H.hR.le).2.1 v
  have b2 := form_mono (smoothMatrix_anti (N := M.N) h3.le (h2.le.trans H.hρ)) v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at b1
  rw [sqNorm_smooth]
  exact b1.trans (mul_le_mul_of_nonneg_left b2 (d_nonneg hM h5))

/-- `D_{ρ,R} ≤ 2(s₀/ρ)^α θΣ_ρ` (Lemma 16.1(i)). -/
private theorem Lengths.window_le_fine (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) : ((2 * (M.s₀ / ρ) ^ M.α) • M.window M.s₀ (.ofReal ρ) - M.window ρ R).PosSemidef := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  have hθ := ObsLaws.θ_pos hM
  have b := (obsMobilityForm M hM ρ R (by linarith) H.hR.le).2.2
  have e : 2 * M.d ρ * M.θ⁻¹ = 2 * (M.s₀ / ρ) ^ M.α := by
    rw [Mobility.d_eq h0 h5]
    field_simp
  rwa [ObsModel.mobility, smul_smul, e, Matrix.le_iff] at b

private theorem ratio_le (hM : M.IsAdmissible) {ρ : ℝ} (hρ : 4 * M.s₀ ≤ ρ) : 2 * (M.s₀ / ρ) ^ M.α ≤ 1 := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have h1 : M.s₀ / ρ ≤ 1 / 4 := by
    rw [div_le_iff₀ hρ0]
    linarith
  have h2 := Real.rpow_le_rpow_of_exponent_ge (div_pos h0 hρ0) (h1.trans (by norm_num)) (MobilityBounds.one_le_α hM)
  rw [Real.rpow_one] at h2
  linarith

private theorem Lengths.window_le_total (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) : (M.window M.s₀ (.ofReal ρ) - M.window ρ R).PosSemidef := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  have hP := window_posDef hM h0 ((ENNReal.ofReal_lt_ofReal_iff h5).2 (show M.s₀ < ρ by linarith))
  have h7 := (H.window_le_fine hM).add (hP.posSemidef.smul (sub_nonneg.2 (ratio_le hM h6)))
  convert h7 using 1
  rw [sub_smul, one_smul]
  abel

/-- `D_{ρ,R} ≤ D_{s',R} ≤ d_{s'}K_{s'} ≤ D_s - D_{s'}` for `s' = es` (e.obs.elem, used at line 6434). -/
private theorem Lengths.window_le_middle (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) : (M.window s (.ofReal s') - M.window ρ R).PosSemidef := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  obtain ⟨-, -, -, e4, e5⟩ := H.sums hM
  obtain ⟨-, b1, -, b2⟩ := obsWindowBounds M hM s s' R h3 h2 ((ENNReal.ofReal_le_ofReal H.hρ).trans H.hR.le)
  have hse : s' / Real.exp 1 = s := by rw [H.hs', mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']
  rw [hse] at b2
  have hα : 2 ≤ Real.exp M.α := by
    have := Real.add_one_le_exp M.α
    linarith [MobilityBounds.one_le_α hM]
  have hd := d_nonneg hM h4
  have p1 := Matrix.le_iff.1 b1
  have p2 := Matrix.le_iff.1 b2
  have p3 : (((Real.exp M.α - 2) * M.d s') • smoothMatrix M.N s').PosSemidef := (Mobility.smoothMatrix_posSemidef s').smul (mul_nonneg (by linarith) hd)
  have p4 := (H.windows hM).hc
  have h7 := ((p1.add p2).add p3).add p4
  convert h7 using 1
  rw [e5, e4]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### The three forms -/

/-- The noise `ζ_{ρ|s}` (line 6426). -/
theorem form_coarse (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) (v : M.Fld) :
    v ⬝ᵥ (((M.mobility R * (M.mobility (.ofReal ρ))⁻¹) * backCov M s ρ R * (M.mobility R * (M.mobility (.ofReal ρ))⁻¹)ᵀ) *ᵥ v) ≤ 4 * M.d ρ * sqNorm (M.smooth s *ᵥ v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  obtain ⟨e1, e2, e3, e4, e5⟩ := H.sums hM
  have h7 := H.window_le_total hM
  rw [e2] at h7
  rw [hat_eq hM (by linarith), backCov, e2, e3, e5, mul_assoc 4]
  exact (form_first (H.windows hM) h7 v).trans (mul_le_mul_of_nonneg_left (H.window_form_le hM v) (by norm_num))

/-- The noise `ζ_{s'|s}` (line 6432). -/
theorem form_middle (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) (v : M.Fld) :
    v ⬝ᵥ ((midMat M s s' ρ R * backCov M s s' R * (midMat M s s' ρ R)ᵀ) *ᵥ v) ≤ M.d ρ * sqNorm (M.smooth s *ᵥ v) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := H.sums hM
  rw [midMat, backCov, e2, e4, e5]
  exact (form_second (H.windows hM) (H.window_le_middle hM) v).trans (H.window_form_le hM v)

/-- `⟨v, G_s(q)v⟩ ≤ χ_s|v|²` (Lemma 9.4(ii); the private lemma of `S16/SmoothGradient/Kernels`). -/
theorem covAt_form_le (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (q v : M.Fld) : v ⬝ᵥ (M.covAt (.ofReal s) q *ᵥ v) ≤ M.chi (.ofReal s) * (v ⬝ᵥ v) := by
  have hA := SmoothGrad.covAt_bounds hM hs q
  have h3 : v ⬝ᵥ (M.covAt (.ofReal s) q *ᵥ v) ≤ (fun x => |v x|) ⬝ᵥ (M.cov (.ofReal s) *ᵥ fun x => |v x|) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    calc v x * (M.covAt (.ofReal s) q x y * v y) ≤ |v x * (M.covAt (.ofReal s) q x y * v y)| := le_abs_self _
      _ = |v x| * (M.covAt (.ofReal s) q x y * |v y|) := by rw [abs_mul, abs_mul, abs_of_nonneg (hA x y).1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA x y).2 (abs_nonneg _)) (abs_nonneg _)
  refine h3.trans ?_
  have hsymm : (M.cov (.ofReal s)).IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact covariance_comm _ _
  have h1 : M.cov (.ofReal s) ≤ M.chi (.ofReal s) • (1 : M.Mat) :=
    (MobilityBounds.isConv_cov M _).le_smul_one hsymm (Finset.sum_le_sum fun x _ => (abs_of_nonneg (SmoothGrad.covAt_bounds hM hs 0 x 0).1).le)
  have h2 := form_mono h1 fun x => |v x|
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul] at h2
  refine h2.trans_eq ?_
  simp only [dotProduct, abs_mul_abs_self]

/-- **The derivative term** (line 6428). -/
theorem sq_deriv_le (hM : M.IsAdmissible) (H : Lengths M s s' ρ R) {Y : M.Fld → ℝ} {q : M.Fld} (hY : MemLp Y 2 (M.etaLaw (.ofReal s) q)) (v : M.Fld) :
    (((backCov M M.s₀ s (.ofReal s') * (fineMat M s s' ρ R)ᵀ) *ᵥ v) ⬝ᵥ M.meanGrad (.ofReal s) Y q) ^ 2 ≤
      (2 * (M.s₀ / ρ) ^ M.α + M.d ρ * M.chi (.ofReal s)) * M.d ρ * sqNorm (M.smooth s *ᵥ v) * Var[Y; M.etaLaw (.ofReal s) q] := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H.basic hM
  obtain ⟨e1, e2, e3, e4, e5⟩ := H.sums hM
  have w := H.windows hM
  have hθ := ObsLaws.θ_pos hM
  rw [H.coeff hM]
  set m : M.Fld := (M.window ρ R * (M.window M.s₀ (.ofReal ρ))⁻¹ * M.window M.s₀ (.ofReal s)) *ᵥ v with hm
  have key := SmoothGrad.sq_meanGradPair_le hM h1 q (MeanDeriv.memLp_comp_snd hY) m
  rw [((meanDerivative M hM s q h1).2.1 Y hY).2.2.1, M.θ_smul_mobility hθ.ne'] at key
  have eV : Var[fun p : M.Fld × M.Fld => Y p.2; M.fieldEtaLaw (.ofReal s) q] = Var[Y; M.etaLaw (.ofReal s) q] :=
    (variance_map (μ := M.fieldEtaLaw (.ofReal s) q) (Y := Prod.snd) hY.aestronglyMeasurable.aemeasurable measurable_snd.aemeasurable).symm
  rw [eV] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (variance_nonneg _ _))
  have hl : 0 ≤ 2 * (M.s₀ / ρ) ^ M.α := mul_nonneg zero_le_two (Real.rpow_nonneg (div_pos h0 h5).le _)
  have hd := d_nonneg hM h5
  have hχ := SmoothGrad.chi_nonneg hM h3
  have hE := H.window_form_le hM v
  have g1 : m ⬝ᵥ ((M.window M.s₀ (.ofReal s))⁻¹ *ᵥ m) ≤ 2 * (M.s₀ / ρ) ^ M.α * (v ⬝ᵥ (M.window ρ R *ᵥ v)) := by
    have h7 := H.window_le_fine hM
    rw [e2] at h7
    rw [hm, e2]
    exact form_deriv w hl h7 v
  have g2 : m ⬝ᵥ m ≤ M.d ρ * (v ⬝ᵥ (M.window ρ R *ᵥ v)) := by
    have h7 : (M.d ρ • (1 : M.Mat) - M.window ρ R).PosSemidef := by
      have b1 := Matrix.le_iff.1 (obsWindowBounds M hM (ρ / 2) ρ R (by positivity) (by linarith) H.hR.le).2.1
      have b2 := (Matrix.le_iff.1 (Mobility.smoothMatrix_le_one (N := M.N) ρ)).smul hd
      have h8 := b1.add b2
      rw [smul_sub] at h8
      convert h8 using 1
      abel
    rw [hm, e2]
    exact normSq_deriv w h7 v
  rw [Matrix.add_mulVec, dotProduct_add]
  have g3 := covAt_form_le hM h3 q m
  calc _ ≤ 2 * (M.s₀ / ρ) ^ M.α * (v ⬝ᵥ (M.window ρ R *ᵥ v)) + M.chi (.ofReal s) * (M.d ρ * (v ⬝ᵥ (M.window ρ R *ᵥ v))) := add_le_add g1 (g3.trans (mul_le_mul_of_nonneg_left g2 hχ))
    _ = (2 * (M.s₀ / ρ) ^ M.α + M.d ρ * M.chi (.ofReal s)) * (v ⬝ᵥ (M.window ρ R *ᵥ v)) := by ring
    _ ≤ (2 * (M.s₀ / ρ) ^ M.α + M.d ρ * M.chi (.ofReal s)) * (M.d ρ * sqNorm (M.smooth s *ᵥ v)) := mul_le_mul_of_nonneg_left hE (add_nonneg hl (mul_nonneg hd hχ))
    _ = _ := by ring

end Lengths

end Phi44Eps.Proofs.NoiseLayer
