module

public import Phi44Eps.Statements.S17.Induction
public import Phi44Eps.Defs.S18A.StaticCorrelation
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S16.Cost.Growth
import Phi44Eps.Proofs.S16.Cost.Setting
import Phi44Eps.Proofs.S16.FirstMoment.Main
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.MobilityBounds.Defect
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S16.SmoothGradient.Main
import Phi44Eps.Proofs.S16.SmoothGradient.ZeroWave
import Phi44Eps.Proofs.S17.Good.Constants
import Phi44Eps.Proofs.S18A.CostComparison.Torus
import Phi44Eps.Proofs.S18A.Sizes.Main

/-!
# The inputs of the cost of a block, with their constants

Paper `paper/phi44eps.tex`, Proposition 18.1, lines 7600–7712. The proof uses estimates of Section 16 with a constant `A` that is chosen before `k` and `Λ` (`ObsInputs`), and two results of Section 17 with a constant `C`
that may depend on `k` and `Λ` (`Inputs`). The number `c₅` of Step 3 (line 7690) is chosen after `A` and before `k` and `Λ`, since the threshold for `Λ` in Corollary 17.10 depends on it.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology MatrixOrder

namespace Phi44Eps.Proofs.BlockCostProof

/-- `V = Var_R(⟨v,φ⟩)` with `v = K_R δ₀` (line 7618). -/
@[expose] noncomputable def farVar (M : ObsModel) (R : ℝ) : ℝ := Var[fun φ => farWave M.N R ⬝ᵥ φ; torusCutLaw M.N M.ε M.g M.lam R 0]

/-- The estimates of Section 16 that enter the proof, for one model and with one constant. -/
structure ObsInputs (c₁ A : ℝ) (M : ObsModel) (Rmax : ℝ) : Prop where
  one_le : 1 ≤ A
  adm : M.IsAdmissible
  two_le : 2 ≤ M.s₀
  d_le : ∀ r : ℝ, 0 < r → M.d r ≤ A * r ^ (-M.α)
  θ_le : M.θ⁻¹ ≤ A * M.s₀ ^ M.α
  heat : ∀ r : ℝ, M.s₀ ≤ r → r ≤ Rmax → ∀ x, 0 ≤ smoothMatrix M.N r x 0 ∧ smoothMatrix M.N r x 0 ≤ A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x
  /-- e.exist.V and e.exist.var. -/
  sizes : ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → A * R ≤ Rmax →
    farWave M.N R = M.smooth R *ᵥ halfSmoothKernel M.N R ∧ sqNorm (farWave M.N R) ≤ sqNorm (halfSmoothKernel M.N R) ∧ sqNorm (halfSmoothKernel M.N R) ≤ A * R ^ (-3 : ℝ) ∧
    R ^ (M.α - 3) ≤ A * farVar M R ∧ farVar M R ≤ A * R ^ (M.α - 3) ∧
    ∫ h, farPrediction M.N M.ε M.g M.lam r R h ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ farVar M R ∧
    farVar M R - ∫ h, farPrediction M.N M.ε M.g M.lam r R h ^ 2 ∂blockObsLaw M.N M.ε M.g M.lam r R ≤ A * (r / R) ^ M.α * farVar M R
  /-- Lemma 16.2(i). -/
  tail : ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax → ∀ t : ℝ, 0 ≤ t → (blockObsLaw M.N M.ε M.g M.lam r R).real {k | 1 + t < M.size r 0 k} ≤ A * Real.exp (-(t ^ 2 / A))
  /-- Lemma 16.2(ii). -/
  spin : ∀ R : ℝ, 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ f : M.Fld, eLpNorm (fun φ : M.Fld => f ⬝ᵥ φ) 2 (M.spinLaw (.ofReal R) 0) ≤ .ofReal (A * R ^ (M.α / 2) * √(sqNorm f)) ∧
    eLpNorm (fun φ : M.Fld => f ⬝ᵥ φ) 4 (M.spinLaw (.ofReal R) 0) ≤ .ofReal (A * R ^ (M.α / 2) * √(sqNorm f)) ∧
    eLpNorm (M.centred (.ofReal R) 0 f) 4 (M.etaLaw (.ofReal R) 0) ≤ .ofReal (A * R ^ (M.α / 2) * √(sqNorm f))
  /-- Lemma 16.1(iii). -/
  defect : ∀ R : ℝ, 2 * M.s₀ ≤ R → 0 ≤ M.smooth R * (1 - M.mobility (.ofReal R)) ∧ M.smooth R * (1 - M.mobility (.ofReal R)) ≤ (A * (M.s₀ / R) ^ M.α) • (1 : M.Mat)
  /-- Lemma 16.11, for the slow part. -/
  first : ∀ R s : ℝ, 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → ∃ k : M.Fld, HasRange c₁ R (A * R ^ M.α) k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ M.θ → ∀ b : M.Fld, 0 ≤ b →
    (∀ᵐ k' ∂M.obsLaw s (.ofReal R) 0, 0 ≤ M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.slow (.ofReal R) 0 κ b) k') ∧
    (∀ x, Integrable (fun k' => (M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.slow (.ofReal R) 0 κ b) k') x) (M.obsLaw s (.ofReal R) 0)) ∧
    ∀ x, ∫ k', (M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.slow (.ofReal R) 0 κ b) k') x ∂M.obsLaw s (.ofReal R) 0 ≤ (Matrix.circulant k *ᵥ b) x
  /-- e.obs.smoothx, one site. -/
  site : ∀ (s : ℝ) (h : M.Fld), 2 * M.s₀ ≤ s → s ≤ Rmax → ∀ F : M.Fld × M.Fld → ℝ, MemLp F 2 (M.fieldEtaLaw (.ofReal s) h) →
    ∀ x, (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F h) x ^ 2 ≤ A * s ^ (M.α - 3) * Var[F; M.fieldEtaLaw (.ofReal s) h]
  /-- e.obs.chi. -/
  wave : ∀ R : ℝ, 4 * M.s₀ ≤ R → R ≤ Rmax → Var[M.obs (zeroWave M.N); M.etaLaw (.ofReal R) 0] ≤ A * R ^ M.α
  /-- Proposition 16.8(ii), a crude form (e.exist.crude). -/
  growth : ∀ r R : ℝ, 4 * M.s₀ ≤ r → r ≤ R → R ≤ Rmax → M.cost R ≤ .ofReal (A * (R / r)) * M.cost r ∧ M.cost r < ⊤

/-- All estimates that enter the proof. -/
structure Inputs (c₁ c₅ A C : ℝ) (M : ObsModel) (Rmax : ℝ) : Prop where
  obs : ObsInputs c₁ A M Rmax
  le : A ≤ C
  /-- The choice of `c₅` (line 7690). -/
  small : c₅ * A ^ 2 ≤ 1 / 40000
  /-- Theorem 17.9. -/
  junction : ∀ r T : ℝ, 4 * M.s₀ ≤ r → C * r ≤ T → T ≤ Rmax →
    M.IsLength (.ofReal T) r ∧ M.cost r ≤ .ofReal (C * M.invMobAt (.ofReal T) r) ∧ .ofReal (M.invMobAt (.ofReal T) r) ≤ .ofReal C * M.cost r
  /-- Corollary 17.10. -/
  rate : ∀ s R κ : ℝ, 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax → 0 < κ → .ofReal c₅ ≤ .ofReal (κ * R ^ M.α) * M.cost R → s ≤ M.length (.ofReal R) κ → ∀ b : M.Fld, 0 ≤ b → ∃ B : ℝ, 0 ≤ B ∧ B ≤ C ∧
    ∫⁻ k, .ofReal (M.size s 0 k ^ (-(1 / 2) : ℝ) * sqNorm (M.smooth s *ᵥ M.condGrad s (M.slowGrad (.ofReal R) 0 κ b) k)) ∂M.obsLaw s (.ofReal R) 0 ≤
      .ofReal (B * (1 + Real.log (R / s)) ^ 12 * starNormSq (c₁ / 8) R 0 b / (M.invMob (.ofReal R) κ * M.invMobAt (.ofReal R) s))

/-- `E_R[φ] = 0`. -/
private theorem spin_mean {M : ObsModel} (hM : M.IsAdmissible) (R : ℝ≥0∞) (f : M.Fld) : ∫ φ, f ⬝ᵥ φ ∂M.spinLaw R 0 = 0 := by
  have hc : Continuous fun φ : M.Fld => f ⬝ᵥ φ := by
    unfold dotProduct
    fun_prop
  have h1 := integral_map (μ := M.spinLaw R 0) (φ := fun φ : M.Fld => -φ) measurable_neg.aemeasurable (f := fun φ : M.Fld => f ⬝ᵥ φ) hc.aestronglyMeasurable
  have h2 : (M.spinLaw R 0).map (fun φ => -φ) = M.spinLaw R 0 := by
    have h3 := Sources.ferroLaw_map_neg hM.param.1 (-M.lam) (torusMatrix M.N M.ε M.lam (torusCutKernelTop M.N M.ε R)) 0
    rw [neg_zero] at h3
    exact h3
  rw [h2] at h1
  simp only [dotProduct_neg, integral_neg] at h1
  linarith

/-- `E_R[h_r] = 0`. -/
private theorem obs_mean_zero {M : ObsModel} (hM : M.IsAdmissible) (r : ℝ) (R : ℝ≥0∞) : fieldMean (M.obsLaw r R 0) = 0 := by
  have h1 : M.mean R 0 = 0 := by
    funext x
    have h2 := spin_mean hM R (Pi.single x 1)
    simp only [single_dotProduct, one_mul] at h2
    exact h2
  rw [(NaturalSize.obs_mean hM r R 0).2, h1, Matrix.mulVec_zero, add_zero]

private theorem linear_two : ForObsSettings fun _ C M _ Rmax => ∀ R : ℝ, 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ f : M.Fld,
    eLpNorm (fun φ : M.Fld => f ⬝ᵥ φ - ∫ φ', f ⬝ᵥ φ' ∂M.spinLaw (.ofReal R) 0) 2 (M.spinLaw (.ofReal R) 0) ≤ .ofReal (C * R ^ (M.α / 2) * √(sqNorm f)) := by
  refine CostBounds.forObsSettings_moment obsNaturalSizeLinearBounds 2 fun c₁ C M _ Rmax H R hR hRm f => ?_
  have h1 := (((H R 0 hR hRm 2 (by norm_num)).1 f).1)
  rwa [show ENNReal.ofReal 2 = 2 by norm_num] at h1

private theorem linear_four : ForObsSettings fun _ C M _ Rmax => ∀ R : ℝ, 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ f : M.Fld,
    eLpNorm (fun φ : M.Fld => f ⬝ᵥ φ - ∫ φ', f ⬝ᵥ φ' ∂M.spinLaw (.ofReal R) 0) 4 (M.spinLaw (.ofReal R) 0) ≤ .ofReal (C * R ^ (M.α / 2) * √(sqNorm f)) ∧
    eLpNorm (M.centred (.ofReal R) 0 f) 4 (M.etaLaw (.ofReal R) 0) ≤ .ofReal (C * R ^ (M.α / 2) * √(sqNorm f)) := by
  refine CostBounds.forObsSettings_moment obsNaturalSizeLinearBounds 4 fun c₁ C M _ Rmax H R hR hRm f => ?_
  have h1 := (H R 0 hR hRm 4 (by norm_num)).1 f
  rwa [show ENNReal.ofReal 4 = 4 by norm_num] at h1

/-- **The estimates of Section 16 hold**, with a constant that is chosen before `k` and `Λ`. -/
theorem exists_obsInputs (K : GoodTorusConstants) : ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), 0 < c₁ ∧ c₁ ≤ 1 / 8 ∧ ∃ A : ℝ, 1 ≤ A ∧ ForJunctionSettings K fun _ M Rmax => ObsInputs c₁ A M Rmax := by
  obtain ⟨m, hm, C₀, hC₀, hd⟩ := SmoothGrad.exists_d_inv_bounds
  filter_upwards [obsHeatDecay K, blockSizes K, obsNaturalSizeTail K, linear_two K, linear_four K, obsMobilityDefect K, gradientFirstMoment K, smoothGradientBound.1 K, zeroWaveVariance.2 K, costGrowth K,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with c₁ ⟨C₁, h₁, g₁, hg₁, H₁⟩ ⟨C₂, h₂, g₂, hg₂, H₂⟩ ⟨C₃, h₃, g₃, hg₃, H₃⟩ ⟨C₄, h₄, g₄, hg₄, H₄⟩ ⟨C₅, h₅, g₅, hg₅, H₅⟩ ⟨C₆, h₆, g₆, hg₆, H₆⟩
    ⟨C₇, h₇, g₇, hg₇, H₇⟩ ⟨C₈, h₈, g₈, hg₈, H₈⟩ ⟨C₉, h₉, g₉, hg₉, H₉⟩ ⟨C₁₀, h₁₀, g₁₀, hg₁₀, H₁₀⟩ hc
  refine ⟨hc.1, hc.2.le, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + m⁻¹ + C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ + C₉ + C₁₀ := ⟨_, rfl⟩
  have hm' := inv_pos.2 hm
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA1, ?_⟩
  refine ((GoodRate.basics K C₁₀).and ((GoodRate.toJunction hg₁ H₁).and ((GoodRate.toJunction hg₂ H₂).and ((GoodRate.toJunction hg₃ H₃).and ((GoodRate.toJunction hg₄ H₄).and ((GoodRate.toJunction hg₅ H₅).and
    ((GoodRate.toJunction hg₆ H₆).and ((GoodRate.toJunction hg₇ H₇).and ((GoodRate.toJunction hg₈ H₈).and ((GoodRate.toJunction hg₉ H₉).and (GoodRate.toJunction hg₁₀ H₁₀))))))))))).mono ?_
  rintro J M Rmax ⟨B, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  have hM := B.adm
  have hs := hM.s₀_pos
  have mono {a b x y : ℝ} (h : a ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) : a * x * y ≤ b * x * y := by gcongr
  refine ⟨hA1, hM, B.two_le, fun r hr => ?_, ?_, fun r hr hrm x => ?_, fun r R hr hrR hR => ?_, fun r R hr hrR hR t ht => ?_, fun R hR hRm f => ?_, fun R hR => ?_, fun R s hs4 hsR hR => ?_,
    fun s h hs2 hsm F hF x => ?_, fun R hR hRm => ?_, fun r R hr hrR hR => ?_⟩
  · have hrα := Real.rpow_pos_of_pos hr M.α
    have h1 := (hd M hM r hr).1
    have h2 : 0 < M.d r := inv_pos.1 ((mul_pos hm hrα).trans_le h1)
    have h3 : M.d r ≤ m⁻¹ * r ^ (-M.α) := by
      rw [Real.rpow_neg hr.le, ← mul_inv]
      exact (le_inv_comm₀ (mul_pos hm hrα) h2).1 h1
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr.le _))
  · exact ((hd M hM M.s₀ hs).2).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs.le _))
  · obtain ⟨b1, b2, b3, b4⟩ := a1 r hr hrm x
    have hr0 : 0 < r := hs.trans_le hr
    refine ⟨b2, ?_⟩
    have b5 := mul_nonneg (Real.rpow_nonneg hr0.le (-M.α)) b3
    have b6 := mono (show C₁ ≤ A by linarith) (Real.rpow_nonneg hr0.le (-3)) (Real.exp_pos (-(4 * c₁ * torusNorm x / r))).le
    rw [decayWeight] at b4 ⊢
    linarith
  · have hR0 : 0 < R := by linarith
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := a2 r R hr hrR ((mul_le_mul_of_nonneg_right (show C₂ ≤ A by linarith) hR0.le).trans hR)
    have hRα := Real.rpow_nonneg hR0.le (M.α - 3)
    have hV : 0 ≤ farVar M R := variance_nonneg _ _
    refine ⟨b1, b3, b4.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR0.le _)), ?_, b6.trans (mul_le_mul_of_nonneg_right (by linarith) hRα), sub_nonneg.1 b7,
      b8.trans (mono (by linarith) (Real.rpow_nonneg (div_nonneg (by linarith) hR0.le) _) hV)⟩
    rw [inv_mul_le_iff₀ h₂] at b5
    exact b5.trans (mul_le_mul_of_nonneg_right (show C₂ ≤ A by linarith) hV)
  · have hb : M.IsSizedBase Rmax (.ofReal R) 0 := ⟨⟨MeanDeriv.isBase_ofReal hM (by linarith) 0, ENNReal.ofReal_le_ofReal (hr.trans hrR)⟩, .inl (ENNReal.ofReal_le_ofReal hR)⟩
    have b1 := a3 (.ofReal R) 0 hb r (by linarith) (ENNReal.ofReal_le_ofReal hrR) (hrR.trans hR) 0 t ht
    rw [obs_mean_zero hM] at b1
    simp only [sub_zero] at b1
    refine b1.trans (mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le hA0.le)
    exact div_le_div_of_nonneg_left (sq_nonneg t) h₃ (by linarith)
  · have b1 := a4 R hR hRm f
    obtain ⟨b2, b3⟩ := a5 R hR hRm f
    simp only [spin_mean hM, sub_zero] at b1 b2
    have hRα := Real.rpow_nonneg (show 0 ≤ R by linarith) (M.α / 2)
    have hf := Real.sqrt_nonneg (sqNorm f)
    exact ⟨b1.trans (ENNReal.ofReal_le_ofReal (mono (by linarith) hRα hf)), b2.trans (ENNReal.ofReal_le_ofReal (mono (by linarith) hRα hf)), b3.trans (ENNReal.ofReal_le_ofReal (mono (by linarith) hRα hf))⟩
  · obtain ⟨b1, b2⟩ := a6.2 R (.ofReal R) hR le_rfl
    refine ⟨b1, b2.trans ?_⟩
    have b3 : C₆ * (M.s₀ / R) ^ M.α ≤ A * (M.s₀ / R) ^ M.α := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (div_nonneg hs.le (by linarith)) _)
    exact smul_le_smul_of_nonneg_right b3 zero_le_one
  · obtain ⟨k, hk, b1⟩ := a7 R s hs4 hsR hR
    refine ⟨k, ⟨hk.1, hk.2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))⟩, fun κ hκ hκθ b hb => ?_⟩
    obtain ⟨b2, b3, b4, -⟩ := b1 0 κ hκ hκθ b hb _ (.inr rfl)
    exact ⟨b2, b3, b4⟩
  · exact ((a8 s h hs2 hsm F hF).2 x).trans (mono (by linarith) (Real.rpow_nonneg (by linarith) _) (variance_nonneg _ _))
  · exact (a9 R hR hRm).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))
  · obtain ⟨-, b1, b2⟩ := a10 r R hr hrR hR
    have hr0 : 0 < r := by linarith
    have h1 : 1 ≤ R / r := (one_le_div hr0).2 hrR
    refine ⟨b1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _), b2⟩
    refine mul_le_mul (by linarith) ?_ (Real.rpow_nonneg (by linarith) _) hA0.le
    exact (Real.rpow_le_rpow_of_exponent_le h1 B.gbar_le).trans_eq (Real.rpow_one _)

/-- **All inputs hold.** The constant `C` is chosen after `k` and `Λ`. -/
theorem exists_inputs (h1 : Phi44Eps.CostInverseMobility.Stmt) (h2 : Phi44Eps.LowerJunctionEveryRate.Stmt) (K : GoodTorusConstants) :
    ∃ c₁ c₅ A : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 8 ∧ 0 < c₅ ∧ 1 ≤ A ∧ ForJunctionSettingsWith K fun C _ M Rmax => Inputs c₁ c₅ A C M Rmax := by
  obtain ⟨c₁, ⟨hc, hc', A, hA, HA⟩, H2⟩ := ((exists_obsInputs K).and (h2 K)).exists
  obtain ⟨C₁, hC₁, H1⟩ := h1 K
  have hA0 : 0 < A := by linarith
  obtain ⟨c₅, hc5⟩ : ∃ c₅, c₅ = 1 / (40000 * A ^ 2) := ⟨_, rfl⟩
  have hc50 : 0 < c₅ := hc5 ▸ by positivity
  obtain ⟨C₂, hC₂, H2⟩ := H2 c₅ hc50
  refine ⟨c₁, c₅, A, hc, hc', hc50, hA, ?_⟩
  obtain ⟨r₀, H⟩ := HA.and (H1.and H2)
  filter_upwards [H, eventually_ge_atTop 0] with k H _
  filter_upwards [H, eventually_ge_atTop 0] with Λ H hΛ
  have hS : 0 < Real.exp (Λ / 2) := Real.exp_pos _
  refine ⟨A + C₁ + Real.exp (Λ / 2) + C₂ * Real.exp (Λ / 2) * Λ ^ 24, by positivity, r₀, fun Rs hRs => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H Rs hRs
  refine ⟨ε₀, hε₀, fun M Rmax hM => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H M Rmax hM
  have hp : 0 ≤ C₂ * Real.exp (Λ / 2) * Λ ^ 24 := by positivity
  refine ⟨a1, by linarith, ?_, fun r T hr hrT hT => ?_, fun s R κ hs hsR hR hκ hc hℓ b hb => ⟨C₂ * Real.exp (Λ / 2) * Λ ^ 24, hp, by linarith, a3 s R κ hs hsR hR hκ hc hℓ b 0 hb⟩⟩
  · rw [hc5]
    field_simp
    exact le_rfl
  · have hr0 : 0 < r := by linarith [a1.adm.s₀_pos]
    have hrT' : r ≤ T := (le_mul_of_one_le_left hr0.le (by linarith)).trans hrT
    obtain ⟨-, b1⟩ := a2 r T hr hrT' hT
    obtain ⟨b1, b2, b3⟩ := b1 ((mul_le_mul_of_nonneg_right (by linarith) hr0.le).trans hrT)
    have h4 : 0 ≤ M.invMobAt (.ofReal T) r := by
      have h5 := (CostCompare.invMobAt_bounds a1.adm (hr.trans hrT') b1 b1 le_rfl).1
      linarith
    refine ⟨b1, b2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ h4)), b3.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)⟩
    change Real.exp (Λ / 2) ≤ _
    linarith

end Phi44Eps.Proofs.BlockCostProof
