module

public import Phi44Eps.Statements.S18A.HeatBathStatements
public import Phi44Eps.Statements.S18A.CostStatements
public import Phi44Eps.Statements.S15.GoodStatements
import Phi44Eps.Proofs.S18A.HeatBath.Conditioning
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S9.Chain.Main
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S18A.ToIsing.ShortLength
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability

/-! The conditional variance lower bound (e.heatbath.resp), paper line 9459. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix Topology

namespace Phi44Eps.Proofs.HeatCost

private theorem sq_add_le {p q A B a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ^ 2 ≤ A * a) (hq : q ^ 2 ≤ B * b) : (p + q) ^ 2 ≤ (A + B) * (a + b) := by
  have h1 : (2 * (p * q)) ^ 2 ≤ (A * b + B * a) ^ 2 := by
    have h2 := mul_le_mul hp hq (sq_nonneg q) (mul_nonneg hA ha)
    linarith only [h2, sq_nonneg (A * b - B * a)]
  have h3 := abs_le_of_sq_le_sq' h1 (add_nonneg (mul_nonneg hA hb) (mul_nonneg hB ha))
  linarith only [h3.2, hp, hq]

section Chain

variable {N : ℕ} [NeZero N] {ε lam r : ℝ} {g : ℝ≥0∞}

/-- The facts on the mean of the conditional covariance that the proof uses. -/
private theorem meanCondCov_facts (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hp : IsFerroParam g (-lam)) (hr : 0 < r) {F F' : TorusField N → ℝ} (hF : Measurable F) (hF' : Measurable F')
    (hL : MemLp F 2 (torusLaw N ε g lam 0 0)) (hL' : MemLp F' 2 (torusLaw N ε g lam 0 0)) :
    (∀ᵐ k ∂torusObsLaw N ε g lam r ⊤ 0, MemLp F 2 (torusCutLaw N ε g lam r k) ∧ MemLp F' 2 (torusCutLaw N ε g lam r k)) ∧
      Integrable (fun k => cov[F, F'; torusCutLaw N ε g lam r k]) (torusObsLaw N ε g lam r ⊤ 0) ∧
      meanCondCov N ε g lam r ⊤ 0 F F ≤ ∫ φ, F φ ^ 2 ∂torusLaw N ε g lam 0 0 := by
  have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : TorusField N) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have e : torusCutLawTop N ε g lam ⊤ 0 = torusLaw N ε g lam 0 0 := by simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam ⊤ 0 hε.1.le hε.2 hp hb
  have hr' : r ∈ chainLengths ⊤ := ⟨hr, le_top⟩
  rw [← e] at hL hL' ⊢
  have h1 := meanConditionalCovariance N ε g lam ⊤ 0 hε.1.le hε.2 hp hb Ω P φ H hch r hr' F F' hF hF' hL hL'
  have h2 := meanConditionalCovariance N ε g lam ⊤ 0 hε.1.le hε.2 hp hb Ω P φ H hch r hr' F F hF hF hL hL
  refine ⟨h1.1, h1.2.1, ?_⟩
  rw [h2.2.2.2, ← hch.field_law, integral_map hch.measurable_field.aemeasurable (hF.pow_const 2).aestronglyMeasurable]
  simp only [← pow_two]
  exact sub_le_self _ (integral_nonneg fun ω => sq_nonneg _)

/-- The inequality of Cauchy and Schwarz for `𝔼[cov(·,· | h_r)]`, and additivity. -/
private theorem meanCondCov_split (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hp : IsFerroParam g (-lam)) (hr : 0 < r) {F G : TorusField N → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hL : MemLp F 2 (torusLaw N ε g lam 0 0)) (hL' : MemLp G 2 (torusLaw N ε g lam 0 0)) :
    meanCondCov N ε g lam r ⊤ 0 F F = meanCondCov N ε g lam r ⊤ 0 F (F - G) + meanCondCov N ε g lam r ⊤ 0 F G ∧
      meanCondCov N ε g lam r ⊤ 0 F G ^ 2 ≤ meanCondCov N ε g lam r ⊤ 0 F F * meanCondCov N ε g lam r ⊤ 0 G G := by
  have hprob (k : TorusField N) : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hp.1 _ _ _
  obtain ⟨hm, hFG, -⟩ := meanCondCov_facts (N := N) (lam := lam) hε hp hr hF hG hL hL'
  obtain ⟨-, hFF, -⟩ := meanCondCov_facts (N := N) (lam := lam) hε hp hr hF hF hL hL
  obtain ⟨-, hGG, -⟩ := meanCondCov_facts (N := N) (lam := lam) hε hp hr hG hG hL' hL'
  constructor
  · have h1 : meanCondCov N ε g lam r ⊤ 0 F (F - G) = meanCondCov N ε g lam r ⊤ 0 F F - meanCondCov N ε g lam r ⊤ 0 F G := by
      simp only [meanCondCov]
      rw [← integral_sub hFF hFG]
      refine integral_congr_ae ?_
      filter_upwards [hm] with k hk
      exact covariance_sub_right hk.1 hk.1 hk.2
    rw [h1, sub_add_cancel]
  · have h1 (t : ℝ) : 0 ≤ meanCondCov N ε g lam r ⊤ 0 F F * (t * t) + 2 * meanCondCov N ε g lam r ⊤ 0 F G * t + meanCondCov N ε g lam r ⊤ 0 G G := by
      have h2 : meanCondCov N ε g lam r ⊤ 0 F F * (t * t) + 2 * meanCondCov N ε g lam r ⊤ 0 F G * t + meanCondCov N ε g lam r ⊤ 0 G G =
          ∫ k, Var[t • F + G; torusCutLaw N ε g lam r k] ∂torusObsLaw N ε g lam r ⊤ 0 := by
        have h4 : Integrable (fun k => cov[F, F; torusCutLaw N ε g lam r k] * (t * t) + 2 * cov[F, G; torusCutLaw N ε g lam r k] * t) (torusObsLaw N ε g lam r ⊤ 0) :=
          (hFF.mul_const _).add ((hFG.const_mul _).mul_const _)
        simp only [meanCondCov]
        rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const, ← integral_add (hFF.mul_const _) ((hFG.const_mul _).mul_const _),
          ← integral_add h4 hGG]
        refine integral_congr_ae ?_
        filter_upwards [hm] with k hk
        rw [variance_add (hk.1.const_smul t) hk.2, variance_smul, covariance_smul_left, covariance_self hk.1.aemeasurable, covariance_self hk.2.aemeasurable]
        ring
      rw [h2]
      exact integral_nonneg fun k => variance_nonneg _ _
    have h3 := discrim_le_zero h1
    rw [discrim] at h3
    linarith only [h3]

end Chain

private theorem form_nonneg {X : Type*} [Fintype X] (μ : Measure (X → ℝ)) [IsFiniteMeasure μ]
    (F : (X → ℝ) → ℝ) : 0 ≤ heatBathForm μ F := by
  refine Finset.sum_nonneg fun x _ => ?_
  rw [condVar, integral_condExp (othersSigma_le x)]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem variational_lower {N : ℕ} [NeZero N] {ε lam κ r S : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (hκ : 0 < κ) (hr : 0 < r)
    (hS : 0 ≤ S) (v : TorusField N)
    (hV : 0 < meanCondCov N ε ⊤ lam r ⊤ 0 (fieldPairing v) (fieldPairing v))
    (hF : ∀ F : {F : TorusField N → ℝ // Measurable F ∧ MemLp F 2 (torusLaw N ε ⊤ lam 0 0)},
      meanCondCov N ε ⊤ lam r ⊤ 0 (fieldPairing v) F.1 ^ 2 ≤ S * heatBathForm (torusLaw N ε ⊤ lam 0 0) F.1) :
    let V := meanCondCov N ε ⊤ lam r ⊤ 0 (fieldPairing v) (fieldPairing v)
    V ^ 2 ≤ torusHeatBathResponse ε lam N κ v * (V + κ * S) := by
  intro V
  have hp : IsFerroParam (⊤ : ℝ≥0∞) (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  have hp' : IsProbabilityMeasure (torusLaw N ε ⊤ lam 0 0) := isProbabilityMeasure_ferroLaw hp.1 _ _ _
  have hX : MemLp (fieldPairing v) 2 (torusLaw N ε ⊤ lam 0 0) := Variational.memLp_pairing hp.1 _ _ _ v
  have hXm : Measurable (fieldPairing v) := (Variational.continuous_pairing v).measurable
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hV (mul_nonneg hκ.le hS))).1
  rw [torusHeatBathResponse, heatBathResponse]
  let : Nonempty {F : TorusField N → ℝ // Measurable F ∧ MemLp F 2 (torusLaw N ε ⊤ lam 0 0)} :=
    ⟨⟨0, measurable_const, MemLp.zero⟩⟩
  refine le_ciInf fun F => ?_
  have hFL := F.2.2
  have hFm := F.2.1
  obtain ⟨h1, -⟩ := meanCondCov_split (r := r) hε hp hr hXm hFm hX hFL
  obtain ⟨-, h2⟩ := meanCondCov_split (r := r) hε hp hr hXm (hXm.sub hFm) hX (hX.sub hFL)
  obtain ⟨-, -, h3⟩ := meanCondCov_facts (r := r) hε hp hr (hXm.sub hFm) hXm (hX.sub hFL) hX
  have hD := form_nonneg (torusLaw N ε ⊤ lam 0 0) F.1
  have h4 : meanCondCov N ε ⊤ lam r ⊤ 0 (fieldPairing v) F.1 ^ 2 ≤ κ * S * (κ⁻¹ * heatBathForm (torusLaw N ε ⊤ lam 0 0) F.1) := by
    refine (hF F).trans (le_of_eq ?_)
    field_simp
  have h5 := sq_add_le hV.le (mul_nonneg hκ.le hS) (integral_nonneg fun φ => sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) hD) (h2.trans (mul_le_mul_of_nonneg_left h3 hV.le)) h4
  rw [← h1] at h5
  exact div_le_of_le_mul₀ (add_nonneg hV.le (mul_nonneg hκ.le hS)) (add_nonneg (integral_nonneg fun φ => sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) hD)) (h5.trans_eq (mul_comm _ _))

private theorem integrated_covariance_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b f : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hf : Integrable f μ)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (hle : ∀ x, f x ^ 2 ≤ a x * b x) :
    (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, a x ∂μ) * ∫ x, b x ∂μ := by
  have hq (t : ℝ) : 0 ≤ (∫ x, a x ∂μ) * (t * t) + 2 * (∫ x, f x ∂μ) * t + ∫ x, b x ∂μ := by
    have hpt (x : X) : 0 ≤ a x * (t * t) + 2 * f x * t + b x := by
      have hh : (2 * f x * t) ^ 2 ≤ (a x * (t * t) + b x) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (hle x) (sq_nonneg t)
        nlinarith only [h, sq_nonneg (a x * (t * t) - b x)]
      have hh' := abs_le_of_sq_le_sq' hh
        (add_nonneg (mul_nonneg (ha0 x) (mul_self_nonneg t)) (hb0 x))
      linarith only [hh'.1]
    have hi : 0 ≤ ∫ x, a x * (t * t) + 2 * f x * t + b x ∂μ := integral_nonneg hpt
    have e₁ := integral_add ((ha.mul_const (t * t)).add ((hf.const_mul 2).mul_const t)) hb
    have e₂ := integral_add (ha.mul_const (t * t)) ((hf.const_mul 2).mul_const t)
    simp only [Pi.add_apply] at e₁ e₂
    rw [e₁, e₂, integral_mul_const, integral_mul_const, integral_const_mul] at hi
    exact hi
  have h := discrim_le_zero hq
  rw [discrim] at h
  linarith only [h]

theorem smooth_zero_wave (M : ObsModel) (r : ℝ) :
    M.smooth r *ᵥ zeroWave M.N = zeroWave M.N := by
  funext x
  change ∑ y, M.smooth r x y * ((M.N : ℝ) ^ 3) ^ (-(1 / 2) : ℝ) = _
  have hs : ∑ y, M.smooth r x y = 1 :=
    ((Equiv.subLeft x).sum_comp (halfSmoothKernel M.N r)).trans
      (Kernels.sum_torusHeatKernel M.N (r ^ 2 / 2))
  rw [← Finset.sum_mul, hs, one_mul, zeroWave]

theorem normSq_zero_wave (M : ObsModel) : sqNorm (zeroWave M.N) = 1 := by
  have hN : (0 : ℝ) < (M.N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos M.N)) 3
  have hc : (Fintype.card (TorusSite M.N) : ℝ) = (M.N : ℝ) ^ 3 := by simp [ZMod.card]
  simp only [sqNorm, zeroWave, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  rw [pow_two, ← Real.rpow_add hN]
  norm_num [Real.rpow_neg_one, hN.ne']

theorem response_from_covariance (M : ObsModel) (hM : M.IsAdmissible) (he : 0 < M.ε) (hg : M.g = ⊤)
    {r A B : ℝ} (hr : 0 < r) (hA : 0 < A) (hB : 0 < B) (hN : M.cost r < ⊤)
    (p : M.Fld)
    (hsize : Integrable (fun k => M.sizeNormSq r k p) (M.obsLaw r ⊤ 0) ∧
      ∫ k, M.sizeNormSq r k p ∂M.obsLaw r ⊤ 0 ≤ B * sqNorm p)
    (hcov : ∀ k (F : M.Fld → ℝ), Measurable F →
      ENNReal.ofReal (cov[fieldPairing (M.smooth r *ᵥ p), F; torusCutLaw M.N M.ε M.g M.lam r k] ^ 2) ≤
        .ofReal A * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r k p * heatBathForm (torusCutLaw M.N M.ε M.g M.lam r k) F))
    {κ : ℝ} (hκ : 0 < κ) :
    let v := M.smooth r *ᵥ p
    let V := meanCondCov M.N M.ε M.g M.lam r ⊤ 0 (fieldPairing v) (fieldPairing v)
    0 < V → V ^ 2 ≤ torusHeatBathResponse M.ε M.lam M.N κ v *
      (V + κ * (A * B * (M.cost r).toReal * r ^ (2 * M.α) * sqNorm p)) := by
  intro v V hV
  have hlam := neg_pos.1 (hM.param.2 hg)
  have hε : M.ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨he, hM.ε_le⟩
  have hp : IsProbabilityMeasure (torusLaw M.N M.ε ⊤ M.lam 0 0) :=
    isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top _ _ _
  have hbase : IsChainBase (⊤ : ℝ≥0∞) (0 : M.Fld) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have hrc : r ∈ chainLengths ⊤ := ⟨hr, le_top⟩
  have e : torusCutLawTop M.N M.ε ⊤ M.lam ⊤ 0 = torusLaw M.N M.ε ⊤ M.lam 0 0 := by
    simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  have hS : 0 ≤ A * B * (M.cost r).toReal * r ^ (2 * M.α) * sqNorm p := by
    have : 0 ≤ sqNorm p := Finset.sum_nonneg fun x _ => sq_nonneg _
    positivity
  have hvb : 0 < meanCondCov M.N M.ε ⊤ M.lam r ⊤ 0 (fieldPairing v) (fieldPairing v) := by
    change 0 < meanCondCov M.N M.ε M.g M.lam r ⊤ 0 (fieldPairing v) (fieldPairing v) at hV
    rwa [hg] at hV
  have hh := variational_lower hε hlam hκ hr hS v hvb
  change meanCondCov M.N M.ε M.g M.lam r ⊤ 0 (fieldPairing v) (fieldPairing v) ^ 2 ≤ _ * (meanCondCov M.N M.ε M.g M.lam r ⊤ 0 (fieldPairing v) (fieldPairing v) + _)
  rw [hg]
  apply hh
  intro F
  have hXm : Measurable (fieldPairing v) := (Variational.continuous_pairing v).measurable
  have hX : MemLp (fieldPairing v) 2 (torusLaw M.N M.ε ⊤ M.lam 0 0) :=
    Variational.memLp_pairing ENNReal.zero_lt_top _ _ _ v
  have hF : MemLp F.1 2 (torusCutLawTop M.N M.ε ⊤ M.lam ⊤ 0) := by simpa only [e] using F.2.2
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 M.N M.ε ⊤ M.lam ⊤ 0 hε.1.le hε.2 (⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩ : IsFerroParam ⊤ (-M.lam)) hbase
  rw [← e] at hX
  have hI := (meanConditionalCovariance M.N M.ε ⊤ M.lam ⊤ 0 hε.1.le hε.2 (⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩ : IsFerroParam ⊤ (-M.lam)) hbase Ω P φ H hch r hrc _ _ hXm F.2.1 hX hF).2.1
  let K := A * (M.cost r).toReal * r ^ (2 * M.α)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let D := fun k => heatBathForm (torusCutLaw M.N M.ε ⊤ M.lam r k) F.1
  have hcond := heatBathResponseConditioning M.ε hε M.lam M.N hlam r ⊤ 0 hr
    (ENNReal.ofReal_lt_top) hbase F.1 F.2.1
  rw [e] at hcond
  have hD' : Integrable D (M.obsLaw r ⊤ 0) := by simpa only [ObsModel.obsLaw, hg] using hcond.1
  have hDe' : ∫ k, D k ∂M.obsLaw r ⊤ 0 ≤ heatBathForm (torusLaw M.N M.ε ⊤ M.lam 0 0) F.1 := by simpa only [ObsModel.obsLaw, hg] using hcond.2
  have hsize0 (k : M.Fld) : 0 ≤ M.sizeNormSq r k p := Finset.sum_nonneg fun x _ =>
    mul_nonneg (zero_le_one.trans (one_le_obsSize hr.le x k)) (sq_nonneg _)
  have hD0 (k : M.Fld) : 0 ≤ D k := by
    have : IsProbabilityMeasure (torusCutLaw M.N M.ε ⊤ M.lam r k) := isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top _ _ _
    exact form_nonneg _ F.1
  have hDbase : 0 ≤ heatBathForm (torusLaw M.N M.ε ⊤ M.lam 0 0) F.1 := form_nonneg _ _
  have hpt (k : M.Fld) : cov[fieldPairing v, F.1; torusCutLaw M.N M.ε ⊤ M.lam r k] ^ 2 ≤
      M.sizeNormSq r k p * (K * D k) := by
    have hh := hcov k F.1 F.2.1
    rw [hg] at hh
    have hne : ENNReal.ofReal A * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r k p * D k) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN.ne) ENNReal.ofReal_ne_top
    have hle := ENNReal.toReal_mono hne hh
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal hA.le, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (hsize0 k)) (hD0 k))] at hle
    exact hle.trans_eq (by dsimp only [K]; ring)
  have h := integrated_covariance_bound hsize.1 (hD'.const_mul K) (by simpa only [ObsModel.obsLaw, hg] using hI) hsize0
    (fun k => mul_nonneg hK (hD0 k)) hpt
  rw [integral_const_mul] at h
  rw [meanCondCov, ← show M.obsLaw r ⊤ 0 = torusObsLaw M.N M.ε ⊤ M.lam r ⊤ 0 by simp only [ObsModel.obsLaw, hg]]
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDe' hK) (integral_nonneg hsize0)).trans ((mul_le_mul_of_nonneg_right hsize.2 (mul_nonneg hK hDbase)).trans_eq ?_))
  dsimp only [K]
  ring

theorem averaged_size (M : ObsModel) {r B : ℝ} (p : M.Fld)
    (hsize : ∀ x : TorusSite M.N, Integrable (fun k => M.size r x k) (M.obsLaw r ⊤ 0) ∧
      ∫ k, M.size r x k ∂M.obsLaw r ⊤ 0 ≤ B) :
    Integrable (fun k => M.sizeNormSq r k p) (M.obsLaw r ⊤ 0) ∧
      ∫ k, M.sizeNormSq r k p ∂M.obsLaw r ⊤ 0 ≤ B * sqNorm p := by
  constructor
  · exact integrable_finsetSum _ fun x _ => (hsize x).1.mul_const (p x ^ 2)
  · change (∫ k, ∑ x, M.size r x k * p x ^ 2 ∂M.obsLaw r ⊤ 0) ≤ B * ∑ x, p x ^ 2
    rw [integral_finsetSum _ (fun x _ => (hsize x).1.mul_const (p x ^ 2)), Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hsize x).2 (sq_nonneg _)

end Phi44Eps.Proofs.HeatCost
