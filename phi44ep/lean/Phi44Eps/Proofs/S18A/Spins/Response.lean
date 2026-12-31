module

public import Phi44Eps.Statements.S18A.CostStatements
public import Phi44Eps.Statements.S15.GoodStatements
import Phi44Eps.Proofs.S15.Variational.Lower
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S15.Rate.Mixture
import Phi44Eps.Proofs.S9.Chain.Main
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S18A.ToSpins.Length
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability

/-!
# Response bound from the conditional covariance
The estimate (e.exist.resp) in Proposition 18.6, paper lines 7957–7961.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix Topology

namespace Phi44Eps.Proofs.SpinCost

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

private theorem energy_integrable (M : ObsModel) (hM : M.IsAdmissible) (F : SpinTestFunction (TorusSite M.N)) :
    Integrable (fun φ => ∑ x, spinGradient F.1 φ x ^ 2) (torusLaw M.N M.ε M.g M.lam 0 0) := by
  have hp : IsProbabilityMeasure (torusLaw M.N M.ε M.g M.lam 0 0) := isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
  have hc : Continuous fun φ => ∑ x, spinGradient F.1 φ x ^ 2 :=
    continuous_finsetSum _ fun x _ => (((F.2.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
  have hs : HasCompactSupport (fun φ => ∑ x, spinGradient F.1 φ x ^ 2) := by
    refine F.2.2.mono' fun φ hφ => ?_
    by_contra hn
    exact hφ (by simp [spinGradient, fderiv_of_notMem_tsupport ℝ hn])
  exact hc.integrable_of_hasCompactSupport hs

theorem response_from_covariance (M : ObsModel) (hM : M.IsAdmissible) (he : 0 < M.ε) (hg : M.g < ⊤)
    {r A B : ℝ} (hr : 0 < r) (hA : 0 < A) (hB : 0 < B) (hN : M.cost r < ⊤)
    (p : M.Fld)
    (hsize : Integrable (fun k => M.sizeNormSq r k p) (M.obsLaw r ⊤ 0) ∧
      ∫ k, M.sizeNormSq r k p ∂M.obsLaw r ⊤ 0 ≤ B * sqNorm p)
    (hcov : ∀ k (F : SpinTestFunction (TorusSite M.N)),
      ENNReal.ofReal (cov[fieldPairing (M.smooth r *ᵥ p), F.1; torusCutLaw M.N M.ε M.g M.lam r k] ^ 2) ≤
        .ofReal A * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r k p * dirichletEnergy 1 (torusCutLaw M.N M.ε M.g M.lam r k) F.1))
    {κ : ℝ} (hκ : 0 < κ) :
    let v := M.smooth r *ᵥ p
    let V := meanCondCov M.N M.ε M.g M.lam r ⊤ 0 (fieldPairing v) (fieldPairing v)
    0 < V → V ^ 2 ≤ torusSpinResponse M.ε M.g M.lam M.N κ v *
      (V + κ * (A * B * (M.cost r).toReal * r ^ (2 * M.α) * sqNorm p)) := by
  intro v V hV
  have hε : M.ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨he, hM.ε_le⟩
  have hp : IsProbabilityMeasure (torusLaw M.N M.ε M.g M.lam 0 0) :=
    isProbabilityMeasure_ferroLaw hM.param.1 _ _ _
  have hbase : IsChainBase (⊤ : ℝ≥0∞) (0 : M.Fld) := (ToSpins.isBase_top M).chain
  have hrc : r ∈ chainLengths ⊤ := ⟨hr, le_top⟩
  have e : torusCutLawTop M.N M.ε M.g M.lam ⊤ 0 = torusLaw M.N M.ε M.g M.lam 0 0 := by
    simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  have hS : 0 ≤ A * B * (M.cost r).toReal * r ^ (2 * M.α) * sqNorm p := by
    have : 0 ≤ sqNorm p := Finset.sum_nonneg fun x _ => sq_nonneg _
    positivity
  refine (div_le_iff₀ (add_pos_of_pos_of_nonneg hV (mul_nonneg hκ.le hS))).1
    (variationalFormulasLower M.ε hε M.g hM.param.1 hg M.lam M.N κ r _ v hκ hr hS hV ?_)
  intro F
  have hXm : Measurable (fieldPairing v) := (Variational.continuous_pairing v).measurable
  have hX : MemLp (fieldPairing v) 2 (torusLaw M.N M.ε M.g M.lam 0 0) :=
    Variational.memLp_pairing hM.param.1 _ _ _ v
  have hF : MemLp F.1 2 (torusLaw M.N M.ε M.g M.lam 0 0) :=
    F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 M.N M.ε M.g M.lam ⊤ 0 hε.1.le hε.2 hM.param hbase
  rw [← e] at hX hF
  have hI := (meanConditionalCovariance M.N M.ε M.g M.lam ⊤ 0 hε.1.le hε.2 hM.param hbase Ω P φ H hch r hrc _ _ hXm F.2.1.continuous.measurable hX hF).2.1
  have hD := energy_integrable M hM F
  rw [← e] at hD
  obtain ⟨hDi, hDe⟩ := RateDependence.integral_condMean_top hε.1.le hε.2 hM.param.1 hrc 0 hD
  simp only [e] at hDe
  let K := A * (M.cost r).toReal * r ^ (2 * M.α)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let D := fun k => dirichletEnergy 1 (torusCutLaw M.N M.ε M.g M.lam r k) F.1
  have hD' : Integrable D (M.obsLaw r ⊤ 0) := by
    simpa only [D, dirichletEnergy, Matrix.one_mulVec, ObsModel.obsLaw] using hDi
  have hDe' : ∫ k, D k ∂M.obsLaw r ⊤ 0 = dirichletEnergy 1 (torusLaw M.N M.ε M.g M.lam 0 0) F.1 := by
    simpa only [D, dirichletEnergy, Matrix.one_mulVec, ObsModel.obsLaw] using hDe
  have hsize0 (k : M.Fld) : 0 ≤ M.sizeNormSq r k p := Finset.sum_nonneg fun x _ =>
    mul_nonneg (zero_le_one.trans (one_le_obsSize hr.le x k)) (sq_nonneg _)
  have hD0 (k : M.Fld) : 0 ≤ D k := integral_nonneg fun _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hDbase : 0 ≤ dirichletEnergy 1 (torusLaw M.N M.ε M.g M.lam 0 0) F.1 :=
    integral_nonneg fun _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hpt (k : M.Fld) : cov[fieldPairing v, F.1; torusCutLaw M.N M.ε M.g M.lam r k] ^ 2 ≤
      M.sizeNormSq r k p * (K * D k) := by
    have hh := hcov k F
    have hne : ENNReal.ofReal A * M.cost r * .ofReal (r ^ (2 * M.α) * M.sizeNormSq r k p * D k) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN.ne) ENNReal.ofReal_ne_top
    have hle := ENNReal.toReal_mono hne hh
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal hA.le, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (hsize0 k)) (hD0 k))] at hle
    exact hle.trans_eq (by dsimp only [K]; ring)
  have h := integrated_covariance_bound hsize.1 (hD'.const_mul K) hI hsize0
    (fun k => mul_nonneg hK (hD0 k)) hpt
  rw [integral_const_mul, hDe'] at h
  refine h.trans ((mul_le_mul_of_nonneg_right hsize.2 (mul_nonneg hK hDbase)).trans_eq ?_)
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

end Phi44Eps.Proofs.SpinCost
