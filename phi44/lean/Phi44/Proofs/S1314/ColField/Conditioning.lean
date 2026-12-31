module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ResponseUpToWavelength
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsBoundsAtEveryField
import Phi44.Proofs.S1314.TwoGrad.CenteredCorrector
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ReverseVariance
import Phi44.Proofs.S1314.TwoGrad.TunedInputs
import Phi44.Proofs.S1314.TwoGrad.LinkFamily
import Phi44.Proofs.S1314.TwoGrad.ChainLaw
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Conditioning a centered corrector at an intermediate scale

The two terms in the split of the covariance in paper line 5223
are controlled by (T2) and the zero-momentum response estimate.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Phi44.Proofs.ColField

open TwoGrad

private theorem pairing_bound {X : Type*} {μ : Measure (X → ℝ)}
    {u v : (X → ℝ) → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu' : (sqNorm μ u).toReal ≤ A ^ 2)
    (hv' : (sqNorm μ v).toReal ≤ B ^ 2) :
    ‖∫ x, conj (u x) * v x ∂μ‖ ≤ A * B := by
  change ‖l2Inner μ u v‖ ≤ _
  rw [scalar_pairing_eq hu hv]
  rw [scalar_sqNorm_eq hu] at hu'
  rw [scalar_sqNorm_eq hv] at hv'
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (le_of_sq_le_sq hu' hA) (le_of_sq_le_sq hv' hB) (norm_nonneg _) hA)

private theorem bounded_stationary_test {L : ℕ} [NeZero L]
    {μ : Measure (TorusField L)} [IsProbabilityMeasure μ]
    (Θ : TorusField L → ℝ) (a a' : ℝ) (hΘ : Differentiable ℝ Θ)
    (hB : ∀ φ, |Θ φ| ≤ a) (hG : ∀ φ, ∑ y, sitePartial y Θ φ ^ 2 ≤ a' ^ 2) (ha' : 0 ≤ a') :
    let f := fun φ => (Θ φ : ℂ)
    IsWeakGrad μ f (classicalGrad f) ∧ (sqNorm μ f).toReal ≤ a ^ 2 ∧
      (sqNormField μ (classicalGrad f)).toReal ≤ a' ^ 2 := by
  intro f
  have ha := (abs_nonneg (Θ 0)).trans (hB 0)
  have hd : Differentiable ℝ f := Complex.ofRealCLM.differentiable.comp hΘ
  have hb (φ : TorusField L) : ‖f φ‖ ≤ a := by
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hB φ
  have hp (y : TorusSite L) (φ : TorusField L) : partialAt f y φ = (sitePartial y Θ φ : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ Θ) φ (Pi.single y 1) = _
    rw [(Complex.ofRealCLM.hasFDerivAt.comp φ (hΘ φ).hasFDerivAt).fderiv]
    rfl
  have hg (φ : TorusField L) : ∑ y, ‖partialAt f y φ‖ ^ 2 ≤ a' ^ 2 := by
    simpa only [hp, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hG φ
  have hf : MemLp f 2 μ :=
    (memLp_top_of_bound hd.continuous.aestronglyMeasurable a (ae_of_all _ hb)).mono_exponent (by simp)
  have hw : IsWeakGrad μ f (classicalGrad f) := weakGrad_of_bounded_partials hd hf fun y =>
    ⟨a', fun φ => le_of_sq_le_sq
      ((Finset.single_le_sum (fun z _ => sq_nonneg ‖partialAt f z φ‖)
        (Finset.mem_univ y)).trans (hg φ)) ha'⟩
  refine ⟨hw, ?_, ?_⟩
  · rw [sqNorm, OneForm.sqNormReal hf]
    calc
      _ ≤ ∫ _ : TorusField L, a ^ 2 ∂μ :=
        integral_mono (OneForm.integrableNormSq hf) (integrable_const _) fun φ =>
          pow_le_pow_left₀ (norm_nonneg _) (hb φ) _
      _ = a ^ 2 := by simp
  · have he (φ : TorusField L) :
        (∑ y, ‖classicalGrad f φ y‖ₑ ^ 2) ≤ ENNReal.ofReal (a' ^ 2) := by
      have hh := ENNReal.ofReal_le_ofReal (hg φ)
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hh
      simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, classicalGrad] using hh
    have hh : sqNormField μ (classicalGrad f) ≤ ENNReal.ofReal (a' ^ 2) :=
      (lintegral_mono he).trans_eq (by simp)
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hh

private theorem midpoint_rates {b k : ℝ} (hb : 1 ≤ b) (hk : 0 ≤ k) (hk' : 4 * k ≤ 1)
    {n j : ℕ} (hnj : n ≤ j) :
    let m := (n + j) / 2
    b ^ m ≤ b ^ j * b ^ (-(2 * k * ((j : ℝ) - n))) ∧
    b ^ (-(4 * k * ((m : ℝ) - n))) ≤ b ^ (2 * k) * b ^ (-(2 * k * ((j : ℝ) - n))) := by
  intro m
  have h₁ : 2 * (m : ℝ) ≤ (n : ℝ) + j := by
    exact_mod_cast (show 2 * m ≤ n + j by dsimp [m]; omega)
  have h₂ : (n : ℝ) + j ≤ 2 * (m : ℝ) + 1 := by
    exact_mod_cast (show n + j ≤ 2 * m + 1 by dsimp [m]; omega)
  have hd : 0 ≤ (j : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hnj)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast b j, ← Real.rpow_add hb₀]
    apply Real.rpow_le_rpow_of_exponent_le hb
    nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr hk') hd]
  · rw [← Real.rpow_add hb₀]
    apply Real.rpow_le_rpow_of_exponent_le hb
    nlinarith only [mul_nonneg hk (sub_nonneg.mpr h₂)]

private theorem scalar_sq_transport (C : ObservationChain) {e n : ℕ} (h : e = n)
    (F : TorusField (C.extSide e) → ℂ) :
    sqNorm (C.extLaw n) (fun φ => F (castField (congrArg C.extSide h).symm φ)) =
      sqNorm (C.extLaw e) F := by
  subst n
  rfl

private theorem covariance_le (hLaw : LevelLawChain.Stmt) (hCons : ChainConsistency.Stmt)
    (hBridge : CorrectorResponseBridge.Stmt) (hResp : ResponseFamily.ExistsUnique.Stmt)
    (D : TunedSetup) {g : ℝ} (hg : 0 < g) (T : TunedFlow D g) (M n m : ℕ)
    (hmM : m ≤ M) {a a' K H : ℝ} (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (hK : 0 ≤ K) (hH : 0 ≤ H)
    (x : TorusSite (D.side M))
    (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (hN : IsCorrector (T.gibbs M) (T.lam M) g (D.ell n) N GN)
    (Θ : TorusField (D.side M) → ℝ) (hΘ : Differentiable ℝ Θ)
    (hΘa : ∀ φ, |Θ φ| ≤ a)
    (hΘa' : ∀ φ, ∑ y, partialAt Θ y φ ^ 2 ≤ a' ^ 2)
    (hVar :
      let Ch := depthChain D.b D.Q M (T.lam M) g
      let hm : 0 + (m + 1) ≤ M + 1 := by omega
      let f := fun φ : TorusField (D.side M) => (Θ φ : ℂ)
      (sqNorm (Ch.extLaw 0)
          (fun φ => f φ - Ch.condExpDown 0 (m + 1) hm (Ch.condExpUp 0 (m + 1) hm f) φ)).toReal
        ≤ (K * D.ell m * a') ^ 2)
    (hWave :
      let μ := T.gibbs M
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ A Z G, IsResponseFamily μ (wave 0) (waveCoeff 0) A Z G →
        sqNorm (T.law M m) (Ch.spinsTo m hmM fun φ => G (D.ell n) φ x - waveCoeff 0 x) ≤
          ENNReal.ofReal ((H / (D.side M : ℝ) ^ 2) ^ 2)) :
    ‖∫ φ, (N φ x - ∫ ψ, N ψ x ∂T.gibbs M) * (Θ φ : ℂ) ∂T.gibbs M‖ ≤
      K * D.ell m * a' + H * a := by
  let C := depthChain D.b D.Q M (T.lam M) g
  let μ := T.gibbs M
  let d := m + 1
  have hd : 0 + d ≤ C.M + 1 := by change 0 + (m + 1) ≤ M + 1; omega
  let ν := C.extLaw (0 + d)
  let u := fun φ => N φ x
  let w := fun φ => u φ - ∫ ψ, u ψ ∂μ
  let f := fun φ => (Θ φ : ℂ)
  have hD := flowDomain_from_levelLaw hLaw
  let : IsProbabilityMeasure (torusGibbs (D.side M) (T.lam M) g) :=
    (hLaw D.b D.Q M (T.lam M) g hg).1.isProbabilityMeasure
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (torusGibbs (D.side M) _ g))
  have hb : (0 : ℝ) < D.b := by exact_mod_cast D.b_pos
  have hr : 0 < D.ell n := pow_pos hb _
  have hmpos : 0 < D.ell m := pow_pos hb _
  obtain ⟨_, _, ⟨A, Z, G, hR⟩, _⟩ := hResp (D.side M) (T.lam M) g hg (0 : TorusSite (D.side M))
  let s := D.ell n ^ 2 * A (D.ell n)
  obtain ⟨hs, hc⟩ := hBridge (D.side M) (T.lam M) g hg (D.ell n) hr
    (A (D.ell n)) (Z (D.ell n)) (G (D.ell n)) (hR _ hr) N GN hN
  have hu : MemLp u 2 μ := (hN.2.2.1 x).1.1
  have hw : MemLp w 2 μ := hu.sub (memLp_const _)
  have hwm : (sqNorm μ w).toReal ≤ 1 ^ 2 := by
    rw [sqNorm, OneForm.sqNormReal hw, complex_variance_eq_sub hu]
    exact (sub_le_self _ (sq_nonneg _)).trans ((hc x).2.2.trans
      (by simpa only [one_pow, inv_one] using inv_anti₀ zero_lt_one hs))
  obtain ⟨hf, hf0, _⟩ := bounded_stationary_test (μ := μ) Θ a a' hΘ hΘa hΘa' ha'
  let P (v : TorusField (D.side M) → ℂ) := C.condExpUp 0 d hd v
  let V : TorusField (D.side M) → ℂ := C.condExpDown 0 d hd (P f)
  have hpf := condExpUp_memLp hD hCons D.b D.Q M (T.lam M) g hg 0 d hd f hf.1
  have hpw := condExpUp_memLp hD hCons D.b D.Q M (T.lam M) g hg 0 d hd w hw
  have hpfm : (sqNorm ν (P f)).toReal ≤ a ^ 2 :=
    (ENNReal.toReal_mono (scalar_sqNorm_ne_top hf.1) hpf.2).trans hf0
  have hV : MemLp V 2 μ :=
    (condExpDown_memLp hD hCons D.b D.Q M (T.lam M) g hg 0 d hd (P f) hpf.1).1
  have hL : 0 < (D.side M : ℝ) ^ 2 := by
    exact sq_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (D.side M)))
  let v (φ : TorusField (D.side M)) := G (D.ell n) φ x - waveCoeff 0 x
  have hv : MemLp v 2 μ := ((hR _ hr).2.1.2.1 x).sub (memLp_const _)
  have he : ∀ᵐ φ ∂μ, (s : ℂ) * u φ - (D.side M : ℂ) ^ 2 * waveCoeff 0 x =
      (D.side M : ℂ) ^ 2 * v φ := by
    filter_upwards [(hc x).1] with φ hφ
    change (D.side M : ℂ) ^ 2 * G (D.ell n) φ x = (s : ℂ) * u φ at hφ
    rw [← hφ]
    simp only [v, mul_sub]
  have hPwm : (sqNorm ν (P w)).toReal ≤ H ^ 2 := by
    have hz := conditional_centered_column_le hD hCons D.b D.Q M (T.lam M) g hg d hd
      u (fun φ => (D.side M : ℂ) ^ 2 * v φ) (s : ℂ)
      ((D.side M : ℂ) ^ 2 * waveCoeff 0 x) hu (hv.const_mul _) he
    have hPv := (condExpUp_memLp hD hCons D.b D.Q M (T.lam M) g hg 0 d hd v hv).1
    have hpEq : ∀ᵐ ψ ∂ν, P (fun φ => (D.side M : ℂ) ^ 2 * v φ) ψ =
        (D.side M : ℂ) ^ 2 * P v ψ := by
      filter_upwards [
        condExpUp_ae_posterior hD hCons D.b D.Q M (T.lam M) g hg 0 d hd v hv,
        condExpUp_ae_posterior hD hCons D.b D.Q M (T.lam M) g hg 0 d hd _ (hv.const_mul ((D.side M : ℂ) ^ 2))]
        with ψ hvψ hwψ
      change C.condExpUp 0 d hd _ ψ = (D.side M : ℂ) ^ 2 * C.condExpUp 0 d hd v ψ
      rw [hwψ.2, hvψ.2, integral_const_mul]
    have hsc (z : ℂ) : ‖(D.side M : ℂ) ^ 2 * z‖ ^ 2 =
        ((D.side M : ℝ) ^ 2) ^ 2 * ‖z‖ ^ 2 := by rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
    have hscal : (sqNorm ν (P fun φ => (D.side M : ℂ) ^ 2 * v φ)).toReal =
        ((D.side M : ℝ) ^ 2) ^ 2 * (sqNorm ν (P v)).toReal := by
      have hmem := (condExpUp_memLp hD hCons D.b D.Q M (T.lam M) g hg 0 d hd _
        (hv.const_mul ((D.side M : ℂ) ^ 2))).1
      simp only [sqNorm]
      rw [OneForm.sqNormReal hmem, OneForm.sqNormReal hPv, ← integral_const_mul]
      exact integral_congr_ae (hpEq.mono fun ψ hψ => (congrArg (fun z : ℂ => ‖z‖ ^ 2) hψ).trans (hsc _))
    have hPv_le : sqNorm ν (P v) ≤ ENNReal.ofReal ((H / (D.side M : ℝ) ^ 2) ^ 2) := by
      have ht : sqNorm (T.law M m) (C.spinsTo m hmM v) = sqNorm ν (P v) :=
        scalar_sq_transport C (Nat.zero_add (m + 1)) (P v)
      exact ht ▸ hWave A Z G hR
    have hPv_real := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hPv_le
    have hn : (sqNorm ν (P w)).toReal ≤
        ‖(s : ℂ)‖ ^ 2 * (sqNorm ν (P w)).toReal := by
      have hs' : 1 ≤ ‖(s : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hs)]; exact hs
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_pow₀ hs')
    apply hn.trans
    change _ ≤ H ^ 2
    exact hz.trans (hscal.le.trans (by
      calc
        _ ≤ ((D.side M : ℝ) ^ 2) ^ 2 * (H / (D.side M : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hPv_real (sq_nonneg _)
        _ = H ^ 2 := by rw [← mul_pow, mul_div_cancel₀ _ hL.ne'] ))
  have hp : (∫ φ, conj (w φ) * V φ ∂μ) = ∫ ψ, conj (P w ψ) * P f ψ ∂ν :=
    chain_pairing hD hCons D.b D.Q M (T.lam M) g hg 0 d hd w (P f) hw hpf.1
  have hres : MemLp (fun φ => f φ - V φ) 2 μ := hf.1.sub hV
  have heq : (∫ φ, conj (w φ) * f φ ∂μ) =
      (∫ φ, conj (w φ) * (f φ - V φ) ∂μ) + ∫ ψ, conj (P w ψ) * P f ψ ∂ν := by
    rw [← hp, ← integral_add (OneForm.integrableInner hw hres)
      (OneForm.integrableInner hw hV)]
    apply integral_congr_ae
    exact ae_of_all _ fun φ => by ring
  have hconj : (∫ φ, w φ * f φ ∂μ) = conj (∫ φ, conj (w φ) * f φ ∂μ) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun φ => by simp [f]
  change ‖∫ φ, w φ * f φ ∂μ‖ ≤ _
  rw [hconj, Complex.norm_conj, heq]
  have hleft := pairing_bound hw hres zero_le_one (by positivity : 0 ≤ K * D.ell m * a') hwm hVar
  have hright : ‖∫ ψ, conj (P w ψ) * P f ψ ∂ν‖ ≤ H * a :=
    pairing_bound hpw.1 hpf.1 hH ha hPwm hpfm
  rw [one_mul] at hleft
  exact (norm_add_le _ _).trans (add_le_add hleft hright)

private theorem small_kap : TunedSetup.Eventually (fun D => 0 ≤ D.kap ∧ 4 * D.kap ≤ 1) := by
  unfold TunedSetup.Eventually
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with k hk
  exact Eventually.of_forall fun b hb ho =>
    Eventually.of_forall fun θ Q hQ hr =>
      Eventually.of_forall fun C =>
        Eventually.of_forall fun K => ⟨hk.1.le, by linarith only [hk.2]⟩

/-- Lemma 14.3(ii), with the conditional variance taken in the
joint spin and observation law. -/
public theorem corrector_covariance
    (hBridge : CorrectorResponseBridge.Stmt) (hFlow : FlowExports.Stmt)
    (hTune : TunedMass.Stmt) (hTransfer : TransferOfGradients.Stmt)
    (hWave : ResponseUpToWavelength.Stmt) (hResp : ResponseFamily.ExistsUnique.Stmt)
    (hLaw : LevelLawChain.Stmt) (hMatrix : TransferMatrix.ExistsUnique.Stmt)
    (hSpin : SpinPotential.Regular.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      ∀ (n j : ℕ), n ≤ j → j ≤ M → ∀ (x : TorusSite (D.side M))
        (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector (T.gibbs M) (T.lam M) g (D.ell n) N GN →
      ∀ (Θ : TorusField (D.side M) → ℝ) (a a' : ℝ), Differentiable ℝ Θ → (∀ φ, |Θ φ| ≤ a) →
        (∀ φ, ∑ y, partialAt Θ y φ ^ 2 ≤ a' ^ 2) → 0 ≤ a' →
        ‖∫ φ, (N φ x - ∫ ψ, N ψ x ∂T.gibbs M) * (Θ φ : ℂ) ∂T.gibbs M‖ ≤
          C * (a + D.ell j * a') * (D.b : ℝ) ^ (-(2 * D.kap * ((j : ℝ) - n))) := by
  let hDom := flowDomain_from_levelLaw hLaw
  let hJ := tuned_link_family hTune boundsAtEveryField hMatrix hSpin
  let hVar := transfer_round_trip_residual hTransfer hDom hCons
  let hCoup := tuned_inputs hTune hFlow
  open MobilityAux in
  refine tunedEventually_mono ?_ (tunedEventually_and small_kap (tunedEventually_and hJ
    (tunedEventually_and hVar (tunedEventually_and hWave hCoup))))
  intro D ⟨⟨hkap, hkap'⟩, hJ, hVar, hWave, hCoup⟩
  obtain ⟨C₁, hC₁, hVar⟩ := hVar
  obtain ⟨C₂, hC₂, hWave⟩ := hWave
  obtain ⟨b₀, hb₀', B, hB, _, _, hCoup⟩ := hCoup
  let K := Real.sqrt C₁
  let H := C₂ * B
  have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  have hb₀ : (0 : ℝ) < D.b := zero_lt_one.trans_le hb
  let C := K + H * (D.b : ℝ) ^ (2 * D.kap)
  have hK : 0 < K := Real.sqrt_pos.2 hC₁
  have hH : 0 < H := mul_pos hC₂ hB
  have hC : 0 < C := add_pos hK (mul_pos hH (Real.rpow_pos_of_pos hb₀ _))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hJ, hVar, hWave, hCoup, Ioo_mem_nhdsGT zero_lt_one] with g hJ hVar hWave hCoup hg
  intro T M hM n j hnj hj x N GN hN Θ a a' hΘ ha ha' hnon
  let m := (n + j) / 2
  have hnm : n ≤ m := by dsimp [m]; omega
  have hmj : m ≤ j := by dsimp [m]; omega
  have hmM := hmj.trans hj
  let Ch := depthChain D.b D.Q M (T.lam M) g
  let f (φ : TorusField (D.side M)) := (Θ φ : ℂ)
  have hμ : IsProbabilityMeasure (T.gibbs M) := (hLaw D.b D.Q M (T.lam M) g hg.1).1.isProbabilityMeasure
  let : IsProbabilityMeasure (T.gibbs M) := hμ
  obtain ⟨hf, _, hgrad⟩ := bounded_stationary_test (μ := T.gibbs M) Θ a a' hΘ ha ha' hnon
  obtain ⟨J, hJ⟩ := hJ T M hM
  have hlen : 0 + (m + 1) ≤ M + 1 := by omega
  have he : Ch.extEll (0 + (m + 1)) = D.ell m := by rw [Nat.zero_add]; rfl
  have hvar := hVar hg.1 T M hM J hJ 0 m hlen f (classicalGrad f) hf
  dsimp only at hvar
  change _ ≤ C₁ * (Ch.extEll 0 / Ch.extEll (0 + (m + 1)))⁻¹ ^ 2 *
    (sqNormField (T.gibbs M) (classicalGrad f)).toReal at hvar
  rw [he, show Ch.extEll 0 = 1 from rfl, one_div, inv_inv] at hvar
  have hvb :
      (sqNorm (Ch.extLaw 0)
          (fun φ => f φ - Ch.condExpDown 0 (m + 1) hlen (Ch.condExpUp 0 (m + 1) hlen f) φ)).toReal
        ≤ (K * D.ell m * a') ^ 2 := by
    refine hvar.trans ((mul_le_mul_of_nonneg_left hgrad (by positivity)).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hC₁.le]
  have hcn := ((hCoup T M hM).1 n (hnm.trans hmM)).2
  have hg1 : 1 ≤ g⁻¹ := by simpa only [inv_one] using inv_anti₀ hg.1 hg.2.le
  have hcn' : T.coup M n ≤ B := hcn.trans (div_le_self hB.le (by linarith only [hg1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  have hcn₀ : 0 ≤ T.coup M n := by
    have hp : 0 ≤ b₀ / (g⁻¹ + (n : ℝ)) := div_nonneg hb₀'.le (by positivity)
    exact hp.trans ((hCoup T M hM).1 n (hnm.trans hmM)).1
  let rate := (D.b : ℝ) ^ (-(4 * D.kap * ((m : ℝ) - n)))
  have hrate : 0 < rate := Real.rpow_pos_of_pos hb₀ _
  have horigin : omegaSymbol (torusMomentum (0 : TorusSite (D.side M))) = 0 := by
    simp [omegaSymbol, torusMomentum]
  have hw :
      ∀ A Z G, IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
      sqNorm (T.law M m) (Ch.spinsTo m hmM fun φ => G (D.ell n) φ x - waveCoeff 0 x) ≤
        ENNReal.ofReal (((H * rate) / (D.side M : ℝ) ^ 2) ^ 2) := by
    intro A Z G hh
    have h := hWave T M hM n (hnm.trans hmM) 0 (by
      change omegaSymbol (torusMomentum (0 : TorusSite (D.side M))) ≤ _
      rw [horigin]
      positivity) A Z G hh
    refine (h.2.2 rfl m hnm hmM x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hL : 0 < (D.side M : ℝ) ^ 2 := sq_pos_of_pos
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (D.side M)))
    refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hL.le) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn' hC₂.le) hrate.le
  have hfCov := covariance_le hLaw hCons hBridge hResp D hg.1 T M n m hmM
    ((abs_nonneg (Θ 0)).trans (ha 0)) hnon hK.le (mul_nonneg hH.le hrate.le)
    x N GN hN Θ hΘ ha ha' hvb hw
  obtain ⟨hsize, hrates⟩ := midpoint_rates hb hkap hkap' hnj
  let r := (D.b : ℝ) ^ (-(2 * D.kap * ((j : ℝ) - n)))
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos hb₀ _).le
  have hsize' : D.ell m ≤ D.ell j * r := hsize
  have hrates' : rate ≤ (D.b : ℝ) ^ (2 * D.kap) * r := hrates
  have ha₀ : 0 ≤ a := (abs_nonneg (Θ 0)).trans (ha 0)
  have hell : 0 ≤ D.ell j := (pow_pos hb₀ _).le
  refine hfCov.trans ?_
  calc
    K * D.ell m * a' + H * rate * a ≤
        K * (D.ell j * r) * a' + H * ((D.b : ℝ) ^ (2 * D.kap) * r) * a :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize' hK.le) hnon)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrates' hH.le) ha₀)
    _ = (K * (D.ell j * a') + (H * (D.b : ℝ) ^ (2 * D.kap)) * a) * r := by ring
    _ ≤ C * (a + D.ell j * a') * r := by
      apply mul_le_mul_of_nonneg_right _ hr
      have ht : 0 ≤ H * (D.b : ℝ) ^ (2 * D.kap) := mul_nonneg hH.le (Real.rpow_nonneg hb₀.le _)
      dsimp only [C]
      nlinarith only [mul_nonneg hK.le ha₀, mul_nonneg ht (mul_nonneg hell hnon)]

end Phi44.Proofs.ColField
