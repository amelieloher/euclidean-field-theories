module

public import Phi44Eps.Proofs.S17.Lower.FarKernel
import Phi44Eps.Proofs.S16.Fast.Sites
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.Main
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S17.Shell.Interpolation
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S17.TestVectors.Jensen

/-!
# The first two terms of the two-scale identity far from `x₀`

Paper `paper/phi44eps.tex`, Step 3, lines 7030–7049. For a function `u = u(h_s) ≥ 0` that vanishes outside a set `S` of sites, `E[Y'_v F] ≤ E[|u|²]^{1/2} (∑_{x ∈ S} ‖f(x)‖²_{8/3})^{1/2}` (`lintegral_pair_le`). With
(e.junc.far) this bounds the first two terms of the identity for the shell `S_m` (`far_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Lower

open FastPart (bump)

variable {M : ObsModel} {J : JunctionConstants} {c₁ Rmax R s ρ κ κ' : ℝ} {C : Consts} {h b : M.Fld} {F : M.Fld → ℝ} {u : M.Fld → M.Fld}

/-- `Y_v` is linear in `v`. -/
private theorem fast_sum (hM : M.IsAdmissible) {r : ℝ≥0∞} {k : M.Fld} (hb : M.IsBase r k) (hκ : 0 < κ) (c : M.Fld) (g : TorusSite M.N → M.Fld) :
    M.fast r k κ (∑ x, c x • g x) =ᵐ[M.etaLaw r k] fun η => ∑ x, c x * M.fast r k κ (g x) η := by
  classical
  have hP := ObsForm.isProbabilityMeasure_etaLaw hM r k
  have hi (b : M.Fld) : Integrable (M.obs b) (M.etaLaw r k) := (ObsForm.memLp_obs hM hb b).integrable one_le_two
  have hlin := (responseBilinear M hM _ k hb κ hκ).2.2
  have key (t : Finset (TorusSite M.N)) : M.fast r k κ (∑ x ∈ t, c x • g x) =ᵐ[M.etaLaw r k] fun η => ∑ x ∈ t, c x * M.fast r k κ (g x) η := by
    induction t using Finset.induction_on with
    | empty =>
      filter_upwards [hlin 0 0 0 0] with η hη
      have h1 : M.slow r k κ 0 η = 0 := by simpa using hη.1
      simp [ObsModel.fast, ObsModel.centred, ObsModel.obs, h1]
    | insert z t hz ih =>
      filter_upwards [ih, hlin (g z) (∑ x ∈ t, c x • g x) (c z) 1] with η h1 h2
      have h3 := h2.1
      rw [one_smul, one_mul] at h3
      have h4 (η : M.Fld) : M.obs (c z • g z + ∑ x ∈ t, c x • g x) η = c z * M.obs (g z) η + M.obs (∑ x ∈ t, c x • g x) η := by
        simp only [ObsModel.obs, add_dotProduct, smul_dotProduct, smul_eq_mul]
        ring
      rw [Finset.sum_insert hz, Finset.sum_insert hz, ← h1]
      simp only [ObsModel.fast, ObsModel.centred, h3, h4]
      rw [integral_add ((hi _).const_mul _) (hi _), integral_const_mul]
      ring
  exact key _

/-- `E[Y'_v F | h_ρ] = ∑_x E[u(x) | h_ρ] f(x)` for `v = E[K_s^{1/2} u(h_s) | h_ρ]` (line 7036). -/
theorem ae_pair_eq (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) (hκ' : 0 < κ') (hF : IsFarObs M R h b F) (hu : Measurable u)
    (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤) :
    ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, ∫ η, M.fast (.ofReal ρ) k κ' (M.testVector s s ρ R h u k) η * F η ∂M.etaLaw (.ofReal ρ) k =
      ∑ x, (∫ k', u k' x ∂M.coarseLaw s ρ R h k) * farFun M ρ s κ' F k x := by
  have h0 := hM.s₀_pos
  filter_upwards [TestVector.testVector_eq hM (by linarith) hρs hsR hρR (Matrix.mul_one (M.smooth s)).symm hu hfin, ae_farObs hM hρ hρR hF] with k h1 h2
  have hb := (FastPart.isLongBase hM hρ k).base
  have e : M.testVector s s ρ R h u k = ∑ x, (∫ k', u k' x ∂M.coarseLaw s ρ R h k) • bump M s x := by
    rw [h1]
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, bump, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul, Matrix.mulVec, dotProduct, TestVector.coarseMean, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [e]
  have h3 : ∫ η, M.fast (.ofReal ρ) k κ' (∑ x, (∫ k', u k' x ∂M.coarseLaw s ρ R h k) • bump M s x) η * F η ∂M.etaLaw (.ofReal ρ) k =
      ∫ η, ∑ x, (∫ k', u k' x ∂M.coarseLaw s ρ R h k) * (M.fast (.ofReal ρ) k κ' (bump M s x) η * F η) ∂M.etaLaw (.ofReal ρ) k := by
    refine integral_congr_ae ?_
    filter_upwards [fast_sum hM hb hκ' (fun x => ∫ k', u k' x ∂M.coarseLaw s ρ R h k) (bump M s)] with η h4
    rw [h4, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  have h5 (x : TorusSite M.N) : Integrable (fun η => (∫ k', u k' x ∂M.coarseLaw s ρ R h k) * (M.fast (.ofReal ρ) k κ' (bump M s x) η * F η)) (M.etaLaw (.ofReal ρ) k) :=
    ((ObsResponse.memLp_fast hM hb κ' _).integrable_mul h2.1).const_mul _
  rw [h3, integral_finsetSum _ fun x _ => h5 x]
  exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _

/-- `E[Y'_v F] ≤ E[|u|²]^{1/2} (∑_{x ∈ S} ‖f(x)‖²_{8/3})^{1/2}` if `u ≥ 0` vanishes outside `S`. -/
theorem lintegral_pair_le (hM : M.IsAdmissible) (hρ : 4 * M.s₀ ≤ ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) (hκ' : 0 < κ') (hF : IsFarObs M R h b F) (hu : Measurable u) (hu0 : ∀ k, 0 ≤ u k)
    (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤) {S : Finset (TorusSite M.N)} (hS : ∀ k, ∀ x ∉ S, u k x = 0)
    {f : M.Fld → M.Fld} (hf : Measurable f) (hf0 : ∀ k, 0 ≤ f k) (hfe : ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, farFun M ρ s κ' F k = f k) :
    ∫⁻ k, .ofReal (∫ η, M.fast (.ofReal ρ) k κ' (M.testVector s s ρ R h u k) η * F η ∂M.etaLaw (.ofReal ρ) k) ∂M.obsLaw ρ (.ofReal R) h ≤
      (∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h) ^ (1 / 2 : ℝ) * (∑ x ∈ S, eLpNorm (fun k => f k x) (8 / 3) (M.obsLaw ρ (.ofReal R) h) ^ 2) ^ (1 / 2 : ℝ) := by
  have h0 := hM.s₀_pos
  have hρ0 : 0 < ρ := by linarith
  have hP : IsProbabilityMeasure (M.obsLaw ρ (.ofReal R) h) := NoiseLayer.isProbabilityMeasure_obsLaw hM ρ _ h
  have mu (x : TorusSite M.N) : Measurable fun k => ENNReal.ofReal (u k x) := ((measurable_pi_apply x).comp hu).ennreal_ofReal
  have mf (x : TorusSite M.N) : Measurable fun k => ENNReal.ofReal (f k x) := ((measurable_pi_apply x).comp hf).ennreal_ofReal
  have mc (x : TorusSite M.N) : Measurable fun k => ∫⁻ k', ENNReal.ofReal (u k' x) ∂M.coarseLaw s ρ R h k := TestVector.measurable_lintegral_coarse (F := fun p => ENNReal.ofReal (u p.1 x)) ((mu x).comp measurable_fst)
  have mΦ (x : TorusSite M.N) : Measurable fun k' => ∫⁻ q, ENNReal.ofReal (f q x) ∂M.obsLaw ρ (.ofReal s) k' := measurableObsIntegralSites hM hρ0 hρs (mf x)
  -- the mean over `h_ρ`
  have step1 : ∫⁻ k, .ofReal (∫ η, M.fast (.ofReal ρ) k κ' (M.testVector s s ρ R h u k) η * F η ∂M.etaLaw (.ofReal ρ) k) ∂M.obsLaw ρ (.ofReal R) h ≤
      ∑ x ∈ S, ∫⁻ k, (∫⁻ k', .ofReal (u k' x) ∂M.coarseLaw s ρ R h k) * .ofReal (f k x) ∂M.obsLaw ρ (.ofReal R) h := by
    have m1 (x : TorusSite M.N) : Measurable fun k => (∫⁻ k', ENNReal.ofReal (u k' x) ∂M.coarseLaw s ρ R h k) * ENNReal.ofReal (f k x) := (mc x).mul (mf x)
    rw [← lintegral_finsetSum _ fun x _ => m1 x]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_pair_eq hM hρ hρs hsR hρR hκ' hF hu hfin, hfe] with k h1 h2
    rw [h1, h2]
    have hn (x : TorusSite M.N) : 0 ≤ ∫ k', u k' x ∂M.coarseLaw s ρ R h k := integral_nonneg fun k' => hu0 k' x
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hn x) (hf0 k x), ← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hS _ x hx]]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [ENNReal.ofReal_mul (hn x)]
    refine mul_le_mul_left ?_ _
    rw [← Real.enorm_of_nonneg (hn x)]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun k' => Real.enorm_of_nonneg (hu0 k' x))
  -- the pair `(h_s, h_ρ)` and the inequality of Cauchy and Schwarz
  have step2 (x : TorusSite M.N) : ∫⁻ k, (∫⁻ k', .ofReal (u k' x) ∂M.coarseLaw s ρ R h k) * .ofReal (f k x) ∂M.obsLaw ρ (.ofReal R) h ≤
      (∫⁻ k, .ofReal (u k x ^ 2) ∂M.obsLaw s (.ofReal R) h) ^ (1 / 2 : ℝ) * (eLpNorm (fun k => f k x) (8 / 3) (M.obsLaw ρ (.ofReal R) h) ^ 2) ^ (1 / 2 : ℝ) := by
    have h1 := TestVector.lintegral_coarse (h := h) hM hρ0 hρs hsR hρR (F := fun p => ENNReal.ofReal (u p.1 x) * ENNReal.ofReal (f p.2 x)) (((mu x).comp measurable_fst).mul ((mf x).comp measurable_snd))
    have e1 (k : M.Fld) : ∫⁻ k', ENNReal.ofReal (u k' x) * ENNReal.ofReal (f k x) ∂M.coarseLaw s ρ R h k = (∫⁻ k', .ofReal (u k' x) ∂M.coarseLaw s ρ R h k) * .ofReal (f k x) := lintegral_mul_const _ (mu x)
    have e2 (k' : M.Fld) : ∫⁻ q, ENNReal.ofReal (u k' x) * ENNReal.ofReal (f q x) ∂M.obsLaw ρ (.ofReal s) k' = ENNReal.ofReal (u k' x) * ∫⁻ q, ENNReal.ofReal (f q x) ∂M.obsLaw ρ (.ofReal s) k' := lintegral_const_mul _ (mf x)
    simp only [e1, e2] at h1
    rw [← h1]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two (mu x).aemeasurable (mΦ x).aemeasurable).trans ?_
    simp only [ENNReal.rpow_ofNat]
    refine mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono fun k => ?_) (by norm_num)) (ENNReal.rpow_le_rpow ?_ (by norm_num))
    · rw [ENNReal.ofReal_pow (hu0 k x)]
    · have h2 : ∫⁻ k', (∫⁻ q, ENNReal.ofReal (f q x) ∂M.obsLaw ρ (.ofReal s) k') ^ 2 ∂M.obsLaw s (.ofReal R) h ≤ ∫⁻ q, ENNReal.ofReal (f q x) ^ 2 ∂M.obsLaw ρ (.ofReal R) h := by
        rw [← obsIntegralTowerSites hM h hρ0 hρs hsR ((mf x).pow_const 2)]
        refine lintegral_mono fun k' => ?_
        have hQ : IsProbabilityMeasure (M.obsLaw ρ (.ofReal s) k') := NoiseLayer.isProbabilityMeasure_obsLaw hM ρ _ k'
        exact conditionalSquareSites _ (mf x)
      refine h2.trans (le_trans (le_of_eq ?_) (pow_le_pow_left' (eLpNorm_le_eLpNorm_of_exponent_le (p := 2) (q := 8 / 3) (μ := M.obsLaw ρ (.ofReal R) h) (f := fun k => f k x) ?_) 2))
      · have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := M.obsLaw ρ (.ofReal R) h) (f := fun k => f k x) (p := 2) (by norm_num) ((measurable_pi_apply x).comp hf).aestronglyMeasurable
        norm_num at h3
        have h4 : eLpNorm (fun k => f k x) 2 (M.obsLaw ρ (.ofReal R) h) ^ 2 = ∫⁻ k, ‖f k x‖ₑ ^ 2 ∂M.obsLaw ρ (.ofReal R) h := by exact_mod_cast h3
        rw [h4]
        exact lintegral_congr fun k => by rw [Real.enorm_of_nonneg (hf0 k x)]
      · rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
        norm_num
  refine step1.trans ((Finset.sum_le_sum fun x _ => step2 x).trans ((ENNReal.inner_le_Lp_mul_Lq S _ _ Real.HolderConjugate.two_two).trans ?_))
  have e3 (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by rw [← ENNReal.rpow_mul]; norm_num
  simp only [e3]
  refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) _
  have m2 (x : TorusSite M.N) : Measurable fun k => ENNReal.ofReal (u k x ^ 2) := (((measurable_pi_apply x).comp hu).pow_const 2).ennreal_ofReal
  rw [← lintegral_finsetSum _ fun x _ => m2 x]
  refine lintegral_mono fun k => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ => sq_nonneg _)

/-- The mean over `h_ρ` of the pairing with an increasing function, for the shell `S_m` (lines 7036–7043). -/
private theorem pair_shell_le {D : ℝ} (hD : ∀ (P : Measure M.Fld) [IsProbabilityMeasure P] (r R : ℝ) (f : M.Fld → M.Fld) (𝒦 b : M.Fld), 1 ≤ r → r ≤ R → Measurable f → (∀ ω, 0 ≤ f ω) → 0 ≤ b →
      HasRange c₁ R (max (TestVector.heatConst * C.cov) (2 * C.linear ^ 2) * R ^ M.α) 𝒦 → (∀ x, ∫⁻ ω, .ofReal (f ω x) ∂P ≤ .ofReal ((Matrix.circulant 𝒦 *ᵥ b) x)) →
      (∀ x, eLpNorm (fun ω => f ω x) 4 P ≤ .ofReal (max (TestVector.heatConst * C.cov) (2 * C.linear ^ 2) * r ^ (-((3 - M.α) / 2)) * R ^ (M.α / 2) * √(sqNorm b))) →
      ∀ (x₀ : TorusSite M.N) (m : ℕ), ∑ x ∈ shell R x₀ m, eLpNorm (fun ω => f ω x) (8 / 3) P ^ 2 ≤
        .ofReal (D * 2 ^ (3 * m) * Real.exp (-(c₁ / 8 * 2 ^ m / 6)) * (R / r) ^ 2 * R ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b))
    (I : Inputs c₁ C J M Rmax) (hC : 0 < C.linear) (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) (hρ : 4 * M.s₀ ≤ ρ) (hρs : ρ ≤ s) (hsR : s ≤ R) (hρR : ρ < R) (hRm : R ≤ Rmax) (hκ' : 0 < κ') (hb : 0 ≤ b)
    (hF : IsFarObs M R h b F) (hF4 : eLpNorm F 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (C.linear * R ^ (M.α / 2) * √(sqNorm b))) (hu : Measurable u) (hu0 : ∀ k, 0 ≤ u k)
    (hfin : ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤) (x₀ : TorusSite M.N) (m : ℕ) (hS : ∀ k, ∀ x ∉ shell R x₀ m, u k x = 0) :
    ∫⁻ k, .ofReal (∫ η, M.fast (.ofReal ρ) k κ' (M.testVector s s ρ R h u k) η * F η ∂M.etaLaw (.ofReal ρ) k) ∂M.obsLaw ρ (.ofReal R) h ≤
      (∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (D * 2 ^ (3 * m) * Real.exp (-(c₁ / 8 * 2 ^ m / 6)) * (R / ρ) ^ 2 * R ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b) ^ (1 / 2 : ℝ) := by
  have hM := I.adm
  have h0 := hM.s₀_pos
  have h2 := I.two_le
  have hρ0 : 0 < ρ := by linarith
  have hR0 : 0 < R := by linarith
  have hP : IsProbabilityMeasure (M.obsLaw ρ (.ofReal R) h) := NoiseLayer.isProbabilityMeasure_obsLaw hM ρ _ h
  have hi := fun x => (integrable_farFun (s := s) hM hρ hρR hκ' hF x).aemeasurable
  let f (k : M.Fld) : M.Fld := fun x => max ((hi x).mk _ k) 0
  have hf : Measurable f := Measurable.of_eval fun x => (hi x).measurable_mk.max measurable_const
  have hfe : ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, farFun M ρ s κ' F k = f k := by
    filter_upwards [ae_all_iff.2 fun x => (hi x).ae_eq_mk, ae_farFun_mem (s := s) hM hρ hρR hκ' hF] with k h1 h3
    funext x
    rw [← max_eq_left (h3 x).1]
    exact congrArg (max · 0) (h1 x)
  have hfe' (x : TorusSite M.N) : (fun k => farFun M ρ s κ' F k x) =ᵐ[M.obsLaw ρ (.ofReal R) h] fun k => f k x := hfe.mono fun k hk => congrFun hk x
  refine (lintegral_pair_le hM hρ hρs hsR hρR hκ' hF hu hu0 hfin hS hf (fun k x => le_max_right _ _) hfe).trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
  have hr := hasRange_farKernel (s := s) I hc hc1 (by linarith) hsR (by linarith) hRm
  refine hD _ ρ R f (farKernel M s R) b (by linarith) hρR.le hf (fun k x => le_max_right _ _) hb ⟨hr.1, hr.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR0.le _))⟩ (fun x => ?_) (fun x => ?_) x₀ m
  · refine (lintegral_congr_ae ((hfe' x).mono fun k hk => congrArg ENNReal.ofReal hk.symm)).trans_le ?_
    exact lintegral_farFun_le hM hρ hρR hκ' hF hb x
  · rw [← eLpNorm_congr_ae (hfe' x)]
    refine (eLpNorm_farFun_le hM hρ hρR hκ' hF I (by linarith) hC.le hρs x).trans ((mul_le_mul_right hF4 _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 * C.linear * ρ ^ (-((3 - M.α) / 2)) * (C.linear * R ^ (M.α / 2) * √(sqNorm b)) = 2 * C.linear ^ 2 * (ρ ^ (-((3 - M.α) / 2)) * R ^ (M.α / 2) * √(sqNorm b)) := by ring
      _ ≤ max (TestVector.heatConst * C.cov) (2 * C.linear ^ 2) * (ρ ^ (-((3 - M.α) / 2)) * R ^ (M.α / 2) * √(sqNorm b)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring

/-- **The first two terms of the identity for a shell far from `x₀`** (lines 7030–7043). -/
theorem far_le (hC : 0 < C.linear) (hc : 0 < c₁) (hc1 : c₁ ≤ 1 / 8) : ∃ D : ℝ, 0 < D ∧ ∀ (J : JunctionConstants) (M : ObsModel) (Rmax : ℝ), Inputs c₁ C J M Rmax →
    ∀ (R s ρ κ κ' : ℝ) (h b : M.Fld) (u : M.Fld → M.Fld) (x₀ : TorusSite M.N) (m : ℕ), 4 * M.s₀ ≤ ρ → ρ ≤ s → s ≤ R → ρ < R → R ≤ Rmax → 0 < κ → κ ≤ κ' → 0 ≤ b → Measurable u → (∀ k, 0 ≤ u k) →
      ∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h ≠ ⊤ → (∀ k, ∀ x ∉ shell R x₀ m, u k x = 0) → M.IsTestVector ρ (.ofReal R) h (M.testVector s s ρ R h u) →
      .ofReal (κ * (∫ k, M.response (.ofReal ρ) k κ' (M.testVector s s ρ R h u k) b ∂M.obsLaw ρ (.ofReal R) h) +
          (1 - κ / κ') * ∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (M.testVector s s ρ R h u k)) (M.slowGrad (.ofReal R) h κ b) ∂M.obsLaw ρ (.ofReal R) h) ≤
        .ofReal κ' * ((∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (D * 2 ^ (3 * m) * Real.exp (-(c₁ / 8 * 2 ^ m / 6)) * (R / ρ) ^ 2 * R ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b) ^ (1 / 2 : ℝ)) := by
  obtain ⟨D, hD, H⟩ := shellInterpolation c₁ (max (TestVector.heatConst * C.cov) (2 * C.linear ^ 2)) hc
  refine ⟨D, hD, fun J M Rmax I R s ρ κ κ' h b u x₀ m hρ hρs hsR hρR hRm hκ hκκ hb hu hu0 hfin hS hv => ?_⟩
  have hM := I.adm
  have h0 := hM.s₀_pos
  have hκ' := hκ.trans_le hκκ
  have hR0 : 0 < R := by linarith
  have hR : 4 * M.s₀ ≤ R := by linarith
  have hL := FastPart.isLongBase hM hR h
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hR0).2 hρR
  have hbk (k : M.Fld) := ObsResponse.isBase_ofReal hM (by linarith : M.s₀ < ρ) k
  set v := M.testVector s s ρ R h u with hv'
  set B := (∫⁻ k, .ofReal (sqNorm (u k)) ∂M.obsLaw s (.ofReal R) h) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (D * 2 ^ (3 * m) * Real.exp (-(c₁ / 8 * 2 ^ m / 6)) * (R / ρ) ^ 2 * R ^ (2 * M.α) * starNormSq (c₁ / 8) R x₀ b) ^ (1 / 2 : ℝ) with hB
  have hstep {F : M.Fld → ℝ} (hF : IsFarObs M R h b F) (hF4 : eLpNorm F 4 (M.etaLaw (.ofReal R) h) ≤ .ofReal (C.linear * R ^ (M.α / 2) * √(sqNorm b))) :
      ∫⁻ k, .ofReal (∫ η, M.fast (.ofReal ρ) k κ' (v k) η * F η ∂M.etaLaw (.ofReal ρ) k) ∂M.obsLaw ρ (.ofReal R) h ≤ B :=
    pair_shell_le (fun P hP r R f 𝒦 b => H M.ε ⟨hM.ε_nonneg, hM.ε_le⟩ M.N M.Fld P r R f 𝒦 b) I hC hc hc1 hρ hρs hsR hρR hRm hκ' hb hF hF4 hu hu0 hfin x₀ m hS
  have hc4 := (I.linear R h hR hRm).1 b
  have hB1 := hstep (isFarObs_centred hM hR hb) hc4
  have hB2 := hstep (isFarObs_slow hM hR hκ hb) ((slowPartMoments M hM _ h hL.base κ hκ b 4 (by norm_num) (by norm_num)).1.trans hc4)
  have f2 := (obsOrderFreezing M hM (.ofReal R) h hL ρ hρ hlt.le).2
  obtain ⟨-, i2, i3, -⟩ := twoScaleIdentity M hM (.ofReal R) h hL ρ hρ hlt κ κ' hκ hκ' b v hv
  have e1 : ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, M.response (.ofReal ρ) k κ' (v k) b = ∫ η, M.fast (.ofReal ρ) k κ' (v k) η * M.centred (.ofReal R) h b η ∂M.etaLaw (.ofReal ρ) k := by
    filter_upwards [(f2 _ _ (ObsForm.centred_hasGradient hM hL.base b)).1] with k hk
    have h1 := slowPartForm M hM _ k (hbk k) κ' hκ' (v k)
    refine mul_left_cancel₀ hκ'.ne' ?_
    rw [ObsForm.response_symm hM (hbk k) hκ', (h1.2.2.2.1 b).1, ObsForm.energy_comm hM (hbk k)]
    exact h1.2.2.1 _ _ hk
  have e2 : ∀ᵐ k ∂M.obsLaw ρ (.ofReal R) h, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (v k)) (M.slowGrad (.ofReal R) h κ b) =
      κ' * ∫ η, M.fast (.ofReal ρ) k κ' (v k) η * M.slow (.ofReal R) h κ b η ∂M.etaLaw (.ofReal ρ) k := by
    filter_upwards [(f2 _ _ (ObsForm.slow_hasGradient hM hL.base hκ b)).1] with k hk
    exact (slowPartForm M hM _ k (hbk k) κ' hκ' (v k)).2.2.1 _ _ hk
  have hle {φ : M.Fld → ℝ} (hφ : Integrable φ (M.obsLaw ρ (.ofReal R) h)) : ENNReal.ofReal (∫ k, φ k ∂M.obsLaw ρ (.ofReal R) h) ≤ ∫⁻ k, .ofReal (φ k) ∂M.obsLaw ρ (.ofReal R) h := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
  have b1 : ENNReal.ofReal (∫ k, M.response (.ofReal ρ) k κ' (v k) b ∂M.obsLaw ρ (.ofReal R) h) ≤ B :=
    (hle i2).trans ((lintegral_congr_ae (e1.mono fun k hk => congrArg ENNReal.ofReal hk)).trans_le hB1)
  have b2 : ENNReal.ofReal (∫ k, M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' (v k)) (M.slowGrad (.ofReal R) h κ b) ∂M.obsLaw ρ (.ofReal R) h) ≤ .ofReal κ' * B := by
    refine (hle i3).trans ((lintegral_congr_ae (e2.mono fun k hk => congrArg ENNReal.ofReal hk)).trans_le ?_)
    simp only [ENNReal.ofReal_mul hκ'.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hB2 _
  have hq : 0 ≤ 1 - κ / κ' := sub_nonneg.2 ((div_le_one hκ').2 hκκ)
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_mul hq]
  refine (add_le_add (mul_le_mul_right b1 _) (mul_le_mul_right b2 _)).trans_eq ?_
  rw [← mul_assoc (ENNReal.ofReal (1 - κ / κ')), ← ENNReal.ofReal_mul hq, ← add_mul, ← ENNReal.ofReal_add hκ.le (mul_nonneg hq hκ'.le)]
  congr 2
  field_simp
  ring

end Phi44Eps.Proofs.Lower
