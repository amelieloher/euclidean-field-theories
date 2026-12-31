module

public import Phi44Eps.Defs.P1b.WavePacket
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.PacketWave.LatticeSums
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The wave packet is summable

The bound `‖v_L‖_{ℓ¹} ≤ C L^{3/2}` of `paper/phi44eps.tex`, line 5935, with a constant that depends on the profile `ψ` only. The function `v_L(x)` is
`L^{-3/2}` times the inverse Fourier transform of `ψ` at `x/L`. The transform of `ψ` is a Schwartz function, so `|v_L(x)| ≤ K L^{-3/2} ∏ᵢ (1 + (xᵢ/(2πL))²)⁻¹`,
and the sum of the product over `ℤ³` is at most `(16πL)³`.
-/

public section

open MeasureTheory Set
open scoped FourierTransform ContDiff

namespace Phi44Eps.Proofs.PacketWave

/-! ### The symbol -/

theorem abs_coord_le_norm (p : Space) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p i

/-- The profile vanishes outside the ball of radius `1.1`. -/
theorem profile_eq_zero (ψ : PacketProfile) {q : Space} (hq : 1.1 < ‖q‖) : ψ.toFun q = 0 := by
  by_contra h
  exact absurd (ψ.support_subset h).2 (not_le.mpr hq)

/-- For `L ≥ 1` the function `ψ(Lp)` vanishes if a coordinate of `p` is larger than `1.1`. -/
theorem profile_smul_eq_zero (ψ : PacketProfile) {L : ℝ} (hL : 1 ≤ L) {p : Space} {i : Fin 3} (hp : 1.1 < |p i|) : ψ.toFun (L • p) = 0 := by
  apply profile_eq_zero
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have h1 := abs_coord_le_norm p i
  nlinarith [norm_nonneg p]

theorem profile_smul_eq_zero_of_notMem (ψ : PacketProfile) {L : ℝ} (hL : 1 ≤ L) {p : Space} (hp : p ∉ brillouinZone) : ψ.toFun (L • p) = 0 := by
  have h : ∃ i, ¬ p i ∈ Icc (-Real.pi) Real.pi := by
    by_contra h
    push Not at h
    exact hp h
  obtain ⟨i, hi⟩ := h
  refine profile_smul_eq_zero ψ hL (i := i) ?_
  rw [mem_Icc, ← abs_le, not_le] at hi
  linarith [Real.pi_gt_three]

theorem hasCompactSupport_profile (ψ : PacketProfile) : HasCompactSupport ψ.toFun := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) 1.1) fun q hq => profile_eq_zero ψ ?_
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hq

/-! ### Decay -/

/-- The cosine transform of the profile decays faster than the product of the inverse squares. -/
theorem exists_cosine_bound (ψ : PacketProfile) :
    ∃ K > (0 : ℝ), ∀ w : Space, |∫ q, ψ.toFun q * Real.cos (2 * Real.pi * inner ℝ q w)| ≤ K * ∏ i, (1 + w i ^ 2)⁻¹ := by
  have hc : HasCompactSupport fun q => (ψ.toFun q : ℂ) := (hasCompactSupport_profile ψ).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  let f : SchwartzMap Space ℂ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp ψ.contDiff)
  have hf (q : Space) : f q = (ψ.toFun q : ℂ) := rfl
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ w : Space, (1 + ‖w‖) ^ 6 * ‖(𝓕 f) w‖ ≤ K :=
    ⟨_, fun w => by simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (6, 0)) le_rfl le_rfl (𝓕 f) w⟩
  have hre (w : Space) : ((𝓕 f) w).re = ∫ q, ψ.toFun q * Real.cos (2 * Real.pi * inner ℝ q w) := by
    have hint : Integrable fun q : Space => Complex.exp (((-2 * Real.pi * inner ℝ q w : ℝ) : ℂ) * Complex.I) • f q := by
      refine f.integrable.bdd_smul 1 ?_ (Filter.Eventually.of_forall fun q => (Complex.norm_exp_ofReal_mul_I _).le)
      exact Continuous.aestronglyMeasurable (by fun_prop)
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine (integral_re hint).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))
    change (Complex.exp _ • f q).re = _
    rw [hf, smul_eq_mul, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    congr 1
    rw [← Real.cos_neg]
    congr 1
    ring
  refine ⟨|K| + 1, by positivity, fun w => ?_⟩
  rw [← hre w]
  have hP : 0 < ∏ i, (1 + w i ^ 2) := Finset.prod_pos fun i _ => by positivity
  have hprod : ∏ i, (1 + w i ^ 2) ≤ (1 + ‖w‖) ^ 6 := by
    calc ∏ i, (1 + w i ^ 2) ≤ ∏ _i : Fin 3, (1 + ‖w‖) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
          have h1 := abs_coord_le_norm w i
          have h2 : w i ^ 2 ≤ ‖w‖ ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          nlinarith [norm_nonneg w]
      _ = (1 + ‖w‖) ^ 6 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hP]
  calc |((𝓕 f) w).re| * ∏ i, (1 + w i ^ 2) ≤ ‖(𝓕 f) w‖ * (1 + ‖w‖) ^ 6 :=
        mul_le_mul (Complex.abs_re_le_norm _) hprod hP.le (norm_nonneg _)
    _ ≤ K := by rw [mul_comm]; exact hK w
    _ ≤ |K| + 1 := by linarith [le_abs_self K]

/-- `v_L(x) = (2π)⁻³ L^{3/2} L⁻³ ∫ ψ(q) cos(q·x/L) dq`. -/
theorem packetWave_eq (ψ : PacketProfile) {L : ℝ} (hL : 1 ≤ L) (x : Site) :
    packetWave ψ L x = (2 * Real.pi)⁻¹ ^ 3 * (L ^ (3 / 2 : ℝ) * ((L ^ 3)⁻¹ *
      ∫ q, ψ.toFun q * Real.cos (2 * Real.pi * inner ℝ q ((2 * Real.pi * L)⁻¹ • siteToSpace x)))) := by
  have hL0 : 0 < L := by linarith
  have hdot (p : Space) : momentumDot p x = 2 * Real.pi * inner ℝ (L • p) ((2 * Real.pi * L)⁻¹ • siteToSpace x) := by
    have h : inner ℝ p (siteToSpace x) = momentumDot p x := by
      simp [PiLp.inner_apply, siteToSpace, momentumDot, mul_comm]
    rw [real_inner_smul_left, real_inner_smul_right, h]
    have := Real.pi_pos.ne'
    field_simp
  rw [packetWave, setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
    rw [profile_smul_eq_zero_of_notMem ψ hL hp, mul_zero, zero_mul]]
  simp_rw [hdot, mul_assoc (L ^ (3 / 2 : ℝ))]
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun q => ψ.toFun q * Real.cos (2 * Real.pi * inner ℝ q ((2 * Real.pi * L)⁻¹ • siteToSpace x))) L, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), smul_eq_mul]

/-- The pointwise bound for `v_L`. -/
theorem exists_packetWave_bound (ψ : PacketProfile) :
    ∃ K > (0 : ℝ), ∀ L : ℝ, 1 ≤ L → ∀ x, |packetWave ψ L x| ≤
      K * (L ^ (3 / 2 : ℝ) * (L ^ 3)⁻¹) * ∏ i, (1 + ((x i : ℝ) / (2 * Real.pi * L)) ^ 2)⁻¹ := by
  obtain ⟨K, hK0, hK⟩ := exists_cosine_bound ψ
  refine ⟨(2 * Real.pi)⁻¹ ^ 3 * K, by positivity, fun L hL x => ?_⟩
  have hL0 : 0 < L := by linarith
  have hx (i : Fin 3) : ((2 * Real.pi * L)⁻¹ • siteToSpace x) i = (x i : ℝ) / (2 * Real.pi * L) := by
    simp [siteToSpace, div_eq_inv_mul]
  have h := hK ((2 * Real.pi * L)⁻¹ • siteToSpace x)
  simp only [hx] at h
  rw [packetWave_eq ψ hL, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹ ^ 3),
    abs_of_pos (by positivity : 0 < L ^ (3 / 2 : ℝ)), abs_of_pos (by positivity : 0 < (L ^ 3)⁻¹)]
  calc _ ≤ (2 * Real.pi)⁻¹ ^ 3 * (L ^ (3 / 2 : ℝ) * ((L ^ 3)⁻¹ * (K * ∏ i, (1 + ((x i : ℝ) / (2 * Real.pi * L)) ^ 2)⁻¹))) := by gcongr
    _ = _ := by ring

/-! ### The `ℓ¹` norm -/

/-- **The `ℓ¹` norm of the wave packet** (line 5935): `‖v_L‖_{ℓ¹} ≤ C L^{3/2}` for `L ≥ 1`. -/
theorem exists_packetWave_l1_bound (ψ : PacketProfile) :
    ∃ C > (0 : ℝ), ∀ L : ℝ, 1 ≤ L → Summable (fun x => |packetWave ψ L x|) ∧ ∑' x, |packetWave ψ L x| ≤ C * L ^ (3 / 2 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := exists_packetWave_bound ψ
  refine ⟨K * (16 * Real.pi) ^ 3, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have ha : 1 ≤ 2 * Real.pi * L := by nlinarith [Real.pi_gt_three]
  obtain ⟨hs, ht⟩ := summable_and_tsum_inv_sq_le ha
  have hg : 0 ≤ fun n : ℤ => (1 + ((n : ℝ) / (2 * Real.pi * L)) ^ 2)⁻¹ := fun n => by positivity
  obtain ⟨hs3, ht3⟩ := summable_and_tsum_prod_le hg hs
  have hsum := Summable.of_nonneg_of_le (fun x => abs_nonneg _) (hK L hL) (hs3.mul_left _)
  refine ⟨hsum, (hsum.tsum_le_tsum (hK L hL) (hs3.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  calc _ ≤ K * (L ^ (3 / 2 : ℝ) * (L ^ 3)⁻¹) * (8 * (2 * Real.pi * L)) ^ 3 := by
        refine mul_le_mul_of_nonneg_left (ht3.trans ?_) (by positivity)
        exact pow_le_pow_left₀ (tsum_nonneg hg) ht 3
    _ = _ := by field_simp; ring

end Phi44Eps.Proofs.PacketWave
