module

public import Phi44Eps.Proofs.S7.Bounds.Pairing
public import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Start.Proof

/-!
# The moments of `P_R`

Paper `paper/phi44eps.tex`, lines 2181–2195, Step 3 of the proof of Lemma 7.11 for `n = 1`: `∫ |z|^k dP_R ≤ C_k`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Present

/-- The number `θ` satisfies (e.flow.theta), line 2149. -/
structure SmallLoops (θ : ℝ) : Prop where
  le_one : θ ≤ 1
  massLoop_le : ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 1 ≤ R → cutSusceptibility ε g lam R < ⊤ → |runningMass ε g lam R - 1| ≤ 1 / 10 →
    runningCoupling ε g lam R ≤ θ → massLoop ε g lam R ≤ 1 / 100

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r₀ θ R₁ : ℝ}

/-- The facts at one length of the range. -/
theorem InRange.at (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) (hh : InRange θ r₀ ε g lam R₁) (hR : R ∈ Set.Icc r₀ R₁) :
    1 ≤ R ∧ cutSusceptibility ε g lam R < ⊤ ∧ |runningMass ε g lam R - 1| ≤ 1 / 10 ∧ ShapeSeriesConverge ε g lam R ∧
      0 < runningCoupling ε g lam R ∧ runningCoupling ε g lam R ≤ 1 ∧ 0 ≤ massLoop ε g lam R ∧ massLoop ε g lam R ≤ 1 / 100 ∧
      0 ≤ alphaExp ε * runningMass ε g lam R ∧ alphaExp ε * runningMass ε g lam R ≤ 1.705 := by
  have hR1 := h1.trans hR.1
  obtain ⟨hχ, hy⟩ := hh.strip R hR
  obtain ⟨hs, h0, -⟩ := runningEquations ε g lam R hh.param (one_pos.trans_le hR1) hχ
  have hα := alphaExp_bounds hh.param
  have hy' := abs_le.1 hy
  refine ⟨hR1, hχ, hy, hs, hs.coupling_pos, (hh.small R hR).trans hθ.le_one, h0, hθ.massLoop_le ε g lam R hh.param hR1 hχ hy (hh.small R hR), ?_, ?_⟩
  · exact mul_nonneg (by linarith) (by linarith)
  · nlinarith [hy'.1, hy'.2, hα.1, hα.2]

theorem hasSum_kernel (R : ℝ) : HasSum (smoothingKernel R) 1 := Kernels.hasSum_heatKernel (sq_nonneg R)

/-- The moments at the fixed length `r₀`, from Lemma 7.5. -/
theorem exists_profile_start (h1 : 1 ≤ r₀) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}, IsFlowParam ε g lam → cutSusceptibility ε g lam r₀ < ⊤ →
    |runningMass ε g lam r₀ - 1| ≤ 1 / 10 → siteMoment (profileWeight ε g lam r₀) k ≤ ENNReal.ofReal K := by
  obtain ⟨c, hc, C, hC⟩ := fixedLengthBounds r₀ h1 1 le_rfl
  obtain ⟨m, hm, M, hM, hstrip⟩ := exists_strip_bounds
  have hr0 : 0 < r₀ := one_pos.trans_le h1
  refine ⟨m⁻¹ * (k.factorial / c ^ k) * |C|, by positivity, fun {ε g lam} hp hχ hy => ?_⟩
  have h := (hC ε g lam hp hχ hy).2.2.1
  simp only [Nat.sub_self, pow_zero, mul_one] at h
  have hχm : m ≤ cutChi ε g lam r₀ := by
    refine (hstrip ε g lam r₀ hp hy).1.trans ?_
    refine mul_le_of_le_one_left ENNReal.toReal_nonneg (Real.rpow_le_one_of_one_le_of_nonpos h1 ?_)
    linarith [(alphaExp_bounds hp).1]
  have hG0 (x : Site) := FlowRunning.twoPoint_nonneg hp hr0 x
  have hV (x : Site) : signedCumulant (cutLaw ε g lam r₀ 0) (FlowSeries.pinnedPair x).1 = twoPoint (cutLaw ε g lam r₀ 0) x := by
    have h' := (FlowRunning.cumulant_pair hp hr0 (FlowSeries.pinnedPair x).1).trans
      (FlowRunning.pairMoment_cut hp hr0 ((FlowSeries.pinnedPair x).1 0) ((FlowSeries.pinnedPair x).1 1))
    change _ = twoPoint _ (x - 0) at h'
    rwa [sub_zero] at h'
  have hterm (x : Site) : ENNReal.ofReal (profileWeight ε g lam r₀ x) * ENNReal.ofReal (siteNorm x ^ k) ≤
      ENNReal.ofReal (m⁻¹ * (k.factorial / c ^ k)) *
        ENNReal.ofReal (signedCumulant (cutLaw ε g lam r₀ 0) (FlowSeries.pinnedPair x).1 * Real.exp (c * familyNorm (FlowSeries.pinnedPair x).1)) := by
    rw [hV, FlowSeries.familyNorm_pinnedPair, ← ENNReal.ofReal_mul (show 0 ≤ profileWeight ε g lam r₀ x from div_nonneg (hG0 x) ENNReal.toReal_nonneg), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : profileWeight ε g lam r₀ x ≤ m⁻¹ * twoPoint (cutLaw ε g lam r₀ 0) x := by
      rw [profileWeight, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hχm) (hG0 x)
    calc _ ≤ m⁻¹ * twoPoint (cutLaw ε g lam r₀ 0) x * (k.factorial / c ^ k * Real.exp (c * siteNorm x)) :=
          mul_le_mul h2 (pow_le_exp hc (siteNorm_nonneg x) k) (pow_nonneg (siteNorm_nonneg x) k) (mul_nonneg (inv_nonneg.2 hm.le) (hG0 x))
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (p := m⁻¹ * (k.factorial / c ^ k)) (by positivity)]
  refine mul_le_mul' le_rfl ?_
  refine (ENNReal.tsum_comp_le_tsum_of_injective FlowSeries.pinnedPair_injective fun x : PinnedFamily Site (2 * 1) =>
    ENNReal.ofReal (signedCumulant (cutLaw ε g lam r₀ 0) x.1 * Real.exp (c * familyNorm x.1))).trans ?_
  exact h.trans (ENNReal.ofReal_le_ofReal (le_abs_self C))

/-- One step: a bound for the moment of `P_R * K_R * P_R` gives the moment of `P_R`. -/
private theorem profile_step (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) (k : ℕ) {A b : ℝ} (hA : 1 ≤ A) (hb : 0 ≤ b) (hgap : 1.705 * (A - 1) + 1 / 100 + 1 / 4 ≤ k)
    (hT : ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
      siteMoment (siteConv (siteConv (profileWeight ε g lam R) (smoothingKernel R)) (profileWeight ε g lam R)) k ≤
        ENNReal.ofReal A * siteMoment (profileWeight ε g lam R) k + ENNReal.ofReal (b * R ^ k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
      siteMoment (profileWeight ε g lam R) k ≤ ENNReal.ofReal (C * R ^ k) := by
  obtain ⟨K, hK, hstart⟩ := exists_profile_start h1 k
  obtain ⟨C, hC, hcomp⟩ := exists_compare 0
  refine ⟨C * (K + 8 * (2 * b)) + 1, by positivity, fun {ε g lam R₁} hh => ?_⟩
  set F : Site → ℝ := fun x => siteNorm x ^ k with hF
  have hF0 (x : Site) : 0 ≤ F x := pow_nonneg (siteNorm_nonneg x) k
  set u : ℝ → ℝ := fun r => (r ^ k)⁻¹ * ∑' x, profileWeight ε g lam r x * F x with hu
  have key (R : ℝ) (hR : R ∈ Set.Icc r₀ R₁) : (Summable fun x => profileWeight ε g lam R x * F x) ∧
      ∃ d, HasDerivAt u d R ∧ d ≤ R⁻¹ * (-(1 / 4) * u R + 2 * b * runningCoupling ε g lam R ^ 0) := by
    obtain ⟨hR1, hχ, hy, hs, -, -, hρ0, hρ, ha0, ha⟩ := hh.at hθ h1 hR
    have hp := hh.param
    have hR0 : 0 < R := one_pos.trans_le hR1
    obtain ⟨c, hc, hlip⟩ := NormFlow.profile_lipFamily hp hR0 hχ
    have hd := (scaledFlow ε g lam R hp hR0 hχ).2.1
    obtain ⟨hsP, hsD, hder⟩ := hasDerivAt_pairing hlip hd (F := F) (C := k.factorial / c ^ k)
      (fun x => by rw [abs_of_nonneg (hF0 x)]; exact pow_le_exp hc (siteNorm_nonneg x) k) (by positivity)
    set P := profileWeight ε g lam R with hPdef
    have hP0 : ∀ x, 0 ≤ P x := hs.profile.1
    have hK0 : ∀ x, 0 ≤ smoothingKernel R x := FlowRunning.smoothingKernel_nonneg R
    set M := ∑' x, P x * F x with hM
    have hM0 : 0 ≤ M := tsum_nonneg fun x => mul_nonneg (hP0 x) (hF0 x)
    have hMe : siteMoment P k = ENNReal.ofReal M := by
      rw [hM, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hP0 x) (hF0 x)) hsP]
      exact tsum_congr fun x => (ENNReal.ofReal_mul (hP0 x)).symm
    have hbR : 0 ≤ b * R ^ k := by positivity
    have hW0 (x : Site) : 0 ≤ siteConv (jumpWeight ε g lam R) P x := siteConv_nonneg (siteConv_nonneg hP0 hK0) hP0 x
    obtain ⟨hsT, hTle⟩ := summable_of_ofReal (f := fun x => siteConv (jumpWeight ε g lam R) P x * F x) (fun x => mul_nonneg (hW0 x) (hF0 x)) (A := ENNReal.ofReal (A * M + b * R ^ k))
      ENNReal.ofReal_ne_top (by
        rw [ENNReal.ofReal_add (mul_nonneg (by linarith) hM0) hbR, ENNReal.ofReal_mul (by linarith), ← hMe]
        exact (tsum_congr fun x => ENNReal.ofReal_mul (hW0 x)).trans_le (hT hh R hR))
    rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (by linarith) hM0) hbR)] at hTle
    refine ⟨hsP, ?_⟩
    have hbound : (∑' x, R⁻¹ * (alphaExp ε * runningMass ε g lam R * (siteConv (jumpWeight ε g lam R) P x - P x) + profileDefect ε g lam R x) * F x) ≤
        R⁻¹ * (alphaExp ε * runningMass ε g lam R * ((A - 1) * M + b * R ^ k) + massLoop ε g lam R * M) := by
      have hη (x : Site) : profileDefect ε g lam R x ≤ massLoop ε g lam R * P x := by
        have hc0 : 0 ≤ contactShape R (shapeWeight ε g lam R) (![0, x] : Fin 2 → Site) := by
          refine tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (hK0 _)) ?_
          exact mul_nonneg (div_nonneg (Real.rpow_nonneg hR0.le _) (pow_nonneg hs.chi_pos.le _)) (FlowRunning.cumulant_nonneg hp hR0 _ (by decide) (by decide) _)
        have h2 : 0 ≤ alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 := by positivity
        exact sub_le_self _ (mul_nonneg h2 hc0)
      have hsum := ((hsT.mul_left (alphaExp ε * runningMass ε g lam R)).add (hsP.mul_left (massLoop ε g lam R - alphaExp ε * runningMass ε g lam R))).mul_left R⁻¹
      refine (Summable.tsum_le_tsum (fun x => ?_) hsD hsum).trans ?_
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
        have h3 := mul_le_mul_of_nonneg_right (hη x) (hF0 x)
        linarith
      · rw [tsum_mul_left, (hsT.mul_left _).tsum_add (hsP.mul_left _), tsum_mul_left, tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
        have h3 := mul_le_mul_of_nonneg_left hTle ha0
        change _ + (massLoop ε g lam R - alphaExp ε * runningMass ε g lam R) * M ≤ _
        linarith
    have hpow : HasDerivAt (fun r : ℝ => (r ^ k)⁻¹) (-(k * R⁻¹ * (R ^ k)⁻¹)) R := by
      refine ((hasDerivAt_pow k R).inv (pow_ne_zero k hR0.ne')).congr_deriv ?_
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel]; field_simp; ring
    refine ⟨_, hpow.mul hder, ?_⟩
    have huR : u R = (R ^ k)⁻¹ * M := rfl
    have hi : 0 < (R ^ k)⁻¹ := by positivity
    have hik : (R ^ k)⁻¹ * R ^ k = 1 := inv_mul_cancel₀ (by positivity)
    have hu0 : 0 ≤ u R := by rw [huR]; positivity
    have h4 := mul_le_mul_of_nonneg_left hbound hi.le
    refine (add_le_add_right h4 _).trans ?_
    calc _ = R⁻¹ * (-k * u R + (alphaExp ε * runningMass ε g lam R * ((A - 1) * u R + b * ((R ^ k)⁻¹ * R ^ k)) + massLoop ε g lam R * u R)) := by rw [huR]; ring
      _ ≤ _ := by
        rw [hik, pow_zero, mul_one, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
        have h5 : alphaExp ε * runningMass ε g lam R * ((A - 1) * u R + b) ≤ 1.705 * ((A - 1) * u R + b) :=
          mul_le_mul_of_nonneg_right ha (add_nonneg (mul_nonneg (by linarith) hu0) hb)
        have h6 := mul_le_mul_of_nonneg_right hρ hu0
        have h7 := mul_le_mul_of_nonneg_right hgap hu0
        linarith
  intro R hR
  have hmem : r₀ ∈ Set.Icc r₀ R₁ := ⟨le_rfl, hR.1.trans hR.2⟩
  have hsm {t : ℝ} (ht : t ∈ Set.Icc r₀ R₁) : siteMoment (profileWeight ε g lam t) k = ENNReal.ofReal (∑' x, profileWeight ε g lam t x * F x) := by
    have hP0 := (hh.at hθ h1 ht).2.2.2.1.profile.1
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hP0 x) (hF0 x)) (key t ht).1]
    exact tsum_congr fun x => (ENNReal.ofReal_mul (hP0 x)).symm
  have hu0 {t : ℝ} (ht : t ∈ Set.Icc r₀ R₁) : 0 ≤ u t :=
    mul_nonneg (inv_nonneg.2 (pow_nonneg (zero_le_one.trans (hh.at hθ h1 ht).1) k)) (tsum_nonneg fun x => mul_nonneg ((hh.at hθ h1 ht).2.2.2.1.profile.1 x) (hF0 x))
  have h2 := hcomp hθ.le_one h1 hh u K (2 * b) hK (by positivity)
    (fun t ht => ⟨hu0 ht, by obtain ⟨d, h, -⟩ := (key t ht).2; exact h.continuousAt, by
      obtain ⟨d, h, h'⟩ := (key t ht).2; exact upperRight_mono (Phi44Eps.HasDerivAt.upperRightDerivLE h) h'⟩)
    (by
      have h3 := hstart hh.param (hh.strip r₀ hmem).1 (hh.strip r₀ hmem).2
      rw [hsm hmem, ENNReal.ofReal_le_ofReal_iff hK] at h3
      rw [pow_zero, mul_one]
      exact (mul_le_of_le_one_left ((tsum_nonneg fun x => mul_nonneg ((hh.at hθ h1 hmem).2.2.2.1.profile.1 x) (hF0 x))) (inv_le_one_of_one_le₀ (one_le_pow₀ h1))).trans h3) R hR
  rw [hsm hR]
  refine ENNReal.ofReal_le_ofReal ?_
  have hRk : 0 < R ^ k := pow_pos (one_pos.trans_le (h1.trans hR.1)) k
  rw [pow_zero, mul_one] at h2
  have h4 : (R ^ k)⁻¹ * ∑' x, profileWeight ε g lam R x * F x ≤ C * (K + 8 * (2 * b)) := h2
  rw [inv_mul_le_iff₀ hRk, mul_comm] at h4
  refine h4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hRk.le)

/-- **The moments of `P_R`** (e.flow.moments, first bound), in lattice units. -/
theorem exists_profile_moment (hθ : SmallLoops θ) (h1 : 1 ≤ r₀) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
    siteMoment (profileWeight ε g lam R) k ≤ ENNReal.ofReal (C * R ^ k) := by
  have hcollect {ε : ℝ} {g : ℝ≥0∞} {lam R₁ R : ℝ} (hh : InRange θ r₀ ε g lam R₁) (hR : R ∈ Set.Icc r₀ R₁) :
      (∀ x, 0 ≤ profileWeight ε g lam R x) ∧ HasSum (profileWeight ε g lam R) 1 ∧ (∀ x, profileWeight ε g lam R (-x) = profileWeight ε g lam R x) ∧ 1 ≤ R := by
    obtain ⟨hR1, -, -, hs, -⟩ := hh.at hθ h1 hR
    refine ⟨hs.profile.1, hs.profile.2, fun x => ?_, hR1⟩
    rw [profileWeight, profileWeight, Scaled.twoPoint_neg hh.param (one_pos.trans_le hR1)]
  have hK0 (R : ℝ) : ∀ x, 0 ≤ smoothingKernel R x := FlowRunning.smoothingKernel_nonneg R
  have hη : (0 : ℝ) < 1 / 100 := by norm_num
  have h2 : ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
      siteMoment (profileWeight ε g lam R) 2 ≤ ENNReal.ofReal (C * R ^ 2) := by
    obtain ⟨C, hC, -, hy⟩ := exists_young 2 hη
    obtain ⟨L, hL, hker⟩ := exists_kernel_moment 2
    refine profile_step hθ h1 2 (A := 2 * (1 + 1 / 100)) (b := C * L) (by norm_num) (by positivity) (by norm_num) fun {ε g lam R₁} hh R hR => ?_
    obtain ⟨hP0, hP1, hPs, hR1⟩ := hcollect hh hR
    refine (triple_two_le hP0 (hK0 R) hP1 (hasSum_kernel R) hPs (by norm_num) hC hy).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
    · rw [mul_assoc, ENNReal.ofReal_mul hC]
      exact mul_le_mul' le_rfl (hker R hR1)
  have h1' : ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, InRange θ r₀ ε g lam R₁ → ∀ R ∈ Set.Icc r₀ R₁,
      siteMoment (profileWeight ε g lam R) 1 ≤ ENNReal.ofReal (C * R ^ 1) := by
    obtain ⟨C, hC, h⟩ := h2
    refine ⟨1 + C, by positivity, fun {ε g lam R₁} hh R hR => ?_⟩
    obtain ⟨hP0, hP1, -, hR1⟩ := hcollect hh hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    have h3 (x : Site) : ENNReal.ofReal (siteNorm x ^ 1) ≤ ENNReal.ofReal R * ENNReal.ofReal (siteNorm x ^ 0) + ENNReal.ofReal R⁻¹ * ENNReal.ofReal (siteNorm x ^ 2) := by
      rw [← ENNReal.ofReal_mul hR0.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hR0.le), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : R⁻¹ * (siteNorm x - R) ^ 2 = R⁻¹ * siteNorm x ^ 2 - 2 * siteNorm x + R := by field_simp; ring
      have h5 : 0 ≤ R⁻¹ * (siteNorm x - R) ^ 2 := by positivity
      have h6 := siteNorm_nonneg x
      rw [pow_one, pow_zero, mul_one]
      linarith
    calc _ ≤ ∑' x, ENNReal.ofReal (profileWeight ε g lam R x) * (ENNReal.ofReal R * ENNReal.ofReal (siteNorm x ^ 0) + ENNReal.ofReal R⁻¹ * ENNReal.ofReal (siteNorm x ^ 2)) :=
          ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h3 x)
      _ = ENNReal.ofReal R * siteMoment (profileWeight ε g lam R) 0 + ENNReal.ofReal R⁻¹ * siteMoment (profileWeight ε g lam R) 2 := by
          simp only [mul_add, ENNReal.tsum_add, mul_left_comm _ (ENNReal.ofReal R), mul_left_comm _ (ENNReal.ofReal R⁻¹), ENNReal.tsum_mul_left, siteMoment]
      _ ≤ ENNReal.ofReal R * 1 + ENNReal.ofReal R⁻¹ * ENNReal.ofReal (C * R ^ 2) := add_le_add (by rw [siteMoment_zero hP0 hP1]) (mul_le_mul' le_rfl (h hh R hR))
      _ = _ := by
          rw [mul_one, ← ENNReal.ofReal_mul (inv_nonneg.2 hR0.le), ← ENNReal.ofReal_add hR0.le (by positivity)]
          congr 1
          field_simp
  match k with
  | 0 =>
    refine ⟨1, one_pos, fun {ε g lam R₁} hh R hR => ?_⟩
    obtain ⟨hP0, hP1, -, -⟩ := hcollect hh hR
    rw [siteMoment_zero hP0 hP1]
    simp
  | 1 => exact h1'
  | 2 => exact h2
  | k + 3 =>
    obtain ⟨C₂, hC₂, hm₂⟩ := exists_profile_moment hθ h1 (k + 2)
    obtain ⟨C₁, hC₁, hm₁⟩ := h1'
    obtain ⟨C, hC, -, hy⟩ := exists_young (k + 3) hη
    obtain ⟨L, hL, hker⟩ := exists_kernel_moment (k + 3)
    refine profile_step hθ h1 (k + 3) (A := 2 * (1 + 1 / 100)) (b := (1 + 1 / 100) * (2 * 3 ^ (k + 3) * (C₂ * C₁)) + C * L) (by norm_num) (by positivity)
      (by push_cast; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) fun {ε g lam R₁} hh R hR => ?_
    obtain ⟨hP0, hP1, -, hR1⟩ := hcollect hh hR
    have hR0 : 0 < R := one_pos.trans_le hR1
    refine (triple_le hP0 (hK0 R) hP1 (hasSum_kernel R) (k + 1) (by norm_num) hC hy).trans ?_
    rw [mul_add, add_assoc]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
    · have h5 := mul_le_mul' (hm₂ hh R hR) (hm₁ hh R hR)
      have h6 : ENNReal.ofReal (1 + 1 / 100) * (2 * ENNReal.ofReal (3 ^ (k + 3)) * (ENNReal.ofReal (C₂ * R ^ (k + 2)) * ENNReal.ofReal (C₁ * R ^ 1))) + ENNReal.ofReal C * ENNReal.ofReal (L * R ^ (k + 3)) =
          ENNReal.ofReal (((1 + 1 / 100) * (2 * 3 ^ (k + 3) * (C₂ * C₁)) + C * L) * R ^ (k + 3)) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      rw [← h6]
      exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl h5)) (mul_le_mul' le_rfl (hker R hR1))

end Phi44Eps.Proofs.Present
