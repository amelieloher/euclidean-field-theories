module

public import Phi44Eps.Proofs.S9.ZeroSource.Profile
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S7.Scaled.Weights
import Phi44Eps.Proofs.S7.Start.Proof

/-!
# Exponential moments of `μ_{2,R}`

Paper `paper/phi44eps.tex`, lines 2770–2782, Step 2 of the proof of Proposition 9.1. The weight is `cosh_N(b (x_i - x_j)_k/R)` for a pair of points and a coordinate, in place of the truncated exponential of
the diameter: this function is smooth, and a jump of one point multiplies its sum at most by the exponential moment of the jump. The diameter is a maximum over these functions.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ZeroSource

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r₁ R₁ : ℝ}

private theorem distance_le {m : ℕ} (x : Fin m → Site) (i j : Fin m) (k : Fin 3) : |(x i k : ℝ) - x j k| ≤ 2 * familyNorm x := by
  have h := abs_sub (x i k : ℝ) (x j k)
  linarith [NormFlow.siteNorm_le_familyNorm x i, NormFlow.siteNorm_le_familyNorm x j, abs_coord_le (x i) k, abs_coord_le (x j) k]

/-- The exponential moment at the fixed length `r₁`, from Lemma 7.5. -/
private theorem exists_quartic_start (h1 : 1 ≤ r₁) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}, IsFlowParam ε g lam → cutSusceptibility ε g lam r₁ < ⊤ →
    |runningMass ε g lam r₁ - 1| ≤ 1 / 10 →
      ∑' x : PinnedFamily Site (2 * 2), ENNReal.ofReal (shapeWeight ε g lam r₁ x.1 * Real.exp (c * familyNorm x.1)) ≤ ENNReal.ofReal (K * runningCoupling ε g lam r₁) := by
  obtain ⟨c, hc, C, hC⟩ := fixedLengthBounds r₁ h1 2 (by norm_num)
  obtain ⟨m, hm, M, hM, hstrip⟩ := Present.exists_strip_bounds
  have hr0 : 0 < r₁ := one_pos.trans_le h1
  set T : ℝ := r₁ ^ (2 * 2) / m ^ (2 * 2) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨c, hc, T * (|C| * c⁻¹), by positivity, fun {ε g lam} hp hχ hy => ?_⟩
  obtain ⟨hg, -, h, -⟩ := hC ε g lam hp hχ hy
  have hα := Present.alphaExp_bounds hp
  have hχm : m ≤ cutChi ε g lam r₁ := by
    refine (hstrip ε g lam r₁ hp hy).1.trans ?_
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
  have hV0 (x : PinnedFamily Site (2 * 2)) : 0 ≤ signedCumulant (cutLaw ε g lam r₁ 0) x.1 := FlowRunning.cumulant_nonneg hp hr0 _ (by rw [Fintype.card_fin]; exact even_two_mul 2) (by simp) _
  have hpre : Scaled.prefactor ε g lam 2 r₁ ≤ T := by
    have h2 : r₁ ^ Scaled.exponent ε 2 ≤ r₁ ^ (2 * 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le h1 ?_
      unfold Scaled.exponent
      push_cast
      linarith [hα.2]
    exact div_le_div₀ (by positivity) h2 (by positivity) (pow_le_pow_left₀ hm.le hχm _)
  have hterm (x : PinnedFamily Site (2 * 2)) : ENNReal.ofReal (shapeWeight ε g lam r₁ x.1 * Real.exp (c * familyNorm x.1)) ≤
      ENNReal.ofReal T * ENNReal.ofReal (signedCumulant (cutLaw ε g lam r₁ 0) x.1 * Real.exp (c * familyNorm x.1)) := by
    rw [← ENNReal.ofReal_mul hT0, Scaled.weight_fin, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpre (hV0 x)) (Real.exp_pos _).le)
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc T, ENNReal.ofReal_mul hT0]
  refine mul_le_mul' le_rfl (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have h3 : (min g 1).toReal ≤ c⁻¹ * runningCoupling ε g lam r₁ := by rwa [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  rw [show 2 - 1 = 1 from rfl, pow_one, mul_assoc]
  exact mul_le_mul (le_abs_self C) h3 ENNReal.toReal_nonneg (abs_nonneg C)

private theorem shapeWeight_lipFamily (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ c > 0, NormFlow.LipFamily R (NormFlow.expSize c) fun r (x : PinnedFamily Site (2 * 2)) => shapeWeight ε g lam r x.1 := by
  obtain ⟨c, hc, h⟩ := NormFlow.cumulant_lipFamily hp hR hχ (n := 2) (by norm_num)
  obtain ⟨hs, _, _, _, hC, _, _⟩ := runningEquations ε g lam R hp hR hχ
  have h1 := h.smul (fun x => (Real.exp_pos _).le) (Scaled.hasDerivAt_prefactor hR hs.chi_pos hC 2).differentiableAt
  refine ⟨c, hc, ?_⟩
  have he : (fun r (x : PinnedFamily Site (2 * 2)) => shapeWeight ε g lam r x.1) = fun r x => Scaled.prefactor ε g lam 2 r * signedCumulant (cutLaw ε g lam r 0) x.1 := by
    funext r x
    exact Scaled.weight_fin x.1
  rw [he]
  exact h1

private theorem siteConv_neg {p q : Site → ℝ} (hp : ∀ x, p (-x) = p x) (hq : ∀ x, q (-x) = q x) (x : Site) : siteConv p q (-x) = siteConv p q x := by
  rw [siteConv, ← (Equiv.neg Site).tsum_eq, siteConv]
  refine tsum_congr fun y => ?_
  rw [Equiv.neg_apply, hp, ← hq (x - y)]
  congr 2
  abel

/-- The weighted sum of `μ_{2,R}` for the points `i`, `j` and the coordinate `k`. -/
@[expose] noncomputable def quarticSum (ε : ℝ) (g : ℝ≥0∞) (lam b : ℝ) (N : ℕ) (k : Fin 3) (i j : Fin (2 * 2)) (R : ℝ) : ℝ :=
  ∑' x : PinnedFamily Site (2 * 2), shapeWeight ε g lam R x.1 * coshN N (b * ((x.1 i k : ℝ) - x.1 j k) / R)

/-- The differential inequality of Step 2. -/
private theorem hasDerivAt_quarticSum (h1 : 1 ≤ r₁) (hh : Run r₁ ε g lam R₁) (hR : R ∈ Set.Icc r₁ R₁) {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1 / 16) (N : ℕ) (k : Fin 3) (i j : Fin (2 * 2))
    (hP : tilt N (b / R) k (profileWeight ε g lam R) ≤ ENNReal.ofReal (21 / 20)) :
    (Summable fun x : PinnedFamily Site (2 * 2) => shapeWeight ε g lam R x.1 * coshN N (b * ((x.1 i k : ℝ) - x.1 j k) / R)) ∧ ∃ d, HasDerivAt (quarticSum ε g lam b N k i j) d R ∧
      d ≤ R⁻¹ * (-(1 / 4) * quarticSum ε g lam b N k i j R + 12 * runningCoupling ε g lam R ^ 1) := by
  obtain ⟨hR1, hχ, hs, hρ0, hρ, ha0, ha⟩ := hh.at h1 hR
  have hp := hh.param
  have hR0 : 0 < R := one_pos.trans_le hR1
  obtain ⟨c, hc, hlip⟩ := shapeWeight_lipFamily hp hR0 hχ
  have hd := (scaledFlow ε g lam R hp hR0 hχ).2.2 2 le_rfl
  have hmass := (loopMasses ε g lam R hp hR0 hχ).2.2.2.2
  obtain ⟨hsP, hsD, hder⟩ := hasDerivAt_weighted hR0.ne' hlip (fun x => hd x.1) (s := fun x : PinnedFamily Site (2 * 2) => b * ((x.1 i k : ℝ) - x.1 j k)) (A := fun j => j.factorial / c ^ j)
    (fun j => by positivity)
    (fun l x => by
      refine (pow_le_pow_left₀ (abs_nonneg _) ?_ l).trans (Present.pow_le_exp hc (NormFlow.familyNorm_nonneg x.1) l)
      rw [abs_mul, abs_of_nonneg hb]
      have h2 := mul_le_mul hb1 (distance_le x.1 i j k) (abs_nonneg _) (by norm_num)
      have h3 := NormFlow.familyNorm_nonneg x.1
      linarith) N
  refine ⟨hsP, _, hder, ?_⟩
  set w : (Fin (2 * 2) → Site) → ℝ := shapeWeight ε g lam R with hwdef
  set F : (Fin (2 * 2) → Site) → ℝ := fun x => coshN N (b * ((x i k : ℝ) - x j k) / R) with hF
  set q := jumpWeight ε g lam R with hqdef
  set a := alphaExp ε * runningMass ε g lam R with hadef
  set ρ := massLoop ε g lam R with hρdef
  set M := quarticSum ε g lam b N k i j R with hM
  have hMF : M = ∑' x : PinnedFamily Site (2 * 2), w x.1 * F x.1 := rfl
  have hw : ∀ x, 0 ≤ w x := Present.shapeWeight_nonneg (n := 2) hp hR0 (by norm_num) (by simp)
  have hws : Present.Shift w := Present.shapeWeight_shift hp hR0
  have hK0 : ∀ x, 0 ≤ smoothingKernel R x := FlowRunning.smoothingKernel_nonneg R
  have hq0 : ∀ v, 0 ≤ q v := Present.siteConv_nonneg hs.profile.1 hK0
  have hqs : ∀ v, q (-v) = q v := siteConv_neg (profile_neg hp hR0) (FlowRunning.smoothingKernel_neg R)
  have hq1 : HasSum q 1 := Present.hasSum_siteConv hs.profile.1 hK0 hs.profile.2 (Present.hasSum_kernel R)
  have hF1 (x : Fin (2 * 2) → Site) : 1 ≤ F x := one_le_coshN _ _
  have hF0 (x : Fin (2 * 2) → Site) : 0 ≤ F x := zero_le_one.trans (hF1 x)
  have hM0 : 0 ≤ M := tsum_nonneg fun x => mul_nonneg (hw _) (hF0 _)
  let i₀ : Fin (2 * 2) := ⟨0, by norm_num⟩
  have hpin (v : (Fin (2 * 2) → Site) → ℝ) (hv : ∀ x, 0 ≤ v x) : ∑' x : PinnedFamily Site (2 * 2), ENNReal.ofReal (v x.1 * F x.1) = pairTilt N (b / R) k v i₀ i j := by
    rw [Present.tsum_pinned (show 0 < 2 * 2 by norm_num) fun x : Fin (2 * 2) → Site => ENNReal.ofReal (v x * F x)]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_mul (hv _)]
    exact congrArg (fun t => ENNReal.ofReal (v x.1) * ENNReal.ofReal (coshN N t)) (by ring)
  have hMe : pairTilt N (b / R) k w i₀ i j = ENNReal.ofReal M := by
    rw [← hpin w hw, hMF, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hw _) (hF0 _)) hsP]
  have hqt : tilt N (b / R) k q ≤ ENNReal.ofReal 1.07 := by
    refine (tilt_conv_le hs.profile.1 hK0 (FlowRunning.smoothingKernel_neg R)).trans ?_
    refine (mul_le_mul' hP (tilt_kernel_le hR1 hb (hb1.trans (by norm_num)))).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : b ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hb hb1 2
    linarith
  have hJ0 (l : Fin (2 * 2)) (x : Fin (2 * 2) → Site) : 0 ≤ jumpShape q l w x := tsum_nonneg fun _ => mul_nonneg (hq0 _) (hw _)
  have hnt : Nontrivial (Fin (2 * 2)) := Fin.nontrivial_iff_two_le.2 (by norm_num)
  have hJ (l : Fin (2 * 2)) := Present.summable_of_ofReal (f := fun x : PinnedFamily Site (2 * 2) => jumpShape q l w x.1 * F x.1) (fun x => mul_nonneg (hJ0 l _) (hF0 _))
    (A := ENNReal.ofReal (1.07 * M)) ENNReal.ofReal_ne_top (by
      rw [hpin _ (hJ0 l), ENNReal.ofReal_mul (by norm_num), ← hMe]
      exact (pairTilt_jump_le hq0 hqs hq1 hw hws l i₀ i j).trans (mul_le_mul' hqt le_rfl))
  simp only [ENNReal.toReal_ofReal (show 0 ≤ 1.07 * M by positivity)] at hJ
  have hκ0 : 0 ≤ a * scaledChi ε g lam R / 2 := by
    have : 0 ≤ scaledChi ε g lam R := mul_nonneg (Real.rpow_nonneg hR0.le _) hs.chi_pos.le
    positivity
  have hC0 (x : Fin (2 * 2) → Site) : 0 ≤ contactShape R (shapeWeight ε g lam R) x :=
    tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (hK0 _)) (Present.shapeWeight_nonneg hp hR0 (n := 3) (by norm_num) (by simp) _)
  have hw1 : HasSum (fun x : PinnedFamily Site (2 * 2) => w x.1) (6 * runningCoupling ε g lam R) := by
    have h2 : Summable fun x : PinnedFamily Site (2 * 2) => w x.1 := hsP.of_nonneg_of_le (fun x => hw _) fun x => le_mul_of_one_le_right (hw _) (hF1 _)
    have h3 := h2.hasSum
    rwa [show ∑' x : PinnedFamily Site (2 * 2), w x.1 = 6 * runningCoupling ε g lam R from hmass] at h3
  have hempty : ({B | Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * 2 - 3} : Finset (Finset (Fin (2 * 2)))) = ∅ := by
    refine filter_eq_empty_iff.2 fun B _ h => ?_
    have := h.2.1.trans h.2.2
    omega
  have hsumJ : HasSum (fun x : PinnedFamily Site (2 * 2) => ∑ l, jumpShape q l w x.1 * F x.1) (∑ l, ∑' x : PinnedFamily Site (2 * 2), jumpShape q l w x.1 * F x.1) :=
    hasSum_sum fun l _ => (hJ l).1.hasSum
  have hsum := (((hsumJ.mul_left a).add (hsP.hasSum.mul_left (-(4 * a) + (ε + 4 * ρ) - 2))).add (hw1.mul_left 2)).mul_left R⁻¹
  refine (hasSum_le (fun x => ?_) hsD.hasSum hsum).trans ?_
  · have h4 := mul_le_mul_of_nonneg_left (two_mul_sub_one_le_eulerN N (b * ((x.1 i k : ℝ) - x.1 j k) / R)) (hw x.1)
    change w x.1 * (2 * (F x.1 - 1)) ≤ _ at h4
    have e1 : jumpGenerator ε g lam R w x.1 = a * (∑ l, jumpShape q l w x.1 - 4 * w x.1) := by
      rw [jumpGenerator, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      rfl
    have h5 := mul_nonneg (mul_nonneg hκ0 (hC0 x.1)) (hF0 x.1)
    have e2 : (3 * (((2 : ℕ) : ℝ) - 1) - ((2 : ℕ) : ℝ) * alphaExp ε - 2 * ((2 : ℕ) : ℝ) * ρ) = -(ε + 4 * ρ) := by
      unfold alphaExp
      push_cast
      ring
    rw [hempty, sum_empty, zero_sub, e1, e2, mul_assoc R⁻¹, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
    change _ * F x.1 - w x.1 * eulerN N (b * ((x.1 i k : ℝ) - x.1 j k) / R) ≤ _
    rw [← sum_mul]
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
    have h3 : ∑ l, ∑' x : PinnedFamily Site (2 * 2), jumpShape q l w x.1 * F x.1 ≤ 4 * (1.07 * M) := by
      refine (sum_le_card_nsmul univ _ _ fun l _ => (hJ l).2).trans_eq ?_
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h4 := mul_le_mul_of_nonneg_left h3 ha0
    have h5 := mul_le_mul_of_nonneg_right ha hM0
    have h6 := mul_le_mul_of_nonneg_right hρ hM0
    have h7 := mul_le_mul_of_nonneg_right hp.2.1 hM0
    rw [← hMF, pow_one]
    linarith

/-- **The exponential moments of `μ_{2,R}`** (Step 2), for the truncated weights. -/
theorem exists_quartic_tilt (h1 : 1 ≤ r₁) : ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, Run r₁ ε g lam R₁ → ∀ R ∈ Set.Icc r₁ R₁,
    ∀ (N : ℕ) (k : Fin 3) (i j : Fin (2 * 2)), (Summable fun x : PinnedFamily Site (2 * 2) => shapeWeight ε g lam R x.1 * coshN N (b * ((x.1 i k : ℝ) - x.1 j k) / R)) ∧
      quarticSum ε g lam b N k i j R ≤ C * runningCoupling ε g lam R := by
  obtain ⟨b₁, hb₁, hb16, hprof⟩ := exists_profile_tilt h1
  obtain ⟨c, hc, K, hK, hstart⟩ := exists_quartic_start h1
  obtain ⟨C, hC, hcomp⟩ := Present.exists_compare 1
  refine ⟨min b₁ (c / 2), lt_min hb₁ (half_pos hc), C * (K + 8 * 12), by positivity, fun b hb hbb {ε g lam R₁} hh R hR N k i j => ?_⟩
  have hbb₁ := hbb.trans (min_le_left _ _)
  have hbc : 2 * b ≤ c := by linarith [hbb.trans (min_le_right _ _)]
  have hr0 : 0 < r₁ := one_pos.trans_le h1
  have key (t : ℝ) (ht : t ∈ Set.Icc r₁ R₁) := hasDerivAt_quarticSum h1 hh ht hb.le (hbb₁.trans hb16) N k i j (hprof b hb hbb₁ hh t ht N k)
  have hw {t : ℝ} (ht : t ∈ Set.Icc r₁ R₁) : ∀ x : Fin (2 * 2) → Site, 0 ≤ shapeWeight ε g lam t x :=
    Present.shapeWeight_nonneg (n := 2) hh.param (hr0.trans_le ht.1) (by norm_num) (by simp)
  have hmem : r₁ ∈ Set.Icc r₁ R₁ := ⟨le_rfl, hR.1.trans hR.2⟩
  refine ⟨(key R hR).1, ?_⟩
  have h2 := hcomp le_rfl h1 (θ := 1) ⟨hh.param, hh.strip, hh.coupling_le⟩ (quarticSum ε g lam b N k i j) K 12 hK (by norm_num)
    (fun t ht => ⟨tsum_nonneg fun x => mul_nonneg (hw ht _) (coshN_nonneg _ _), by obtain ⟨-, d, h, -⟩ := key t ht; exact h.continuousAt, by
      obtain ⟨-, d, h, h'⟩ := key t ht; exact Present.upperRight_mono (Phi44Eps.HasDerivAt.upperRightDerivLE h) h'⟩)
    (by
      have hg0 := (hh.at h1 hmem).2.2.1.coupling_pos
      obtain ⟨h3, h4⟩ := Present.summable_of_ofReal (fun x : PinnedFamily Site (2 * 2) => mul_nonneg (hw hmem x.1) (Real.exp_pos (c * familyNorm x.1)).le) ENNReal.ofReal_ne_top
        (hstart hh.param (hh.strip r₁ hmem).1 (hh.strip r₁ hmem).2)
      rw [ENNReal.toReal_ofReal (by positivity)] at h4
      have hpt (x : PinnedFamily Site (2 * 2)) : shapeWeight ε g lam r₁ x.1 * coshN N (b * ((x.1 i k : ℝ) - x.1 j k) / r₁) ≤ shapeWeight ε g lam r₁ x.1 * Real.exp (c * familyNorm x.1) := by
        refine mul_le_mul_of_nonneg_left ((coshN_le_cosh _ _).trans ((cosh_le_exp_abs _).trans (Real.exp_le_exp.2 ?_))) (hw hmem x.1)
        rw [abs_div, abs_mul, abs_of_pos hb, abs_of_pos hr0]
        have h5 := mul_le_mul_of_nonneg_left (distance_le x.1 i j k) hb.le
        have h6 := mul_le_mul_of_nonneg_right hbc (NormFlow.familyNorm_nonneg x.1)
        exact (div_le_self (mul_nonneg hb.le (abs_nonneg _)) h1).trans (by linarith)
      rw [pow_one]
      exact (Summable.tsum_le_tsum hpt (key r₁ hmem).1 h3).trans h4) R hR
  rwa [pow_one] at h2

end Phi44Eps.Proofs.ZeroSource
