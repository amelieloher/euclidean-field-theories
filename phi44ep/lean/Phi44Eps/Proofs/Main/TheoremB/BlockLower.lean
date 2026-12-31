module

public import Phi44Eps.Proofs.Main.TheoremB.BlockMoments
public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S8.BlockSpin.Cumulant
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Interaction.Monotone

/-! Concentration of the profiles in the interior of a block (lines 2708–2715). -/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.TheoremB

open Present BlockSpin

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r a : ℝ}

private theorem siteToSpace_zero : siteToSpace 0 = 0 := by
  have h := siteToSpace_add 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private def pairSites : Site ≃ Pin (0 : Fin 2) where
  toFun z := ⟨![0, z], rfl⟩
  invFun x := x.1 1
  left_inv _ := rfl
  right_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · exact x.2.symm
    · rfl

private theorem bad_mass {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) {w m : (ι → Site) → ℝ} {B : ℝ}
    (ha : 0 < a)
    (hbad : ∀ z : Pin i₀, ¬ (∀ i, siteNorm (z.1 i) ≤ R / 4) → a ^ 2 / 16 ≤ m z.1)
    (hM : ∑' z : Pin i₀, ENNReal.ofReal (w z.1) * ENNReal.ofReal (m z.1) ≤ ENNReal.ofReal B) :
    ∑' z : Pin i₀, (@ite ℝ≥0∞ (∀ i, siteNorm (z.1 i) ≤ R / 4) Fintype.decidableForallFintype 0 (ENNReal.ofReal (w z.1))) ≤ ENNReal.ofReal (16 / a ^ 2 * B) := by
  have h : 0 ≤ 16 / a ^ 2 := by positivity
  rw [ENNReal.ofReal_mul h]
  refine le_trans ?_ (mul_le_mul' le_rfl hM)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : ∀ i, siteNorm (z.1 i) ≤ R / 4
  · simp [hz]
  · rw [ite_eq_right hz, ← mul_assoc, mul_comm (ENNReal.ofReal (16 / a ^ 2)), mul_assoc, ← ENNReal.ofReal_mul h]
    refine le_mul_of_one_le_right' ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hb := hbad z hz
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha _)]
    linarith

private theorem profile_pairing_lower (hp : IsFlowParam ε g lam) (hr : 0 < r) (ha : 0 < a) (hR : R = a * r)
    (hχ : cutSusceptibility ε g lam r < ⊤) {P : ℝ} (hP : 32 * P ≤ a ^ 2)
    (hprof : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε g lam r ≤ ENNReal.ofReal P) :
    (1 / 2 : ℝ) * (supBall (R / 4)).card ≤ ∑ c : Fin 2 → supBall (R / 2), profileWeight ε g lam r ((c 1 : Site) - c 0) := by
  let w : (Fin 2 → Site) → ℝ := fun z => profileWeight ε g lam r (z 1 - z 0)
  let m : (Fin 2 → Site) → ℝ := fun z => ‖scaledSite r (z 1 - z 0)‖ ^ 2
  have hs := (runningEquations ε g lam r hp hr hχ).1
  have hshift : Shift w := by intro z c; dsimp [w]; rw [add_sub_add_right_eq_sub]
  have h0 : ∑' z : Pin (0 : Fin 2), ENNReal.ofReal (w z.1) = ENNReal.ofReal 1 := by
    rw [← pairSites.tsum_eq]
    change ∑' z : Site, ENNReal.ofReal (profileWeight ε g lam r (z - 0)) = _
    simp only [sub_zero]
    rw [← ENNReal.ofReal_tsum_of_nonneg hs.profile.1 hs.profile.2.summable, hs.profile.2.tsum_eq]
  have hM : ∑' z : Pin (0 : Fin 2), ENNReal.ofReal (w z.1) * ENNReal.ofReal (m z.1) ≤ ENNReal.ofReal P := by
    rw [lintegral_runningProfile] at hprof
    rw [← pairSites.tsum_eq]
    change ∑' z : Site, ENNReal.ofReal (profileWeight ε g lam r (z - 0)) * ENNReal.ofReal (‖scaledSite r (z - 0)‖ ^ 2) ≤ _
    simpa only [sub_zero] using hprof
  have hbad : ∑' z : Pin (0 : Fin 2), (@ite ℝ≥0∞ (∀ i, siteNorm (z.1 i) ≤ R / 4) Fintype.decidableForallFintype 0 (ENNReal.ofReal (w z.1))) ≤ ENNReal.ofReal (1 / 2) := by
    refine (bad_mass (a := a) (R := R) (m := m) 0 ha ?_ hM).trans (ENNReal.ofReal_le_ofReal ?_)
    · intro z hz
      have hR0 : 0 ≤ R := by rw [hR]; positivity
      have h : R / 4 < siteNorm (z.1 1) := by
        by_contra! h
        apply hz
        intro i
        fin_cases i
        · simpa [z.2, siteNorm, siteToSpace_zero] using show 0 ≤ R / 4 by positivity
        · exact h
      dsimp [m]
      rw [z.2, sub_zero, norm_scaled hr, inv_mul_eq_div]
      have h1 : a / 4 ≤ siteNorm (z.1 1) / r := (le_div_iff₀ hr).2 (by rw [hR] at h; linarith)
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ a / 4) h1 2]
    · rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos ha _)]
      linarith
  have h := pairing_lower (R := R) (w := w) 0 zero_le_one h0 hbad
  rw [pairing_univ_general hshift, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hs.profile.1 _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun c _ => hs.profile.1 _)).1 h

private theorem shape_pairing_lower (hp : IsFlowParam ε g lam) (hr : 0 < r) (ha : 0 < a) (hR : R = a * r)
    (hχ : cutSusceptibility ε g lam r < ⊤) {M : ℝ} (hM : 32 * M ≤ a ^ 2)
    (hmoment : ∫⁻ z, ENNReal.ofReal (pairDistSum 2 z) ∂runningShape ε g lam r 2 ≤ ENNReal.ofReal (M * runningCoupling ε g lam r)) :
    3 * runningCoupling ε g lam r * (supBall (R / 4)).card ≤ ∑ c : Fin 4 → supBall (R / 2), shapeWeight ε g lam r (fun i => (c i : Site)) := by
  let w : (Fin 4 → Site) → ℝ := shapeWeight ε g lam r
  let m : (Fin 4 → Site) → ℝ := fun z => pairDistSum 2 fun i => scaledSite r (z i)
  let G := runningCoupling ε g lam r
  have hs := (runningEquations ε g lam r hp hr hχ).1
  have hg := hs.coupling_pos
  have hw (z : Fin 4 → Site) : 0 ≤ w z := shapeWeight_nonneg hp hr (n := 2) (by norm_num) (by simp) z
  have hshift : Shift w := shapeWeight_shift hp hr
  have h0 : ∑' z : Pin (0 : Fin 4), ENNReal.ofReal (w z.1) = ENNReal.ofReal (6 * G) := by
    have hmass := (loopMasses ε g lam r hp hr hχ).2.2.2.2
    obtain ⟨-, c, hc, hsum⟩ := hs.shape 2 (by norm_num)
    have hsum' : Summable fun z : PinnedFamily Site 4 => signedCumulant (cutLaw ε g lam r 0) z.1 :=
      hsum.of_nonneg_of_le (fun z => quartic_nonneg hp hr z.1) (fun z => le_mul_of_one_le_right (quartic_nonneg hp hr z.1) (Real.one_le_exp (mul_nonneg hc.le (NormFlow.familyNorm_nonneg _))))
    have hsumw : Summable fun z : PinnedFamily Site 4 => w z.1 := by
      refine (hsum'.mul_left (r ^ (2 * alphaExp ε - 3 * (2 - 1)) / cutChi ε g lam r ^ 4)).congr fun z => ?_
      exact (shapeWeight_fin 2 z.1).symm
    have hcast := tsum_pinned (m := 4) (by norm_num) (fun z => ENNReal.ofReal (w z))
    change _ = (∑' z : Pin (0 : Fin 4), ENNReal.ofReal (w z.1)) at hcast
    rw [← hcast, ← ENNReal.ofReal_tsum_of_nonneg (fun z : PinnedFamily Site 4 => hw z.1) hsumw]
    exact congrArg ENNReal.ofReal hmass
  have hM' : ∑' z : Pin (0 : Fin 4), ENNReal.ofReal (w z.1) * ENNReal.ofReal (m z.1) ≤ ENNReal.ofReal (M * G) := by
    rw [lintegral_runningShape] at hmoment
    have hcast := tsum_pinned (m := 4) (by norm_num) (fun z => ENNReal.ofReal (w z) * ENNReal.ofReal (m z))
    change _ = (∑' z : Pin (0 : Fin 4), ENNReal.ofReal (w z.1) * ENNReal.ofReal (m z.1)) at hcast
    rw [← hcast]
    exact hmoment
  have hbad : ∑' z : Pin (0 : Fin 4), (@ite ℝ≥0∞ (∀ i, siteNorm (z.1 i) ≤ R / 4) Fintype.decidableForallFintype 0 (ENNReal.ofReal (w z.1))) ≤ ENNReal.ofReal (6 * G / 2) := by
    refine (bad_mass (a := a) (R := R) (m := m) 0 ha ?_ hM').trans (ENNReal.ofReal_le_ofReal ?_)
    · intro z hz
      obtain ⟨i, hi⟩ := not_forall.1 hz
      have hR0 : 0 ≤ R := by rw [hR]; positivity
      have hi0 : i ≠ 0 := by
        intro e
        apply hi
        subst i
        simpa [z.2, siteNorm, siteToSpace_zero] using show 0 ≤ R / 4 by positivity
      have h1 : a / 4 ≤ siteNorm (z.1 i) / r := (le_div_iff₀ hr).2 (by rw [hR] at hi; push Not at hi; linarith)
      have h2 : (a / 4) ^ 2 ≤ ‖scaledSite r (z.1 0) - scaledSite r (z.1 i)‖ ^ 2 := by
        rw [z.2, show scaledSite r 0 = 0 by rw [scaledSite, siteToSpace_zero, smul_zero], zero_sub, norm_neg, norm_scaled hr, inv_mul_eq_div]
        exact pow_le_pow_left₀ (by positivity) h1 2
      have h3 : ‖scaledSite r (z.1 0) - scaledSite r (z.1 i)‖ ^ 2 ≤ m z.1 := by
        refine le_trans ?_ (single_le_sum (f := fun j : Fin 4 => ∑ k ∈ Ioi j, ‖scaledSite r (z.1 j) - scaledSite r (z.1 k)‖ ^ 2) (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ 0))
        exact single_le_sum (f := fun j : Fin 4 => ‖scaledSite r (z.1 0) - scaledSite r (z.1 j)‖ ^ 2) (fun _ _ => by positivity) (mem_Ioi.2 (Fin.pos_iff_ne_zero.2 hi0))
      nlinarith only [h2, h3]
    · have h : 16 / a ^ 2 * M ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos ha _)]
        linarith
      calc _ = (16 / a ^ 2 * M) * G := by ring
        _ ≤ (1 / 2) * G := mul_le_mul_of_nonneg_right h hg.le
        _ ≤ _ := by linarith
  have h := pairing_lower (R := R) (w := w) 0 (show 0 ≤ 6 * G by positivity) h0 hbad
  rw [pairing_univ_general hshift, ← ENNReal.ofReal_sum_of_nonneg (fun c _ => hw _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun c _ => hw _)).1 h
  convert h' using 1
  ring

theorem variance_cut_lower (hp : IsFlowParam ε g lam) (hr : 0 < r) (ha : 4 ≤ a) (hR : R = a * r) (hR4 : 4 ≤ R)
    (hχ : cutSusceptibility ε g lam r < ⊤) {P c : ℝ} (hc : 0 < c) (hP : 32 * P ≤ a ^ 2)
    (hchi : c ≤ scaledChi ε g lam r)
    (hprof : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε g lam r ≤ ENNReal.ofReal P) :
    c / (128 * a ^ 2) ≤ ∫ φ, blockSpin ε R φ ^ 2 ∂cutLaw ε g lam r 0 := by
  have ha0 : 0 < a := by linarith
  have hRp : 0 < R := by linarith
  have hα := alphaExp_bounds hp
  have hs := (runningEquations ε g lam r hp hr hχ).1
  have hexp := ((blockQuartic_limit (R := R) hp hRp).1 r hr)
  have h := profile_pairing_lower hp hr ha0 hR hχ hP hprof
  let Q := supBall (R / 2)
  have he : (∑ z : Fin 2 → Q, profileWeight ε g lam r ((z 1 : Site) - z 0)) = ∑ x ∈ Q, ∑ y ∈ Q, profileWeight ε g lam r (y - x) := by
    rw [← (finTwoArrowEquiv Q).symm.sum_comp]
    simp only [finTwoArrowEquiv_symm_apply, Fintype.sum_prod_type, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← sum_coe_sort Q]
    exact sum_congr rfl fun x _ => sum_coe_sort Q fun y => profileWeight ε g lam r (y - x)
  rw [he] at h
  have hχ' : c * r ^ alphaExp ε ≤ cutChi ε g lam r := by
    have he' : cutChi ε g lam r = scaledChi ε g lam r * r ^ alphaExp ε := by rw [scaledChi, mul_right_comm, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [he']
    exact mul_le_mul_of_nonneg_right hchi (Real.rpow_nonneg hr.le _)
  have hsum : (∑ x ∈ Q, ∑ y ∈ Q, pairMoment (cutLaw ε g lam r 0) x y) = cutChi ε g lam r * ∑ x ∈ Q, ∑ y ∈ Q, profileWeight ε g lam r (y - x) := by
    simp only [mul_sum, FlowRunning.pairMoment_cut hp hr, profileWeight]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_div_cancel₀ _ hs.chi_pos.ne']
  have hnorm : (R ^ (-((3 + alphaExp ε) / 2))) ^ 2 = R ^ (-(3 + alphaExp ε)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
    congr 1
    push_cast
    ring
  have hcard := inner_card_lower hR4
  have hratio : r / R = a⁻¹ := by rw [hR]; field_simp
  have hpower : (r / R) ^ alphaExp ε ≥ (a ^ 2)⁻¹ := by
    rw [hratio, Real.inv_rpow ha0.le, ← Real.rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha0 _) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hα.2]))
  rw [block_variance_eq hexp, hnorm, hsum]
  calc
    c / (128 * a ^ 2) = c / 128 * (a ^ 2)⁻¹ := by ring
    _ ≤ c / 128 * (r / R) ^ alphaExp ε := mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = R ^ (-(3 + alphaExp ε)) * (c * r ^ alphaExp ε) * ((1 / 2) * (R / 4) ^ 3) := by
      rw [Real.div_rpow hr.le hRp.le, Real.rpow_neg hRp.le, ← Real.rpow_natCast (R / 4), Real.div_rpow hRp.le (by norm_num)]
      have he : R ^ (3 + alphaExp ε) = R ^ 3 * R ^ alphaExp ε := by rw [Real.rpow_add hRp, show R ^ (3 : ℝ) = R ^ (3 : ℕ) from Real.rpow_natCast R 3]
      rw [he]
      norm_num only [Nat.cast_ofNat, Real.rpow_natCast]
      field_simp
      norm_num
      ring
    _ ≤ R ^ (-(3 + alphaExp ε)) * cutChi ε g lam r * ((1 / 2) * (supBall (R / 4)).card) := by
      have hc0 := hs.chi_pos.le
      gcongr
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hs.chi_pos.le) (Real.rpow_nonneg hRp.le _)

theorem quartic_cut_lower (hp : IsFlowParam ε g lam) (hr : 0 < r) (ha : 4 ≤ a) (hR : R = a * r) (hR4 : 4 ≤ R)
    (hχ : cutSusceptibility ε g lam r < ⊤) {M c : ℝ} (hc : 0 < c) (hM : 32 * M ≤ a ^ 2)
    (hchi : c ≤ scaledChi ε g lam r)
    (hmoment : ∫⁻ z, ENNReal.ofReal (pairDistSum 2 z) ∂runningShape ε g lam r 2 ≤ ENNReal.ofReal (M * runningCoupling ε g lam r)) :
    (3 * c ^ 4 / (64 * a ^ 7)) * runningCoupling ε g lam r ≤ blockQuartic ε R (cutLaw ε g lam r 0) := by
  have ha0 : 0 < a := by linarith
  have hRp : 0 < R := by linarith
  have hs := (runningEquations ε g lam r hp hr hχ).1
  have hg := hs.coupling_pos
  have hexp := (blockQuartic_limit (R := R) hp hRp).1 r hr
  have h := shape_pairing_lower hp hr ha0 hR hχ hM hmoment
  let Q := supBall (R / 2)
  let A := scaledChi ε g lam r
  let G := runningCoupling ε g lam r
  have hA0 : 0 ≤ A := hc.le.trans hchi
  have he (z : Fin 4 → Site) : signedCumulant (cutLaw ε g lam r 0) z = A ^ 4 * r ^ (6 + ε) * shapeWeight ε g lam r z := by
    rw [shapeWeight_fin 2]
    have he : (2 : ℝ) * alphaExp ε - 3 * (2 - 1) = ε := by unfold alphaExp; ring
    change _ = A ^ 4 * r ^ (6 + ε) * (r ^ ((2 : ℝ) * alphaExp ε - 3 * (2 - 1)) / cutChi ε g lam r ^ 4 * signedCumulant (cutLaw ε g lam r 0) z)
    rw [he]
    have hscale : A ^ 4 * r ^ (6 + ε) * r ^ ε = cutChi ε g lam r ^ 4 := by
      dsimp [A, scaledChi]
      rw [mul_pow, ← Real.rpow_natCast (r ^ (-alphaExp ε)), ← Real.rpow_mul hr.le]
      have hpow : r ^ (-alphaExp ε * (4 : ℝ)) * r ^ (6 + ε) * r ^ ε = 1 := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]
        have h : -alphaExp ε * (4 : ℝ) + (6 + ε) + ε = 0 := by unfold alphaExp; ring
        rw [h, Real.rpow_zero]
      norm_num only [Nat.cast_ofNat]
      calc _ = (r ^ (-alphaExp ε * (4 : ℝ)) * r ^ (6 + ε) * r ^ ε) * cutChi ε g lam r ^ 4 := by ring
        _ = _ := by rw [hpow, one_mul]
    field_simp [hs.chi_pos.ne']
    linear_combination -1 * hscale * signedCumulant (cutLaw ε g lam r 0) z
  have hsum : (∑ z : Fin 4 → Q, signedCumulant (cutLaw ε g lam r 0) (fun i => (z i : Site))) = A ^ 4 * r ^ (6 + ε) * ∑ z : Fin 4 → Q, shapeWeight ε g lam r (fun i => (z i : Site)) := by
    simp only [he, mul_sum]
  have hcard := inner_card_lower hR4
  have hratio : r / R = a⁻¹ := by rw [hR]; field_simp
  have hpower : (r / R) ^ (6 + ε) ≥ (a ^ 7)⁻¹ := by
    rw [hratio, Real.inv_rpow ha0.le, ← Real.rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha0 _) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hp.2.1]))
  have hnorm : norm4 ε R = R ^ (-(2 * (3 + alphaExp ε))) := by
    rw [norm4, ← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
    congr 1
    push_cast
    ring
  rw [blockQuartic_eq_sum hexp, hsum, hnorm]
  calc _ ≤ (3 * c ^ 4 / 64) * (r / R) ^ (6 + ε) * G := by
          rw [div_eq_mul_inv (3 * c ^ 4) (64 * a ^ 7)]
          calc _ = (3 * c ^ 4 / 64) * (a ^ 7)⁻¹ * G := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by positivity)) hg.le
    _ = R ^ (-(2 * (3 + alphaExp ε))) * (c ^ 4 * r ^ (6 + ε)) * (3 * G * (R / 4) ^ 3) := by
      rw [Real.div_rpow hr.le hRp.le, Real.rpow_neg hRp.le, ← Real.rpow_natCast (R / 4), Real.div_rpow hRp.le (by norm_num)]
      have he : 2 * (3 + alphaExp ε) = (6 + ε) + 3 := by unfold alphaExp; ring
      rw [he, Real.rpow_add hRp (y := 6 + ε) (z := 3), show R ^ (3 : ℝ) = R ^ (3 : ℕ) from Real.rpow_natCast R 3]
      norm_num only [Nat.cast_ofNat, Real.rpow_natCast]
      field_simp
      norm_num
    _ ≤ R ^ (-(2 * (3 + alphaExp ε))) * (A ^ 4 * r ^ (6 + ε)) * (3 * G * (supBall (R / 4)).card) := by gcongr
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

end Phi44Eps.Proofs.TheoremB
