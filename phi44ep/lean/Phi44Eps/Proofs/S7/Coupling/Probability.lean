module

public import Phi44Eps.Proofs.S7.Coupling.Kernel
import Phi44Eps.Proofs.S7.Coupling.Convolution

/-!
# The heat pairing of the three-fold profile

Paper lines 2044–2048. Apply the second-moment bound to one site and use
independence and the triangle inequality for the three sites.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.Coupling

/-- A finite nonnegative series bound in `ENNReal` also bounds the real sum. -/
theorem sum_ofReal_le {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑' x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal B) :
    Summable f ∧ (∑' x, f x) ≤ B := by
  have hs : Summable f := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).congr
    fun x => ENNReal.toReal_ofReal (hf x)
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs, ENNReal.ofReal_le_ofReal_iff hB] at h
  exact ⟨hs, h⟩

private theorem profile_moment {ε : ℝ} {g : ℝ≥0∞} {lam R W : ℝ}
    (h : ShapeSeriesConverge ε g lam R) (hW : 0 ≤ W)
    (hm : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε g lam R ≤ ENNReal.ofReal W) :
    Summable (fun x => profileWeight ε g lam R x * ‖scaledSite R x‖ ^ 2) ∧
      (∑' x, profileWeight ε g lam R x * ‖scaledSite R x‖ ^ 2) ≤ W := by
  rw [lintegral_runningProfile] at hm
  simp_rw [← ENNReal.ofReal_mul (h.profile.1 _)] at hm
  exact sum_ofReal_le (fun x => mul_nonneg (h.profile.1 x) (sq_nonneg _)) hW hm

private theorem large_ball_mass {q : Site → ℝ} (hq : HasSum q 1) (hq0 : ∀ x, 0 ≤ q x)
    {R W : ℝ} (hW : 1 ≤ W)
    (hs : Summable (fun x => q x * ‖scaledSite R x‖ ^ 2))
    (hm : (∑' x, q x * ‖scaledSite R x‖ ^ 2) ≤ W) :
    let q' := fun x => if ‖scaledSite R x‖ ≤ 2 * W then q x else 0
    Summable q' ∧ 1 / 2 ≤ ∑' x, q' x := by
  let q' := fun x => if ‖scaledSite R x‖ ≤ 2 * W then q x else 0
  have hW0 := zero_lt_one.trans_le hW
  have hW2 : 0 < 2 * W := by positivity
  have hq' := hq.summable.of_nonneg_of_le (g := q')
    (fun x => by dsimp only [q']; split_ifs; exacts [hq0 x, le_rfl])
    (fun x => by dsimp only [q']; split_ifs; exacts [le_rfl, hq0 x])
  have hle (x : Site) : q x ≤ q' x + (q x * ‖scaledSite R x‖ ^ 2) / (2 * W) := by
    dsimp only [q']
    split_ifs with hx
    · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hq0 _) (sq_nonneg _)) hW2.le)
    · rw [zero_add, le_div_iff₀ hW2]
      apply mul_le_mul_of_nonneg_left _ (hq0 x)
      calc
        2 * W ≤ (2 * W) ^ 2 := by nlinarith only [hW, mul_nonneg hW0.le (sub_nonneg.mpr hW)]
        _ ≤ ‖scaledSite R x‖ ^ 2 := pow_le_pow_left₀ hW2.le (le_of_not_ge hx) 2
  have ha := hq.summable.tsum_le_tsum hle (hq'.add (hs.div_const (2 * W)))
  rw [hq.tsum_eq, hq'.tsum_add (hs.div_const (2 * W)), tsum_div_const] at ha
  have hb : (∑' x, q x * ‖scaledSite R x‖ ^ 2) / (2 * W) ≤ 1 / 2 := by
    rw [div_le_iff₀ hW2]
    linarith only [hm]
  exact ⟨hq', by linarith only [ha, hb]⟩

private theorem triple_lower_pointwise {q : Site → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    {R W c : ℝ} (hR : 0 < R)
    (hlo : ∀ x, ‖scaledSite R x‖ ≤ 6 * W → c ≤ scaledKernel R x)
    (p : Site × Site × Site) :
    let q' := fun x => if ‖scaledSite R x‖ ≤ 2 * W then q x else 0
    c * tripleWeight q' p ≤ scaledKernel R (p.1 + p.2.1 + p.2.2) * tripleWeight q p := by
  let q' := fun x => if ‖scaledSite R x‖ ≤ 2 * W then q x else 0
  change c * tripleWeight q' p ≤ scaledKernel R (p.1 + p.2.1 + p.2.2) * tripleWeight q p
  have hw : 0 ≤ tripleWeight q p := mul_nonneg (hq0 _) (mul_nonneg (hq0 _) (hq0 _))
  have hff : 0 ≤ scaledKernel R (p.1 + p.2.1 + p.2.2) * tripleWeight q p :=
    mul_nonneg (scaledKernel_nonneg hR.le _) hw
  by_cases h₁ : ‖scaledSite R p.1‖ ≤ 2 * W
  · by_cases h₂ : ‖scaledSite R p.2.1‖ ≤ 2 * W
    · by_cases h₃ : ‖scaledSite R p.2.2‖ ≤ 2 * W
      · have hb : ‖scaledSite R (p.1 + p.2.1 + p.2.2)‖ ≤ 6 * W := by
          simp only [scaledSite_add_eq]
          calc
            _ ≤ (‖scaledSite R p.1‖ + ‖scaledSite R p.2.1‖) + ‖scaledSite R p.2.2‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ _ := by linarith only [h₁, h₂, h₃]
        change c * (q' p.1 * (q' p.2.1 * q' p.2.2)) ≤ scaledKernel R (p.1 + p.2.1 + p.2.2) * tripleWeight q p
        simp only [q', ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃]
        exact mul_le_mul_of_nonneg_right (hlo _ hb) hw
      · rw [show tripleWeight q' p = 0 by simp [tripleWeight, q', h₃], mul_zero]
        exact hff
    · rw [show tripleWeight q' p = 0 by simp [tripleWeight, q', h₂], mul_zero]
      exact hff
  · rw [show tripleWeight q' p = 0 by simp [tripleWeight, q', h₁], mul_zero]
    exact hff

private theorem triple_pairing_bounds {q : Site → ℝ} (hq : HasSum q 1) (hq0 : ∀ x, 0 ≤ q x)
    {R W c D : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hlo : ∀ x, ‖scaledSite R x‖ ≤ 6 * W → c ≤ scaledKernel R x)
    (hhi : ∀ x, |scaledKernel R x| ≤ D)
    (hs : Summable (fun x => if ‖scaledSite R x‖ ≤ 2 * W then q x else 0))
    (hm : 1 / 2 ≤ ∑' x, if ‖scaledSite R x‖ ≤ 2 * W then q x else 0) :
    let a := ∑' p : Site × Site × Site, scaledKernel R (p.1 + p.2.1 + p.2.2) * tripleWeight q p
    c / 8 ≤ a ∧ a ≤ D := by
  let q' := fun x => if ‖scaledSite R x‖ ≤ 2 * W then q x else 0
  let f (p : Site × Site × Site) := scaledKernel R (p.1 + p.2.1 + p.2.2) * tripleWeight q p
  have hq' : Summable q' := hs
  have hmass : 1 / 2 ≤ ∑' x, q' x := hm
  have hw (p : Site × Site × Site) : 0 ≤ tripleWeight q p :=
    mul_nonneg (hq0 _) (mul_nonneg (hq0 _) (hq0 _))
  have hf : Summable f := summable_triple_test hq hq0 hhi
  have h' : HasSum (tripleWeight q') ((∑' x, q' x) * ((∑' x, q' x) * (∑' x, q' x))) :=
    hasSum_mul_pair hq'.hasSum (hasSum_mul_pair hq'.hasSum hq'.hasSum)
  have hlo' (p : Site × Site × Site) : c * tripleWeight q' p ≤ f p :=
    triple_lower_pointwise hq0 hR hlo p
  have hlow := (h'.mul_left c).summable.tsum_le_tsum hlo' hf
  rw [(h'.mul_left c).tsum_eq] at hlow
  have hup := hf.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hhi _)) (hw p)) ((tripleWeight_hasSum hq).mul_left D).summable
  rw [((tripleWeight_hasSum hq).mul_left D).tsum_eq, mul_one] at hup
  change c / 8 ≤ (∑' p, f p) ∧ (∑' p, f p) ≤ D
  refine ⟨?_, hup⟩
  have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hmass 3
  calc
    c / 8 = c * (1 / 2 : ℝ) ^ 3 := by ring
    _ ≤ c * (∑' x, q' x) ^ 3 := mul_le_mul_of_nonneg_left hcube hc.le
    _ ≤ _ := by simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hlow

/-- Lower and upper bounds on the heat pairing that multiplies the beta coefficient. -/
theorem heat_pairing_bounds {ε : ℝ} {g : ℝ≥0∞} {lam R W c D : ℝ}
    (h : ShapeSeriesConverge ε g lam R) (hR : 0 < R) (hW : 1 ≤ W)
    (hc : 0 < c) (hlo : ∀ x, ‖scaledSite R x‖ ≤ 6 * W → c ≤ scaledKernel R x)
    (hhi : ∀ x, |scaledKernel R x| ≤ D)
    (hm : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε g lam R ≤ ENNReal.ofReal W) :
    let q := profileWeight ε g lam R
    let a := ∑' x, scaledKernel R x * siteConv (siteConv q q) q x
    c / 8 ≤ a ∧ a ≤ D := by
  let q := profileWeight ε g lam R
  change c / 8 ≤ (∑' x, scaledKernel R x * siteConv (siteConv q q) q x) ∧ _
  rw [tsum_triple_test h.profile.2 h.profile.1 hhi]
  obtain ⟨hs, hmoment⟩ := profile_moment h (zero_le_one.trans hW) hm
  obtain ⟨hq', hmass⟩ := large_ball_mass h.profile.2 h.profile.1 hW hs hmoment
  exact triple_pairing_bounds h.profile.2 h.profile.1 hR hc hlo hhi hq' hmass

end Phi44Eps.Proofs.Coupling
