module

public import Phi44Eps.Statements.S17.FastPart
import Phi44Eps.Proofs.S17.Sites.FarGradient
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S17.Shell.Interpolation
import Phi44Eps.Proofs.S16.Size.Main
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.FirstMoment.Main
import Phi44Eps.Proofs.S16.SmoothGradient.Main
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Far sites

Equation (e.junc.faraway), paper lines 7286–7292. Hölder's inequality and
(e.junc.far) bound the contribution of each distant shell. Its polynomial
weight is absorbed into exponential decay before summing the shells.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

private theorem farHolderSites {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {v f : Ω → ℝ} (hv : Measurable v) (hf : Measurable f) (hv0 : ∀ q, 0 ≤ v q) (hf0 : ∀ q, 0 ≤ f q) :
    ∫⁻ q, ENNReal.ofReal (v q * f q ^ 2) ∂μ ≤ eLpNorm v 4 μ * eLpNorm f (8 / 3) μ ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 4) (q := 4 / 3)
    (by norm_num [Real.holderConjugate_iff]) (f := fun q => ENNReal.ofReal (v q))
    (g := fun q => ENNReal.ofReal (f q) ^ 2) hv.ennreal_ofReal.aemeasurable (hf.ennreal_ofReal.pow_const _).aemeasurable
  have he (q : Ω) : ‖f q‖ₑ = ENNReal.ofReal (f q) := by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf0 q)]
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat, ← ENNReal.rpow_natCast_mul] at h
  norm_num only [Nat.cast_ofNat, show ((2 : ℝ) * (4 / 3)) = 8 / 3 by norm_num, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num] at h
  simp_rw [ENNReal.ofReal_mul (hv0 _), ENNReal.ofReal_pow (hf0 _)]
  rw [fourthNormSites hv.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num)) hf.aestronglyMeasurable]
  simp_rw [he]
  rw [show (8 / 3 : ℝ≥0∞).toReal = (8 / 3 : ℝ) by simp, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num only [Nat.cast_ofNat, show (1 / (8 / 3) * 2 : ℝ) = 1 / (4 / 3) by norm_num]
  simpa only [ENNReal.ofReal_pow (hv0 _)] using h

private theorem farSiteShell {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R) (x x₀ : TorusSite N) :
    ∃ m : ℕ, x ∈ shell R x₀ m := by
  classical
  have hex : ∃ m : ℕ, torusNorm (x - x₀) ≤ (2 : ℝ) ^ m * R := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (torusNorm (x - x₀) / R) (show (1 : ℝ) < 2 by norm_num)
    exact ⟨m, ((div_lt_iff₀ hR).1 hm).le⟩
  let m := Nat.find hex
  refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.find_spec hex, ?_⟩⟩
  intro hm
  have hm' : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm) (by norm_num)
  have hn := lt_of_not_ge (Nat.find_min hex hm')
  have he : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
  rw [he, mul_assoc]
  linarith only [hn]

private theorem shellSumDominatesSites {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R)
    (x₀ : TorusSite N) (l : ℝ) (w : TorusSite N → ℝ≥0∞) :
    (∑ x, if l * R < torusNorm (x - x₀) then w x else 0) ≤
      ∑' m : ℕ, if l < (2 : ℝ) ^ m then ∑ x ∈ shell R x₀ m, w x else 0 := by
  classical
  let a : TorusSite N → ℕ → ℝ≥0∞ := fun x m => if l < (2 : ℝ) ^ m ∧ x ∈ shell R x₀ m then w x else 0
  calc
    _ ≤ ∑ x, ∑' m, a x m := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with hx
      · obtain ⟨m, hm⟩ := farSiteShell hR x x₀
        have hl : l < (2 : ℝ) ^ m := by
          by_contra! hh
          exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hh hR.le)) (hx.trans_le (Finset.mem_filter.1 hm).2.1)
        exact (show w x = a x m by simp [a, hl, hm]).le.trans (ENNReal.le_tsum m)
      · exact zero_le
    _ = ∑' x, ∑' m, a x m := by rw [tsum_fintype]
    _ = ∑' m, ∑' x, a x m := ENNReal.tsum_comm
    _ = ∑' m, ∑ x, a x m := by simp only [tsum_fintype]
    _ = _ := by
      apply tsum_congr
      intro m
      by_cases hl : l < (2 : ℝ) ^ m
      · simp only [a, hl, true_and, ite_true, ← Finset.sum_filter]
        congr 1
        ext x
        simp
      · simp [a, hl]

private theorem scalarTailSites {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∀ᶠ C₁ : ℝ in atTop, ∀ {Λ q : ℝ}, 1 ≤ Λ → 1 ≤ q → ∀ m : ℕ,
      C₁ * (Λ + Real.log q) < (2 : ℝ) ^ m →
      A * Λ * (2 : ℝ) ^ (12 * m) * Real.exp (-(a * (2 : ℝ) ^ m)) * q ^ 2 ≤
        Real.exp (-2 * Λ) * q⁻¹ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 14 (half_pos ha)).bound (show 0 < (2 * A)⁻¹ by positivity)
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (max 1 (max u₀ (6 / a)))] with C₁ hC₁ Λ q hΛ hq m hm
  let u := (2 : ℝ) ^ m
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hC : 1 ≤ C₁ := (le_max_left _ _).trans hC₁
  have hCu : u₀ ≤ C₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hC₁)
  have hCa : 6 / a ≤ C₁ := (le_max_right _ _).trans ((le_max_right _ _).trans hC₁)
  have hlog := Real.log_nonneg hq
  have hcut : C₁ ≤ C₁ * (Λ + Real.log q) := le_mul_of_one_le_right (zero_le_one.trans hC) (by linarith)
  have hΛu : Λ ≤ u := (le_mul_of_one_le_left (by positivity : 0 ≤ Λ + Real.log q) hC).trans' (le_add_of_nonneg_right hlog) |>.trans hm.le
  have hp := hu₀ u (hCu.trans (hcut.trans hm.le))
  rw [Real.norm_of_nonneg (pow_nonneg hu0.le _), Real.norm_of_nonneg (Real.exp_pos _).le] at hp
  have hp' : 2 * A * u ^ 14 ≤ Real.exp (a / 2 * u) := by
    have := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * A by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  have hdecay : 2 * Λ + 3 * Real.log q ≤ a / 2 * u := by
    have hc : 3 ≤ a / 2 * C₁ := by
      rw [div_le_iff₀ ha] at hCa
      linarith
    calc
      _ ≤ 3 * (Λ + Real.log q) := by linarith
      _ ≤ (a / 2 * C₁) * (Λ + Real.log q) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm.le (by positivity)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hdecay' : Real.exp (-(a / 2 * u)) ≤ Real.exp (-2 * Λ) * (q ^ 3)⁻¹ := by
    refine (Real.exp_le_exp.2 (neg_le_neg hdecay)).trans_eq ?_
    rw [neg_add, Real.exp_add, Real.exp_neg (3 * Real.log q)]
    rw [show (3 : ℝ) * Real.log q = (↑(3 : ℕ) : ℝ) * Real.log q by norm_num, Real.exp_nat_mul, Real.exp_log hq0]
    congr 2
    ring
  have hp'' : A * Λ * u ^ 12 * Real.exp (-(a * u)) ≤ Real.exp (-(a / 2 * u)) / (2 * u) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * u)).2
    calc
      _ ≤ (A * u * u ^ 12 * Real.exp (-(a * u))) * (2 * u) := by gcongr
      _ = (2 * A * u ^ 14) * Real.exp (-(a * u)) := by ring
      _ ≤ Real.exp (a / 2 * u) * Real.exp (-(a * u)) := mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  rw [mul_comm 12 m, pow_mul]
  change A * Λ * u ^ 12 * Real.exp (-(a * u)) * q ^ 2 ≤ _
  calc
    _ ≤ (Real.exp (-(a / 2 * u)) / (2 * u)) * q ^ 2 := mul_le_mul_of_nonneg_right hp'' (sq_nonneg _)
    _ ≤ (Real.exp (-2 * Λ) * (q ^ 3)⁻¹ / (2 * u)) * q ^ 2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdecay' (by positivity)) (sq_nonneg _)
    _ = _ := by rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow]; change _ = _ * (2⁻¹ * u⁻¹); field_simp

private theorem shellSizeSites {M : ObsModel} (ha : M.IsAdmissible) {R s Λ B : ℝ}
    (hs : 0 < s) (hsR : s ≤ R) (hΛ : 1 ≤ Λ) (hB : 0 < B) (h : M.Fld) (x₀ : TorusSite M.N)
    (hb : M.size R x₀ h ≤ Λ) (x : TorusSite M.N) (m : ℕ) (hx : x ∈ shell R x₀ m)
    (hm : Integrable (fun k => M.size s x k ^ 4) (M.obsLaw s (.ofReal R) h) ∧
      ∫ k, M.size s x k ^ 4 ∂M.obsLaw s (.ofReal R) h ≤
        B * (1 + (s / R) ^ ((3 - M.α) / 2) * M.size R x h) ^ 4) :
    ENNReal.ofReal ((1 + torusNorm (x - x₀) / R) ^ 8) * eLpNorm (M.size s x) 4 (M.obsLaw s (.ofReal R) h) ≤
      ENNReal.ofReal (256 * (Real.exp 1 + 2) * max 1 B * Λ * (2 : ℝ) ^ (9 * m)) := by
  let u := (2 : ℝ) ^ m
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hR := hs.trans_le hsR
  let d := torusNorm (x - x₀) / R
  have hd : 0 ≤ d := div_nonneg (norm_nonneg _) hR.le
  have hdu : d ≤ u := (div_le_iff₀ hR).2 (Finset.mem_filter.1 hx).2.1
  have hpow : (s / R) ^ ((3 - M.α) / 2) ≤ 1 := Real.rpow_le_one (div_nonneg hs.le hR.le)
    ((div_le_one hR).2 hsR) (by unfold ObsModel.α alphaExp; linarith [ha.ε_le])
  have hlog : Real.log (Real.exp 1 + d) ≤ Real.exp 1 + u := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.exp 1 + d by positivity)
    linarith
  have hsqrt : √(Real.log (Real.exp 1 + d)) ≤ (Real.exp 1 + 1) * u := by
    have h1 : 1 ≤ Real.exp 1 + u := by linarith [Real.exp_pos 1]
    have hp : Real.exp 1 + u ≤ (Real.exp 1 + u) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ Real.exp 1 + u by positivity)]
    refine (Real.sqrt_le_iff.2 ⟨by positivity, hlog.trans hp⟩).trans ?_
    have := mul_le_mul_of_nonneg_left hu (Real.exp_pos 1).le
    linarith
  have hshift := (obsSizeShift M.N M.ε R h x x₀ hR).1
  have hsize0 : 0 ≤ M.size R x h := zero_le_one.trans (one_le_obsSize hR.le x h)
  have hbase0 : 0 ≤ M.size R x₀ h := zero_le_one.trans (one_le_obsSize hR.le x₀ h)
  have hsize : M.size R x h ≤ (Real.exp 1 + 1) * u * Λ :=
    hshift.trans (mul_le_mul hsqrt hb hbase0 (by positivity))
  let W := (Real.exp 1 + 2) * u * Λ
  have hW0 : 0 ≤ W := by positivity
  have hterm : 1 + (s / R) ^ ((3 - M.α) / 2) * M.size R x h ≤ W := by
    have h1 := (mul_le_mul_of_nonneg_right hpow hsize0).trans (by simpa only [one_mul] using hsize)
    have h2 : 1 ≤ u * Λ := one_le_mul_of_one_le_of_one_le hu hΛ
    dsimp [W]
    linarith
  have hnorm : eLpNorm (M.size s x) 4 (M.obsLaw s (.ofReal R) h) ≤ ENNReal.ofReal (max 1 B * W) := by
    have h0 (k : M.Fld) : 0 ≤ M.size s x k := zero_le_one.trans (one_le_obsSize hs.le x k)
    rw [fourthNormSites (sizeMeasurableSites M s x).aestronglyMeasurable, ← ofReal_integral_eq_lintegral_ofReal hm.1 (ae_of_all _ fun k => pow_nonneg (h0 k) _)]
    have hp : ∫ k, M.size s x k ^ 4 ∂M.obsLaw s (.ofReal R) h ≤ (max 1 B * W) ^ 4 := by
      refine hm.2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hterm 4) hB.le).trans ?_)
      rw [show (max 1 B * W) ^ 4 = (max 1 B) ^ 4 * W ^ 4 from mul_pow _ _ _]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (show (4 : ℕ) ≠ 0 by decide))) (pow_nonneg hW0 _)
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hp) (by norm_num : 0 ≤ (1 / 4 : ℝ))).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity : 0 ≤ max 1 B * W), ← ENNReal.rpow_natCast_mul]
    norm_num
  have hp : (1 + d) ^ 8 ≤ (2 * u) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) hnorm).trans_eq ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg (by positivity : 0 ≤ 2 * u) _)]
  congr 1
  rw [mul_comm 9 m, pow_mul]
  change (2 * u) ^ 8 * (max 1 B * ((Real.exp 1 + 2) * u * Λ)) = 256 * (Real.exp 1 + 2) * max 1 B * Λ * u ^ 9
  ring

private theorem farWeightedSites {M : ObsModel} (ha : M.IsAdmissible) {R s Λ C₁ c B C : ℝ}
    (hs : 0 < s) (hsR : s ≤ R) (hΛ : 1 ≤ Λ) (hB : 0 < B) (h : M.Fld)
    (x₀ : TorusSite M.N) (hb : M.size R x₀ h ≤ Λ) (b : M.Fld)
    (hm : ∀ x, Integrable (fun k => M.size s x k ^ 4) (M.obsLaw s (.ofReal R) h) ∧
      ∫ k, M.size s x k ^ 4 ∂M.obsLaw s (.ofReal R) h ≤
        B * (1 + (s / R) ^ ((3 - M.α) / 2) * M.size R x h) ^ 4)
    {f g : M.Fld → M.Fld} (hf : Measurable f) (hf0 : ∀ q, 0 ≤ f q)
    (hfg : ∀ᵐ q ∂M.obsLaw s (.ofReal R) h, ∀ x, |g q x| ≤ f q x)
    (hsh : ∀ m : ℕ, ∑ x ∈ shell R x₀ m, eLpNorm (fun q => f q x) (8 / 3) (M.obsLaw s (.ofReal R) h) ^ 2 ≤
      ENNReal.ofReal (C * 2 ^ (3 * m) * Real.exp (-(c / 8 * 2 ^ m / 6)) * (R / s) ^ 2 * R ^ (2 * M.α) * starNormSq (c / 8) R x₀ b))
    (hscalar : ∀ m : ℕ, cutRadius C₁ Λ R s < (2 : ℝ) ^ m →
      (256 * (Real.exp 1 + 2) * max 1 B * C) * Λ * (2 : ℝ) ^ (12 * m) * Real.exp (-(c / 48 * (2 : ℝ) ^ m)) * (R / s) ^ 2 ≤
        Real.exp (-2 * Λ) * (R / s)⁻¹ * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)) :
    M.weightedSqOn {x | cutRadius C₁ Λ R s * R < torusNorm (x - x₀)} R h x₀ s g ≤
      ENNReal.ofReal (Real.exp (-2 * Λ) * (s / R) * R ^ (2 * M.α) * starNormSq (c / 8) R x₀ b) := by
  classical
  let μ := M.obsLaw s (.ofReal R) h
  let l := cutRadius C₁ Λ R s
  let w : TorusSite M.N → ℝ := fun x => (1 + torusNorm (x - x₀) / R) ^ 8
  let V : TorusSite M.N → ℝ≥0∞ := fun x => ENNReal.ofReal (w x) * eLpNorm (M.size s x) 4 μ * eLpNorm (fun q => f q x) (8 / 3) μ ^ 2
  let Z := R ^ (2 * M.α) * starNormSq (c / 8) R x₀ b
  have hR := hs.trans_le hsR
  have hw (x : TorusSite M.N) : 0 ≤ w x := by dsimp [w]; positivity
  have hz : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg hR.le _) (Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hv (x : TorusSite M.N) (q : M.Fld) : 0 ≤ M.size s x q := zero_le_one.trans (one_le_obsSize hs.le x q)
  have hdom : M.weightedSqOn {x | l * R < torusNorm (x - x₀)} R h x₀ s g ≤ ∑ x, if l * R < torusNorm (x - x₀) then V x else 0 := by
    unfold ObsModel.weightedSqOn ObsModel.weightedSq
    have hpt : ∀ᵐ q ∂μ, ENNReal.ofReal (∑ x, w x * M.size s x q * (if l * R < torusNorm (x - x₀) then g q x else 0) ^ 2) ≤
      ∑ x, if l * R < torusNorm (x - x₀) then ENNReal.ofReal (w x * M.size s x q * f q x ^ 2) else 0 := by
      filter_upwards [hfg] with q hq
      rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (mul_nonneg (hw x) (hv x q)) (sq_nonneg _))]
      refine sum_le_sum fun x _ => ?_
      split_ifs with hx
      · apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw x) (hv x q))
        rw [← sq_abs (g q x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hq x) 2
      · simp
    refine (lintegral_mono_ae hpt).trans ?_
    have hm' (x : TorusSite M.N) : Measurable (fun q => if l * R < torusNorm (x - x₀) then ENNReal.ofReal (w x * M.size s x q * f q x ^ 2) else 0) := by
      split_ifs
      · exact (((sizeMeasurableSites M s x).const_mul (w x)).mul (((measurable_pi_apply x).comp hf).pow_const 2)).ennreal_ofReal
      · exact measurable_const
    rw [lintegral_finsetSum _ fun x _ => hm' x]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : l * R < torusNorm (x - x₀)
    · simp only [hx, ite_true, mul_assoc, ENNReal.ofReal_mul (hw x)]
      have hfm : Measurable (fun q => f q x) := (measurable_pi_apply x).comp hf
      have hvm : Measurable (fun q => ENNReal.ofReal (M.size s x q * f q x ^ 2)) := ((sizeMeasurableSites M s x).mul (hfm.pow_const 2)).ennreal_ofReal
      rw [lintegral_const_mul _ hvm]
      dsimp [V]
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (farHolderSites μ (sizeMeasurableSites M s x) hfm (hv x) (fun q => hf0 q x))
    · simp [hx]
  refine hdom.trans ((shellSumDominatesSites hR x₀ l V).trans ?_)
  have hterm (m : ℕ) : (if l < (2 : ℝ) ^ m then ∑ x ∈ shell R x₀ m, V x else 0) ≤
      ENNReal.ofReal (Real.exp (-2 * Λ) * (s / R) * Z) * ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m) := by
    by_cases hl : l < (2 : ℝ) ^ m
    · simp only [hl, ite_true]
      let D := 256 * (Real.exp 1 + 2) * max 1 B * Λ * (2 : ℝ) ^ (9 * m)
      have hD : 0 ≤ D := by positivity
      calc
        _ ≤ ∑ x ∈ shell R x₀ m, ENNReal.ofReal D * eLpNorm (fun q => f q x) (8 / 3) μ ^ 2 :=
          sum_le_sum fun x hx => mul_le_mul' (shellSizeSites ha hs hsR hΛ hB h x₀ hb x m hx (hm x)) le_rfl
        _ = ENNReal.ofReal D * ∑ x ∈ shell R x₀ m, eLpNorm (fun q => f q x) (8 / 3) μ ^ 2 := by rw [mul_sum]
        _ ≤ ENNReal.ofReal D * ENNReal.ofReal (C * 2 ^ (3 * m) * Real.exp (-(c / 8 * 2 ^ m / 6)) * (R / s) ^ 2 * R ^ (2 * M.α) * starNormSq (c / 8) R x₀ b) := mul_le_mul' le_rfl (hsh m)
        _ = ENNReal.ofReal (((256 * (Real.exp 1 + 2) * max 1 B * C) * Λ * (2 : ℝ) ^ (12 * m) * Real.exp (-(c / 48 * (2 : ℝ) ^ m)) * (R / s) ^ 2) * Z) := by
          rw [← ENNReal.ofReal_mul hD]
          congr 1
          dsimp [D, Z]
          rw [show -(c / 8 * (2 : ℝ) ^ m / 6) = -(c / 48 * (2 : ℝ) ^ m) by ring]
          rw [show 12 * m = 9 * m + 3 * m by omega, pow_add]
          ring
        _ ≤ _ := by
          refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hscalar m hl) hz)).trans_eq ?_
          rw [inv_div, show (Real.exp (-2 * Λ) * (s / R) * (1 / 2 * (1 / 2) ^ m) * Z) = (Real.exp (-2 * Λ) * (s / R) * Z) * (1 / 2 * (1 / 2) ^ m) by ring,
            ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
          rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
          simp only [one_div]
    · simp [hl]
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [ENNReal.tsum_mul_left]
  have hsum : ∑' m : ℕ, (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m = 1 := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [hsum, mul_one]
  congr 1
  dsimp [Z]
  ring

/-- The contribution of the far sites, (e.junc.faraway), line 7291. -/
public theorem farSites : FarSites.Stmt := by
  intro K
  filter_upwards [gradientFirstMoment K, smoothGradientBound.1 K, obsNaturalSizeLinearBounds K,
    obsNaturalSizeMoments K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with c
    ⟨D, hD, gd, hgd, Hd⟩ ⟨L, hL, gl, hgl, Hl⟩ ⟨Bl, hBl, gb, hgb, Hb⟩ ⟨Bm, hBm, gm, hgm, Hm⟩ hc
  obtain ⟨C, hC, HC⟩ := shellInterpolation c (2 * D + 2 * √L * Bl 4) hc.1
  have hscalar := scalarTailSites (A := 256 * (Real.exp 1 + 2) * max 1 (Bm 4) * C) (a := c / 48) (by positivity) (by linarith [hc.1])
  filter_upwards [hscalar] with C₁ hscalar
  obtain ⟨rd, Hd⟩ := eventually_atTop.1 Hd
  obtain ⟨rl, Hl⟩ := eventually_atTop.1 Hl
  obtain ⟨rb, Hb⟩ := eventually_atTop.1 Hb
  obtain ⟨rm, Hm⟩ := eventually_atTop.1 Hm
  let r₀ := max 1 (max rd (max rl (max rb rm)))
  let g₀ := min gd (min gl (min gb gm))
  have hg₀ : 0 < g₀ := lt_min hgd (lt_min hgl (lt_min hgb hgm))
  refine ⟨r₀, ?_⟩
  have hsmall := forJunctionConstants_small hg₀
  unfold ForJunctionConstants at hsmall
  filter_upwards [hsmall] with k hk
  filter_upwards [hk, eventually_ge_atTop (1 : ℝ)] with Λ hsmall hΛ Rstar hRs
  have hR1 : 1 ≤ Rstar := (le_max_left _ _).trans hRs
  have hr : max rd (max rl (max rb rm)) ≤ Rstar := (le_max_right _ _).trans hRs
  obtain ⟨ed, hed, Hd⟩ := Hd Rstar ((le_max_left _ _).trans hr)
  obtain ⟨el, hel, Hl⟩ := Hl Rstar ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
  obtain ⟨eb, heb, Hb⟩ := Hb Rstar ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr)))
  obtain ⟨em, hem, Hm⟩ := Hm Rstar ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr)))
  let e := min (1 / 5) (min ed (min el (min eb em)))
  refine ⟨e, lt_min (by norm_num) (lt_min hed (lt_min hel (lt_min heb hem))), ?_⟩
  intro M Rmax hM R s κ h b x₀ hs hsR hR hbase hκ hκθ hb
  have ha := hM.isAdmissible (min_le_left _ _) (zero_lt_one.trans_le hR1)
  have hgb' : (JunctionConstants.gbar ⟨k, Λ, M.s₀⟩) ≤ g₀ := hsmall.exists.choose_spec.1.2
  have hd := Hd M _ Rmax (hgb'.trans (min_le_left _ _)) {hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans (min_le_left _ _))}
  have hl := Hl M _ Rmax (hgb'.trans ((min_le_right _ _).trans (min_le_left _ _))) {hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))}
  have hb' := Hb M _ Rmax (hgb'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) {hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))}
  have hm := Hm M _ Rmax (hgb'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) {hM with ε_le := hM.ε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))}
  have hMs : 1 ≤ M.s₀ := hR1.trans hM.Rstar_le
  have hs₀ : M.s₀ ≤ s := by linarith
  have hspos : 0 < s := ha.s₀_pos.trans_le hs₀
  have hRpos := hspos.trans_le hsR
  have hsizebase : M.IsSizedBase Rmax (.ofReal R) h :=
    ⟨⟨⟨⟨ENNReal.ofReal_pos.2 hRpos, fun ht => absurd ht ENNReal.ofReal_ne_top⟩,
      (ENNReal.ofReal_lt_ofReal_iff hRpos).2 (by linarith)⟩, ENNReal.ofReal_le_ofReal (hs.trans hsR)⟩,
      Or.inl (ENNReal.ofReal_le_ofReal hR)⟩
  have hmom (x : TorusSite M.N) : Integrable (fun k => M.size s x k ^ 4) (M.obsLaw s (.ofReal R) h) ∧
      ∫ k, M.size s x k ^ 4 ∂M.obsLaw s (.ofReal R) h ≤
        Bm 4 * (1 + (s / R) ^ ((3 - M.α) / 2) * M.size R x h) ^ 4 := by
    simpa only [ENNReal.toReal_ofReal hRpos.le, Real.rpow_ofNat] using hm (.ofReal R) h hsizebase s hs₀ (ENNReal.ofReal_le_ofReal hsR) (hsR.trans hR) x 4 (by norm_num)
  obtain ⟨ker, hker, hfirst⟩ := hd R s hs hsR hR
  obtain ⟨f, ker', hf, hf0, hk', hf1, hf4, hfg⟩ := farGradientMajorant ha (by linarith) hsR h κ hκ b hD hL (hBl 4) ker hker
    (fun F hF => ⟨(hfirst h κ hκ hκθ b hb F hF).1, (hfirst h κ hκ hκθ b hb F hF).2.1, (hfirst h κ hκ hκθ b hb F hF).2.2.1⟩)
    (fun q F hF => (hl s q (by linarith) (hsR.trans hR) F hF).2)
    (by simpa using ((hb' R h (hs.trans hsR) hR 4 (by norm_num)).1 b).2)
  let μ := M.obsLaw s (.ofReal R) h
  have instFarSitesProb : IsProbabilityMeasure μ := ObsLaws.isProbabilityMeasure_obsLaw ha.param.1 _ _ _
  have hsh := HC M.ε ⟨ha.ε_nonneg, ha.ε_le⟩ M.N M.Fld μ s R f ker' b (hMs.trans hs₀) hsR hf hf0 hb hk' hf1 hf4 x₀
  exact farWeightedSites ha hspos hsR hΛ (hBm 4) h x₀ hbase b hmom hf hf0 hfg hsh (hscalar hΛ ((one_le_div hspos).2 hsR))

end Phi44Eps.Proofs
