module

public import Phi44Eps.Defs.S16.Setting
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Size.Laws
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window

/-!
# The size of the mean of an observation

Paper `paper/phi44eps.tex`, proof of Lemma 16.2(i), lines 6103–6108: `|E_{R,h}[h_s]| ≤ (1 + D_{s,R}G_R)|h|`, "the last kernel has range `R` and mass `O((R/s)^α)`", and therefore
`ς_{s,x}(E_{R,h}[h_s]) - 1 ≤ C (s/R)^{(3-α)/2} ς_{R,x}(h)`. The point of view is changed from `x` to `z` with e.obs.size, and the weight `(log(e + |y-z|/R))^{1/2} ≤ 1 + |y-z|/R` is absorbed in the
exponential moment of the kernel.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.NaturalSize

/-! ### The size -/

section Size

variable {N : ℕ} [NeZero N] {ε s : ℝ}

omit [NeZero N] in
theorem weight_one_le (hs : 0 < s) (z : TorusSite N) : 1 ≤ √(Real.log (Real.exp 1 + torusNorm z / s)) := by
  have h1 : Real.exp 1 ≤ Real.exp 1 + torusNorm z / s := le_add_of_nonneg_right (div_nonneg (FiniteSet.torusNorm_nonneg z) hs.le)
  exact Real.one_le_sqrt.2 (by simpa using Real.log_le_log (Real.exp_pos 1) h1)

omit [NeZero N] in
private theorem weight_le (hs : 0 < s) (z : TorusSite N) : √(Real.log (Real.exp 1 + torusNorm z / s)) ≤ 1 + torusNorm z / s := by
  set a := torusNorm z / s with ha
  have ha0 : 0 ≤ a := div_nonneg (FiniteSet.torusNorm_nonneg z) hs.le
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : Real.exp 1 + a ≤ Real.exp 1 * (1 + a) := by nlinarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + a by positivity)
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

omit [NeZero N] in
/-- A pointwise bound gives a bound of the size. -/
theorem obsSize_le (hs : 0 < s) {x : TorusSite N} {h : TorusField N} {B : ℝ}
    (hB : ∀ z, s ^ ((3 + alphaExp ε) / 2) * |h z| ≤ B * √(Real.log (Real.exp 1 + torusNorm (z - x) / s))) : obsSize ε s x h ≤ 1 + B :=
  add_le_add le_rfl (ciSup_le fun z => (div_le_iff₀ (one_pos.trans_le (weight_one_le hs _))).2 (hB z))

/-- The size of a sum. -/
theorem obsSize_le_add (hs : 0 < s) (x : TorusSite N) (h m : TorusField N) : obsSize ε s x h ≤ obsSize ε s x m + (obsSize ε s x (h - m) - 1) := by
  have h1 : obsSize ε s x h ≤ 1 + ((obsSize ε s x m - 1) + (obsSize ε s x (h - m) - 1)) := by
    refine obsSize_le hs fun z => ?_
    have hw := one_pos.trans_le (weight_one_le hs (z - x))
    have h2 (f : TorusField N) : s ^ ((3 + alphaExp ε) / 2) * |f z| ≤ (obsSize ε s x f - 1) * √(Real.log (Real.exp 1 + torusNorm (z - x) / s)) := by
      rw [← div_le_iff₀ hw, obsSize, add_sub_cancel_left]
      exact le_ciSup (f := fun z : TorusSite N => s ^ ((3 + alphaExp ε) / 2) * |f z| / √(Real.log (Real.exp 1 + torusNorm (z - x) / s))) (Set.finite_range _).bddAbove z
    have h3 : |h z| ≤ |m z| + |(h - m) z| := by
      have := abs_add_le (m z) ((h - m) z)
      rwa [Pi.sub_apply, add_sub_cancel] at this
    calc _ ≤ s ^ ((3 + alphaExp ε) / 2) * (|m z| + |(h - m) z|) := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hs.le _)
      _ ≤ _ := by rw [mul_add, add_mul]; exact add_le_add (h2 m) (h2 _)
  linarith

end Size

/-! ### The mean -/

variable {M : ObsModel}

private theorem window_nonneg (hM : M.IsAdmissible) {s : ℝ} {R : ℝ≥0∞} (hs : 0 < s) (hsR : .ofReal s ≤ R) (x y : TorusSite M.N) : 0 ≤ M.window s R x y := by
  rcases hsR.lt_or_eq with h | h
  · exact ObsEnergy.torusWindowMatrix_nonneg hM.ε_nonneg (by linarith [hM.ε_le]) hs h x y
  · rw [← h, ObsModel.window, ObsLaws.window_self hs]
    exact le_rfl

/-- `|E_{R,h}[h_s]| ≤ (1 + D_{s,R}G_R)|h|` (line 6104). -/
theorem abs_obs_mean_le (hM : M.IsAdmissible) {R : ℝ≥0∞} {h : M.Fld} (hb : M.IsBase R h) {s : ℝ} (hs : 0 < s) (hsR : .ofReal s ≤ R) (z : TorusSite M.N) :
    |fieldMean (M.obsLaw s R h) z| ≤ |h z| + ((M.window s R * M.cov R) *ᵥ absField h) z := by
  rw [(obs_mean hM s R h).2, Pi.add_apply, ← Matrix.mulVec_mulVec]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)))
  rw [abs_mul, abs_of_nonneg (window_nonneg hM hs hsR z y)]
  exact mul_le_mul_of_nonneg_left (abs_mean_le hM hb y) (window_nonneg hM hs hsR z y)

/-- `∑ₓ e^{a|x|} D_{s,R}(x) ≤ C d_s` for `aR ≤ 1`: the bound for the mobility of the model with `s` in the place of `s₀`. -/
private theorem mass_window_le (hM : M.IsAdmissible) {s R a : ℝ} (hs : 1 ≤ s) (hsR : s ≤ R) (ha : 0 ≤ a) (haR : a * R ≤ 1) :
    MobilityBounds.mass a (M.window s (.ofReal R)) ≤ MobilityBounds.momentConst * M.d s := by
  let M' : ObsModel := { M with s₀ := s }
  have hM' : M'.IsAdmissible := ⟨hM.ε_nonneg, hM.ε_le, hM.param, by change 0 < s; linarith⟩
  have hθ : 0 < M.d s := ObsLaws.θ_pos hM'
  have h1 : MobilityBounds.mass a (M'.mobility (.ofReal R)) ≤ MobilityBounds.momentConst := MobilityBounds.mass_mobility_le hM' hs hsR ha haR
  have h2 : MobilityBounds.mass a (M'.mobility (.ofReal R)) = (M.d s)⁻¹ * MobilityBounds.mass a (M.window s (.ofReal R)) := by
    rw [MobilityBounds.mass, MobilityBounds.mass, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    change Real.exp (a * torusNorm x) * ((M.d s)⁻¹ * M.window s (.ofReal R) x 0) = _
    ring
  rw [h2, inv_mul_le_iff₀ hθ, mul_comm] at h1
  exact h1

/-- **The size of the mean** (line 6106). -/
theorem size_mean_le : ForObsSettings fun _ C M _ Rmax => ∀ (R : ℝ) (h : M.Fld), M.s₀ < R → R ≤ Rmax → ∀ s : ℝ, M.s₀ ≤ s → s ≤ R → ∀ x : TorusSite M.N,
    M.size s x (fieldMean (M.obsLaw s (.ofReal R) h)) ≤ 1 + C * ((s / R) ^ ((3 - M.α) / 2) * M.size R x h) := by
  obtain ⟨γ, hγ, _, _, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine MobilityBounds.forObsSettings_of obsMass obsMass fun c₁ G _ hc hc1 hG _ => ?_
  have hC0 := MobilityBounds.momentConst_pos
  set L : ℝ := (1 + c₁⁻¹) * (MobilityBounds.momentConst * γ⁻¹ * G) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨1 + L, by positivity, fun M _ Rmax hM hs2 _ hmass _ R h hsR0 hR s hs hsR x => ?_⟩
  have hs0 : 0 < s := by linarith
  have hR0 : 0 < R := by linarith
  have hRp : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR0
  have hb : M.IsBase (.ofReal R) h := ⟨⟨hRp, fun h => absurd h ENNReal.ofReal_ne_top⟩, (ENNReal.ofReal_lt_ofReal_iff hR0).2 hsR0⟩
  have hsR' : ENNReal.ofReal s ≤ .ofReal R := ENNReal.ofReal_le_ofReal hsR
  obtain ⟨-, g0, g1⟩ := hmass R hsR0.le hR
  set a := c₁ / R with ha
  have ha0 : 0 ≤ a := by positivity
  have haR : a * R ≤ 1 := by rw [ha, div_mul_cancel₀ _ hR0.ne']; linarith
  have cD := MobilityBounds.isConv_window M s (.ofReal R)
  have cG := MobilityBounds.isConv_cov M (.ofReal R)
  have cP := cD.mul cG
  set A : M.Mat := M.window s (.ofReal R) * M.cov (.ofReal R) with hA
  have hD0 (x y : TorusSite M.N) := window_nonneg hM hs0 hsR' x y
  have hG0 (x y : TorusSite M.N) := cov_nonneg hM hRp x y
  have hA0 (x y : TorusSite M.N) : 0 ≤ A x y := sum_nonneg fun z _ => mul_nonneg (hD0 x z) (hG0 z y)
  have hRs : 1 ≤ R / s := (one_le_div hs0).2 hsR
  have hα : 0 ≤ M.α := by unfold ObsModel.α alphaExp; linarith [hM.ε_nonneg]
  have hRα : 1 ≤ (R / s) ^ M.α := Real.one_le_rpow hRs hα
  -- the mass of `D_{s,R} G_R`
  have hd : M.d s ≤ γ⁻¹ * s ^ (-M.α) := by
    have h1 := (hΓ (1 - alphaExp M.ε / 2) ⟨by unfold alphaExp; linarith [hM.ε_le], by unfold alphaExp; linarith [hM.ε_nonneg]⟩).1
    change s ^ (-M.α) / Real.Gamma (1 - alphaExp M.ε / 2) ≤ _
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hγ h1) (Real.rpow_nonneg hs0.le _)
  have mG : MobilityBounds.mass a (M.cov (.ofReal R)) ≤ G * R ^ M.α := by
    refine (sum_le_sum fun x _ => ?_).trans g1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (g0 x)
    rw [ha, ← mul_div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hR0.le
    nlinarith [FiniteSet.torusNorm_nonneg x]
  have mG0 : 0 ≤ MobilityBounds.mass a (M.cov (.ofReal R)) := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (g0 x)
  have mA : MobilityBounds.mass a A ≤ MobilityBounds.momentConst * γ⁻¹ * G * (R / s) ^ M.α := by
    calc MobilityBounds.mass a A ≤ MobilityBounds.mass a (M.window s (.ofReal R)) * MobilityBounds.mass a (M.cov (.ofReal R)) := cD.mass_mul_le (fun x => hD0 x 0) g0 ha0
      _ ≤ (MobilityBounds.momentConst * (γ⁻¹ * s ^ (-M.α))) * (G * R ^ M.α) :=
          mul_le_mul ((mass_window_le hM (by linarith) hsR ha0 haR).trans (mul_le_mul_of_nonneg_left hd hC0.le)) mG mG0 (by positivity)
      _ = _ := by rw [Real.div_rpow hR0.le hs0.le, Real.rpow_neg hs0.le]; ring
  -- the kernel applied to the weight
  have hrow (z : TorusSite M.N) : ∑ y, A z y * (1 + torusNorm (y - z) / R) ≤ L * (R / s) ^ M.α := by
    have e (y : TorusSite M.N) : A z y * (1 + torusNorm (y - z) / R) = A (z - y) 0 * (1 + torusNorm (z - y) / R) := by
      rw [cP z y, ← ObsSize.torusNorm_neg (z - y), neg_sub]
    simp only [e]
    refine ((Equiv.subLeft z).sum_comp fun w => A w 0 * (1 + torusNorm w / R)).trans_le ?_
    calc ∑ w, A w 0 * (1 + torusNorm w / R) ≤ ∑ w, (1 + c₁⁻¹) * (Real.exp (a * torusNorm w) * A w 0) := sum_le_sum fun w _ => by
          have h1 : 0 ≤ torusNorm w / R := div_nonneg (FiniteSet.torusNorm_nonneg w) hR0.le
          have h2 := Real.add_one_le_exp (a * torusNorm w)
          have h3 : a * torusNorm w = c₁ * (torusNorm w / R) := by rw [ha]; ring
          have h4 : 1 + torusNorm w / R ≤ (1 + c₁⁻¹) * Real.exp (a * torusNorm w) := by
            have hci := inv_pos.2 hc
            have h5 : (1 + c₁⁻¹) * (a * torusNorm w + 1) = 1 + torusNorm w / R + (c₁⁻¹ + c₁ * (torusNorm w / R)) := by rw [h3]; field_simp; ring
            have h6 := mul_nonneg hc.le h1
            have h7 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + c₁⁻¹)
            linarith
          have h5 := mul_le_mul_of_nonneg_left h4 (hA0 w 0)
          linarith
      _ = (1 + c₁⁻¹) * MobilityBounds.mass a A := (mul_sum _ _ _).symm
      _ ≤ (1 + c₁⁻¹) * (MobilityBounds.momentConst * γ⁻¹ * G * (R / s) ^ M.α) := mul_le_mul_of_nonneg_left mA (by positivity)
      _ = _ := by rw [hL]; ring
  -- the bound at the site `z`
  set q : ℝ := (3 + M.α) / 2 with hq
  have hRq : 0 < R ^ q := Real.rpow_pos_of_pos hR0 _
  have hsq : 0 < s ^ q := Real.rpow_pos_of_pos hs0 _
  have hς : 0 ≤ M.size R x h := zero_le_one.trans (one_le_obsSize hR0.le x h)
  have key (z : TorusSite M.N) : R ^ q * |fieldMean (M.obsLaw s (.ofReal R) h) z| ≤
      (1 + L) * (R / s) ^ M.α * M.size R x h * √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) := by
    set W := √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) with hW
    have hW0 : 0 ≤ W := Real.sqrt_nonneg _
    have h1 : R ^ q * |h z| ≤ M.size R x h * W := abs_le_obsSize hR0 x z h
    have hz : M.size R z h ≤ W * M.size R x h := (obsSizeShift M.N M.ε R h z x hR0).1
    have h2 (y : TorusSite M.N) : R ^ q * |h y| ≤ W * M.size R x h * (1 + torusNorm (y - z) / R) :=
      (abs_le_obsSize hR0 z y h).trans (mul_le_mul hz (weight_le hR0 _) (Real.sqrt_nonneg _) (by positivity))
    have h3 : R ^ q * (A *ᵥ absField h) z ≤ W * M.size R x h * (L * (R / s) ^ M.α) := by
      calc R ^ q * (A *ᵥ absField h) z = ∑ y, A z y * (R ^ q * |h y|) := by
            rw [Matrix.mulVec, dotProduct, mul_sum]
            exact sum_congr rfl fun y _ => by rw [absField]; ring
        _ ≤ ∑ y, W * M.size R x h * (A z y * (1 + torusNorm (y - z) / R)) := sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (h2 y) (hA0 z y)).trans_eq (by ring)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hrow z) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (abs_obs_mean_le hM hb hs0 hsR' z) hRq.le
    have h5 := mul_le_mul_of_nonneg_left hRα (by positivity : 0 ≤ M.size R x h * W)
    rw [mul_add] at h4
    linarith
  refine obsSize_le hs0 fun z => ?_
  have hW : √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) ≤ √(Real.log (Real.exp 1 + torusNorm (z - x) / s)) := by
    have h1 := FiniteSet.torusNorm_nonneg (z - x)
    refine Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (add_le_add le_rfl (div_le_div_of_nonneg_left h1 hs0 hsR)))
  have hp : s ^ q * (R ^ q)⁻¹ * (R / s) ^ M.α = (s / R) ^ ((3 - M.α) / 2) := by
    rw [← div_eq_mul_inv, ← Real.div_rpow hs0.le hR0.le, ← inv_div s R, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
    congr 1
    rw [hq]
    ring
  have h1 := mul_le_mul_of_nonneg_left (key z) (by positivity : 0 ≤ s ^ q * (R ^ q)⁻¹)
  calc s ^ q * |fieldMean (M.obsLaw s (.ofReal R) h) z| = s ^ q * (R ^ q)⁻¹ * (R ^ q * |fieldMean (M.obsLaw s (.ofReal R) h) z|) := by field_simp
    _ ≤ _ := h1
    _ = (1 + L) * ((s ^ q * (R ^ q)⁻¹ * (R / s) ^ M.α) * M.size R x h) * √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) := by ring
    _ ≤ _ := by
        rw [hp]
        exact mul_le_mul_of_nonneg_left hW (by positivity)

end Phi44Eps.Proofs.NaturalSize
