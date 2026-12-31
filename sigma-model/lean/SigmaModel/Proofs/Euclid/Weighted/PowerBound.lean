module

public import SigmaModel.Proofs.Euclid.Weighted.Truncation
public import SigmaModel.Proofs.Euclid.Weighted.Approximation

/-! Young's inequality and the limiting p-moment estimate, P2:L2566. -/

public section

namespace SigmaModel.EuclidWeighted

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section

private theorem young_truncated {p R δ u f : ℝ} (hp : 2 ≤ p) (hR : 0 < R)
    (hδ : 0 < δ) (hδR : δ ≤ R) (_hu : 0 ≤ u) (hf : 0 ≤ f) :
    let h := truncatedPower (p/2-1) R δ (u^2)
    (u^2 + δ)*h ≤ f^p + p*δ*R^(p/2-1) + p*(h*(u^2-f*u)) := by
  intro h
  let q := p/2-1
  let t := u^2 + δ
  let r := p.conjExponent
  have hp' : 1 < p := by linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hr : 1 < r := by
    dsimp [r, Real.conjExponent]
    exact (lt_div_iff₀ (by linarith : 0 < p-1)).2 (by linarith)
  have hpos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hle : h ≤ t^q := by
    apply Real.rpow_le_rpow (by positivity) _ hq
    exact div_le_self ht.le (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hR.le))
  have hleR := (truncated_bounds hq hR hδ hδR (u^2) (sq_nonneg _)).2
  have hy : (Real.sqrt t * h)^r ≤ t * h := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hpos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le, show r = 1+(r-1) by ring,
      Real.rpow_add hpos 1 (r-1), Real.rpow_one]
    -- keep the conjugate exponent intact in the first power
    have he : 1/2*r + q*(r-1) = 1 := by
      dsimp [q, r, Real.conjExponent]
      field_simp [show p - 1 ≠ 0 by linarith, show -1 + p ≠ 0 by linarith]
      ring
    have hhh := Real.rpow_le_rpow hpos.le hle (by linarith : 0 ≤ r-1)
    rw [← Real.rpow_mul ht.le] at hhh
    calc
      _ ≤ t^(1/2*(1+(r-1))) * (h * t^(q*(r-1))) := by gcongr
      _ = _ := by
        rw [show 1+(r-1) = r by ring]
        rw [mul_left_comm _ h, ← Real.rpow_add ht, he, Real.rpow_one, mul_comm]
  have hfr := Real.young_inequality_of_nonneg hf
    (mul_nonneg (Real.sqrt_nonneg t) hpos.le) (Real.HolderConjugate.conjExponent hp')
  change f * (Real.sqrt t * h) ≤ f^p/p + (Real.sqrt t*h)^r/r at hfr
  have hu' : u ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by dsimp [t]; linarith)
  have hfr' : f*u*h ≤ f^p/p + t*h/r := calc
    _ ≤ f*(Real.sqrt t*h) := by rw [mul_assoc]; gcongr
    _ ≤ _ := hfr.trans (add_le_add_right (div_le_div_of_nonneg_right hy (by linarith : 0 ≤ r)) _)
  have hinv := (Real.HolderConjugate.conjExponent hp').inv_add_inv_eq_one
  change p⁻¹ + r⁻¹ = 1 at hinv
  have hmain : t*h ≤ f^p + p*δ*h + p*(h*(u^2-f*u)) := by
    have hpr : p * r⁻¹ = p - 1 := by
      have hh := congrArg (fun x : ℝ => p*x) hinv
      simp [mul_add, mul_inv_cancel₀ (by linarith : p ≠ 0)] at hh
      linarith
    have h1 : p * (f*u*h) ≤ f^p + (p-1)*(t*h) := calc
      _ ≤ p*(f^p/p+t*h/r) := mul_le_mul_of_nonneg_left hfr' (by linarith)
      _ = _ := by
        rw [show p*(f^p/p+t*h/r) = (p*p⁻¹)*f^p + (p*r⁻¹)*(t*h) by ring]
        rw [mul_inv_cancel₀ (by linarith : p ≠ 0), one_mul, hpr]
    dsimp [t] at h1 ⊢
    linarith only [h1]
  exact hmain.trans (by gcongr)

private theorem unshift_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u f : Ω → ℝ} {p : ℝ≥0}
    (hp : 2 ≤ p) (hu : MemLp u 2 μ) (hf : MemLp f 2 μ)
    (hfp : MemLp f (p : ℝ≥0∞) μ) (hun : ∀ z, 0 ≤ u z) (hfn : ∀ z, 0 ≤ f z)
    (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ ≤ R)
    (hE : (∫ z, truncatedPower ((p:ℝ)/2-1) R δ (u z ^ 2) *
      (u z ^ 2 - f z * u z) ∂μ) ≤ 0) :
    (∫ z, (u z^2+δ)*truncatedPower ((p:ℝ)/2-1) R δ (u z^2) ∂μ) ≤
      (∫ z, f z^(p:ℝ) ∂μ) + p*δ*R^((p:ℝ)/2-1) := by
  let q := (p:ℝ)/2-1
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 ≤ q := by dsimp [q]; linarith
  let h := fun z => truncatedPower q R δ (u z^2)
  have hB (z : Ω) := truncated_bounds hq hR hδ hδR (u z^2) (sq_nonneg _)
  have hm : AEStronglyMeasurable h μ := by
    exact ((Real.continuous_rpow_const hq).measurable.comp_aemeasurable
      (((hu.aestronglyMeasurable.aemeasurable.pow_const (2:ℕ)).add_const δ).div
        ((hu.aestronglyMeasurable.aemeasurable.pow_const (2:ℕ)).div_const R |>.const_add 1)
      )).aestronglyMeasurable
  have hU : Integrable (fun z => u z^2) μ := by
    simp only [pow_two]
    exact hu.integrable_mul hu
  have hF : Integrable (fun z => f z * u z) μ := hf.integrable_mul hu
  have hFP : Integrable (fun z => f z^(p:ℝ)) μ := by
    have hp0 : p ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ≥0)<2).trans_le hp)
    simpa only [ENNReal.coe_ne_zero.mpr hp0, ENNReal.coe_toReal, Real.norm_eq_abs,
      abs_of_nonneg (hfn _)] using
      hfp.integrable_norm_rpow (by exact_mod_cast hp0) ENNReal.coe_ne_top
  have hbd : ∀ᵐ z ∂μ, ‖h z‖ ≤ R^q :=
    Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hB z).1]; exact (hB z).2
  have hA : Integrable (fun z => (u z^2+δ)*h z) μ := by
    convert (hU.add (integrable_const δ)).bdd_mul hm hbd using 1
    funext z
    simp only [Pi.add_apply, mul_comm]
  have hI : Integrable (fun z => h z*(u z^2-f z*u z)) μ := (hU.sub hF).bdd_mul hm hbd
  have hm' := integral_mono hA ((hFP.add (integrable_const (p*δ*R^q))).add
    (hI.const_mul (p:ℝ))) (fun z => young_truncated hp' hR hδ hδR (hun z) (hfn z))
  simp only [Pi.add_apply] at hm'
  have hi : Integrable (fun z => f z^(p:ℝ) + p*δ*R^q) μ := hFP.add (integrable_const _)
  have hi' : Integrable (fun z => p*(h z*(u z^2-f z*u z))) μ := hI.const_mul _
  rw [integral_add hi hi', integral_add hFP (integrable_const (p*δ*R^q)),
    integral_const_mul, integral_const] at hm'
  simp [Measure.real, measure_univ, integral_const_mul] at hm'
  have hE' : (∫ z, h z*(u z^2-f z*u z) ∂μ) ≤ 0 := hE
  exact hm'.trans (by dsimp [q]; linarith [mul_nonpos_of_nonneg_of_nonpos p.coe_nonneg hE'])

/-- A norm bound follows from the regularized power tests, without an initial p-moment
of the unknown. -/
theorem lp_of_power_tests {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u f : Ω → ℝ} {p : ℝ≥0}
    (hp : 2 ≤ p) (hu : MemLp u 2 μ) (hf : MemLp f 2 μ)
    (hfp : MemLp f (p : ℝ≥0∞) μ) (hun : ∀ z, 0 ≤ u z) (hfn : ∀ z, 0 ≤ f z)
    (hE : ∀ R δ : ℝ, 0 < R → 0 < δ → δ ≤ R →
      (∫ z, truncatedPower ((p:ℝ)/2-1) R δ (u z^2) * (u z^2-f z*u z) ∂μ) ≤ 0) :
    MemLp u (p : ℝ≥0∞) μ ∧ eLpNorm u (p : ℝ≥0∞) μ ≤ eLpNorm f (p : ℝ≥0∞) μ := by
  let q := (p:ℝ)/2-1
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp0' : p ≠ 0 := by exact_mod_cast hp0.ne'
  let R := fun n : ℕ => (n:ℝ)+1
  let δ := fun n => (R n ^ q)⁻¹ * (R n)⁻¹
  have hR (n : ℕ) : 1 ≤ R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hRp (n : ℕ) : 0 < R n := lt_of_lt_of_le zero_lt_one (hR n)
  have hRq (n : ℕ) : 1 ≤ R n ^ q := Real.one_le_rpow (hR n) hq
  have hδ (n : ℕ) : 0 < δ n :=
    mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (hRp n) q)) (inv_pos.mpr (hRp n))
  have hδ' (n : ℕ) : δ n ≤ (R n)⁻¹ := by
    apply mul_le_of_le_one_left (by positivity)
    exact (inv_le_one₀ (Real.rpow_pos_of_pos (hRp n) q)).2 (hRq n)
  have hδR (n : ℕ) : δ n ≤ R n :=
    (hδ' n).trans (((inv_le_one₀ (hRp n)).2 (hR n)).trans (hR n))
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hRinv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hRlim
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRinv
      (fun n => (hδ n).le) hδ'
  have hδeq (n : ℕ) : δ n * R n ^ q = (R n)⁻¹ := by
    dsimp [δ]
    calc
      _ = ((R n)^q * ((R n)^q)⁻¹) * (R n)⁻¹ := by ring
      _ = _ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos (hRp n) q).ne', one_mul]
  let A := fun n z => (u z^2+δ n)*truncatedPower q (R n) (δ n) (u z^2)
  have hA (n : ℕ) :
      (∫ z, A n z ∂μ) ≤ (∫ z, f z^(p:ℝ) ∂μ) + p*(R n)⁻¹ := by
    convert unshift_integral hp hu hf hfp hun hfn (R n) (δ n) (hRp n) (hδ n)
      (hδR n) (hE _ _ (hRp n) (hδ n) (hδR n)) using 1
    rw [mul_assoc, hδeq]
  have hAm (n : ℕ) : AEStronglyMeasurable (A n) μ := by
    have hu2 := hu.aestronglyMeasurable.aemeasurable.pow_const (2:ℕ)
    exact ((hu2.add_const (δ n)).mul ((Real.continuous_rpow_const hq).measurable.comp_aemeasurable
      ((hu2.add_const (δ n)).div ((hu2.div_const (R n)).const_add 1)))).aestronglyMeasurable
  have hAn (n : ℕ) (z : Ω) : 0 ≤ A n z := by
    exact mul_nonneg (by positivity) (truncated_bounds hq (hRp n) (hδ n) (hδR n) _ (sq_nonneg _)).1
  have hu2i : Integrable (fun z => u z^2) μ := by
    simp only [pow_two]
    exact hu.integrable_mul hu
  have hAi (n : ℕ) : Integrable (A n) μ := by
    apply Integrable.mono' (g := fun z => (u z^2+δ n)*R n^q)
      ((hu2i.add (integrable_const _)).mul_const _) (hAm n)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hAn n z)]
    exact mul_le_mul_of_nonneg_left
      (truncated_bounds hq (hRp n) (hδ n) (hδR n) _ (sq_nonneg _)).2 (by positivity)
  have hAlim (z : Ω) : Tendsto (fun n => A n z) atTop (𝓝 (u z^(p:ℝ))) := by
    have hnum := (tendsto_const_nhds (x := u z^2)).add hδlim
    have hden := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := u z^2)).mul hRinv)
    simp only [add_zero, mul_zero] at hnum hden
    have hquot : Tendsto (fun n => (u z^2 + δ n)/(1+u z^2/(R n))) atTop
        (𝓝 (u z^2 / 1)) := by
      convert hnum.div hden (by norm_num : (1:ℝ) ≠ 0) using 1
      funext n
      change _ = (u z^2 + δ n)/(1+u z^2*(R n)⁻¹)
      rw [div_eq_mul_inv (u z^2) (R n)]
    have hpow := (Real.continuous_rpow_const hq).continuousAt.tendsto.comp hquot
    rw [div_one] at hpow
    have hlim := hnum.mul hpow
    have he : u z^2 * (u z^2)^q = u z^(p:ℝ) := by
      by_cases hz : u z = 0
      · simp [hz, Real.zero_rpow hp0.ne']
      · rw [show u z^2 * (u z^2)^q = (u z^2)^(1:ℝ) * (u z^2)^q by rw [Real.rpow_one],
          ← Real.rpow_add (sq_pos_of_ne_zero hz)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hun z)]
        congr 1
        dsimp [q]; ring
    rw [← he]
    exact hlim
  have hlam : (∫⁻ z, ENNReal.ofReal (u z^(p:ℝ)) ∂μ) ≤
      ENNReal.ofReal (∫ z, f z^(p:ℝ) ∂μ) := by
    calc
      _ = ∫⁻ z, liminf (fun n => ENNReal.ofReal (A n z)) atTop ∂μ := by
        apply lintegral_congr
        intro z
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hAlim z)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (A n z) ∂μ) atTop :=
        lintegral_liminf_le' fun n => (hAm n).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal ((∫ z, f z^(p:ℝ) ∂μ)+p*(R n)⁻¹)) atTop := by
        apply liminf_le_liminf (Eventually.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hAi n) (Eventually.of_forall (hAn n))]
        exact ENNReal.ofReal_le_ofReal (hA n)
      _ = _ := by
        apply Filter.Tendsto.liminf_eq
        apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        simpa only [mul_zero, add_zero] using (tendsto_const_nhds
          (x := ∫ z, f z^(p:ℝ) ∂μ)).add ((tendsto_const_nhds (x := (p:ℝ))).mul hRinv)
  have hfint : Integrable (fun z => f z^(p:ℝ)) μ := by
    simpa only [ENNReal.coe_toReal, Real.norm_eq_abs, abs_of_nonneg (hfn _)] using
      hfp.integrable_norm_rpow (by exact_mod_cast hp0') ENNReal.coe_ne_top
  rw [ofReal_integral_eq_lintegral_ofReal hfint (Eventually.of_forall fun z =>
      Real.rpow_nonneg (hfn z) _)] at hlam
  have he (g : Ω → ℝ) (hg : AEStronglyMeasurable g μ) (hgn : ∀ z, 0 ≤ g z) :
      eLpNorm g (p : ℝ≥0∞) μ ^ (p:ℝ) = ∫⁻ z, ENNReal.ofReal (g z^(p:ℝ)) ∂μ := by
    rw [eLpNorm_nnreal_pow_eq_lintegral hp0' hg]
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      Real.norm_eq_abs, abs_of_nonneg (hgn z)]
  rw [← he u hu.aestronglyMeasurable hun, ← he f hf.aestronglyMeasurable hfn] at hlam
  have hnorm := (ENNReal.rpow_le_rpow_iff hp0).mp hlam
  exact ⟨lt_of_le_of_lt hnorm hfp.eLpNorm_lt_top, hnorm⟩

end
end SigmaModel.EuclidWeighted
