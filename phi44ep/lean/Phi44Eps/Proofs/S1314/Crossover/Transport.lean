module

public import Phi44Eps.Proofs.S1314.Crossover.Timing

/-!
# Comparing the two crossover factors

Paper lines 5030–5034. When the logarithms of two lengths are comparable
within a factor two, the ratio estimate follows from a quadratic
inequality for their inverse powers.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.Crossover

private theorem ell_ratio {ε v w : ℝ} {g : ℝ≥0∞}
    (he : 0 < ε) (hv : 1 ≤ v) (hw : v ≤ w) (hw2 : w ≤ v^2) :
    Real.log (crossoverFactor ε g w) - Real.log (crossoverFactor ε g v) ≤
      Real.log 2 + ε*(Real.log w - Real.log v) := by
  let a := v^ε
  let b := w^ε
  let m := (min g 1).toReal / ε
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hw0 := hv0.trans_le hw
  have ha : 1 ≤ a := Real.one_le_rpow hv he.le
  have hab : a ≤ b := Real.rpow_le_rpow hv0.le hw he.le
  have hb : b ≤ a^2 := by
    have hh := Real.rpow_le_rpow hw0.le hw2 he.le
    rw [← Real.rpow_two v, ← Real.rpow_mul hv0.le, mul_comm, Real.rpow_mul hv0.le, Real.rpow_two] at hh
    exact hh
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 := ha0.trans_le hab
  have hm : 0 ≤ m := div_nonneg ENNReal.toReal_nonneg he.le
  have hinv : (a⁻¹)^2 ≤ b⁻¹ := by rw [inv_pow]; exact inv_anti₀ hb0 hb
  have hi : 1-b⁻¹ ≤ 2*(1-a⁻¹) := by nlinarith only [hinv, sq_nonneg (1-a⁻¹)]
  have hj : b-1 ≤ 2*(b/a)*(a-1) := by
    have h := mul_le_mul_of_nonneg_left hi hb0.le
    have h1 : b * (1-b⁻¹) = b-1 := by field_simp
    have h2 : b * (2*(1-a⁻¹)) = 2*(b/a)*(a-1) := by field_simp
    rwa [h1,h2] at h
  have hfac : 1 ≤ 2*(b/a) := by
    have : 1 ≤ b/a := (le_div_iff₀ ha0).2 (by simpa using hab)
    linarith
  have hbound : crossoverFactor ε g w ≤ (2*(b/a))*crossoverFactor ε g v := by
    change 1 + m*(b-1) ≤ (2*(b/a))*(1+m*(a-1))
    have hh := mul_le_mul_of_nonneg_left hj hm
    linarith
  have hlv : 0 < crossoverFactor ε g v := zero_lt_one.trans_le (ell_one_le he hv)
  have hlw : 0 < crossoverFactor ε g w := zero_lt_one.trans_le (ell_one_le he (hv.trans hw))
  have h := Real.log_le_log hlw hbound
  rw [Real.log_mul (by positivity : 0 < 2*(b/a)).ne' hlv.ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
    (div_pos hb0 ha0).ne', Real.log_div hb0.ne' ha0.ne'] at h
  dsimp [a,b] at h
  rw [Real.log_rpow hv0, Real.log_rpow hw0] at h
  linarith

/-- Scalar conversion of the timing estimate to the two logarithmic
observable estimates (the second includes the inverse-coupling factor). -/
theorem transport {ε t ρ A D : ℝ} {g : ℝ≥0∞}
    (he : 0 < ε) (he1 : ε ≤ 1) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hsmall : A*ε ≤ 1/6) (ht : 0 < t)
    (ht0 : t ≤ Real.exp (-2*(2*D+1))) (hρ : 1 ≤ ρ)
    (hTiming : |alphaExp ε * Real.log ρ + Real.log t -
      (1/3:ℝ)*Real.log (crossoverFactor ε g ρ)| ≤
        D + A*ε*Real.log (crossoverFactor ε g ρ)) :
    let l := Real.log (crossoverFactor ε g (t^(-(1/alphaExp ε))))
    let J := Real.log 2 + D
    let B := D+(2*A+2)*J
    |alphaExp ε * Real.log ρ + Real.log t - l/3| ≤ B+(2*A+1)*ε*l ∧
    |-(alphaExp ε/2)*Real.log ρ - Real.log t/2 +
      Real.log (crossoverFactor ε g ρ)/2 - l/3| ≤ B+(2*A+1)*ε*l := by
  let α := alphaExp ε
  let u := Real.log ρ
  let v := -(Real.log t)/α
  let ρ₀ := t^(-(1/α))
  let lR := Real.log (crossoverFactor ε g ρ)
  let l := Real.log (crossoverFactor ε g ρ₀)
  let J := Real.log 2 + D
  have hα : 3/2 ≤ α := by dsimp [α, alphaExp]; linarith
  have hα2 : α ≤ 2 := by dsimp [α, alphaExp]; linarith
  have hα0 : 0 < α := by linarith
  have htlog := Real.log_le_log ht ht0
  rw [Real.log_exp] at htlog
  have hv : 2*D+1 ≤ v := by
    dsimp [v]
    rw [le_div_iff₀ hα0]
    have := mul_le_mul_of_nonneg_left hα2 (show 0 ≤ 2*D+1 by positivity)
    linarith
  have hρ0 : 0 < ρ₀ := Real.rpow_pos_of_pos ht _
  have hvlog : Real.log ρ₀ = v := by dsimp [ρ₀,v]; rw [Real.log_rpow ht]; ring
  have hvρ : 1 ≤ ρ₀ := (Real.log_nonneg_iff hρ0).1 (by rw [hvlog]; linarith)
  have hu : 0 ≤ u := Real.log_nonneg hρ
  have hlR : 0 ≤ lR := Real.log_nonneg (ell_one_le he hρ)
  have hl : 0 ≤ l := Real.log_nonneg (ell_one_le he hvρ)
  have hlRu : lR ≤ u := Real.log_le_log (zero_lt_one.trans_le (ell_one_le he hρ)) (ell_le_self he he1 hρ)
  have hαv : α*v = -Real.log t := by dsimp [v]; field_simp
  change |α*u + Real.log t - (1/3:ℝ)*lR| ≤ D + A*ε*lR at hTiming
  have htim : |α*(u-v)-lR/3| ≤ D+A*ε*lR := by
    convert hTiming using 1; congr 1; linarith only [hαv]
  have h1 := mul_le_mul_of_nonneg_right hsmall hlR
  have hlow : α*(u-v) ≥ -D := by linarith [(abs_le.1 htim).1]
  have hupp : α*(u-v) ≤ D+lR/2 := by linarith [(abs_le.1 htim).2]
  have hvu : v-D ≤ u := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_left (show u-v < -D by linarith) hα0
    have h'' := mul_le_mul_of_nonpos_right (show 1 ≤ α by linarith) (neg_nonpos.2 hD)
    linarith
  have huv : u-v ≤ D+lR/2 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hα0
    have hh' := mul_le_mul_of_nonneg_right (show 1 ≤ α by linarith) (show 0 ≤ D+lR/2 by positivity)
    linarith
  have hu2 : u ≤ 2*v := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (show (3/2:ℝ) ≤ α by exact hα) (show 0 ≤ u-v by linarith)
    linarith
  have hv2 : v ≤ 2*u := by linarith
  have hρ2 : ρ ≤ ρ₀^2 := by
    apply (Real.log_le_log_iff (zero_lt_one.trans_le hρ) (sq_pos_of_pos hρ0)).1
    rw [← Real.rpow_two, Real.log_rpow hρ0, hvlog]
    exact hu2
  have hρ02 : ρ₀ ≤ ρ^2 := by
    apply (Real.log_le_log_iff hρ0 (sq_pos_of_pos (zero_lt_one.trans_le hρ))).1
    rw [← Real.rpow_two, Real.log_rpow (zero_lt_one.trans_le hρ), hvlog]
    exact hv2
  have hJ : 0 ≤ J := add_nonneg (Real.log_nonneg (by norm_num)) hD
  have hdiff : |lR-l| ≤ J+ε*lR/2 := by
    rcases le_total ρ ρ₀ with h | h
    · have h' := ell_ratio (g := g) he hρ h hρ02
      rw [hvlog] at h'
      have hl' : lR ≤ l := Real.log_le_log (zero_lt_one.trans_le (ell_one_le he hρ)) (ell_mono he hρ h)
      have hh := mul_le_mul_of_nonneg_left (show v-u ≤ D by linarith) he.le
      have hh' := mul_le_of_le_one_left hD he1
      rw [abs_of_nonpos (sub_nonpos.2 hl')]
      dsimp [u,l,lR] at *
      dsimp [J]
      linarith [mul_nonneg he.le hlR]
    · have h' := ell_ratio (g := g) he hvρ h hρ2
      rw [hvlog] at h'
      have hl' : l ≤ lR := Real.log_le_log (zero_lt_one.trans_le (ell_one_le he hvρ)) (ell_mono he hvρ h)
      have hh := mul_le_mul_of_nonneg_left huv he.le
      have hh' := mul_le_of_le_one_left hD he1
      rw [abs_of_nonneg (sub_nonneg.2 hl')]
      dsimp [u,l,lR] at *
      dsimp [J]
      linarith
  have hRbound : lR ≤ 2*(l+J) := by
    have hh := mul_le_of_le_one_left hlR he1
    linarith [(abs_le.1 hdiff).2]
  have hdiff' : |lR-l| ≤ 2*J+ε*l := by
    have hh := mul_le_mul_of_nonneg_left hRbound he.le
    have hh' := mul_le_of_le_one_left hJ he1
    linarith
  have htim' : |α*u + Real.log t - lR/3| ≤ D+2*A*J+2*A*ε*l := by
    have hh := mul_le_mul_of_nonneg_left hRbound (mul_nonneg hA he.le)
    have hh' := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ he1) hA
    have heq : α*u+Real.log t-lR/3 = α*u+Real.log t-(1/3:ℝ)*lR := by ring
    rw [heq]
    exact hTiming.trans (by linarith only [hh, hh'])
  have hB : 0 ≤ D+2*A*J := by positivity
  have hErr : 0 ≤ ε*l := mul_nonneg he.le hl
  change |α*u + Real.log t - l/3| ≤ D+(2*A+2)*J+(2*A+1)*ε*l ∧
    |-(α/2)*u - Real.log t/2 + lR/2 - l/3| ≤ D+(2*A+2)*J+(2*A+1)*ε*l
  constructor
  · exact abs_le.2 ⟨by linarith [(abs_le.1 htim').1,(abs_le.1 hdiff').1],
      by linarith [(abs_le.1 htim').2,(abs_le.1 hdiff').2]⟩
  · have hNon : 0 ≤ A*ε*l := mul_nonneg (mul_nonneg hA he.le) hl
    exact abs_le.2 ⟨by linarith only [(abs_le.1 htim').2,(abs_le.1 hdiff').1,hB,hNon,hJ,hErr],
      by linarith only [(abs_le.1 htim').1,(abs_le.1 hdiff').2,hB,hNon,hJ,hErr]⟩

end Phi44Eps.Proofs.Crossover
