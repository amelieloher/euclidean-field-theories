module

public import Phi44Eps.Statements.S1314.GrowthRate
import Phi44Eps.Proofs.S1314.Crossover.Calculus
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Main
import Phi44Eps.Proofs.S8.CouplingSize.Size
import Phi44Eps.Proofs.S8.Response.Main
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Response growth (e.magn.growth)

Paper lines 5002–5015. The scalar comparison bounds the logarithm of the
response through the inverse running coupling.
-/

public section

open Filter Set
open scoped ENNReal Topology
open Phi44Eps.Proofs.CouplingSize

namespace Phi44Eps.Proofs.Crossover

theorem ell_one_le {ε : ℝ} {g : ℝ≥0∞} {v : ℝ}
    (he : 0 < ε) (hv : 1 ≤ v) : 1 ≤ crossoverFactor ε g v := by
  unfold crossoverFactor
  have h := Real.one_le_rpow hv he.le
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg ENNReal.toReal_nonneg he.le) (sub_nonneg.2 h))

theorem ell_mono {ε : ℝ} {g : ℝ≥0∞} {v w : ℝ}
    (he : 0 < ε) (hv : 1 ≤ v) (hw : v ≤ w) :
    crossoverFactor ε g v ≤ crossoverFactor ε g w := by
  unfold crossoverFactor
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.rpow_le_rpow (by linarith) hw he.le) 1)
    (div_nonneg ENNReal.toReal_nonneg he.le)) 1

private theorem abs_log_bound {x c C : ℝ} (hc : 0 < c) (hcx : c ≤ x) (hxC : x ≤ C) :
    |Real.log x| ≤ |Real.log c| + |Real.log C| := by
  have h1 := Real.log_le_log hc hcx
  have h2 := Real.log_le_log (hc.trans_le hcx) hxC
  exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)],
    by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩

private theorem size_convert {ε v m γ c C : ℝ}
    (he : 0 < ε) (hv : 0 < v) (hm : 0 < m) (_hγ : 0 < γ)
    (hc : c * (Real.exp (-(ε * Real.log v)) / m + inverseCouplingGrowth ε (Real.log v)) ≤ γ⁻¹)
    (hC : γ⁻¹ ≤ C * (Real.exp (-(ε * Real.log v)) / m + inverseCouplingGrowth ε (Real.log v))) :
    c * (1 + m / ε * (v ^ ε - 1)) ≤ v ^ ε * m / γ ∧
    v ^ ε * m / γ ≤ C * (1 + m / ε * (v ^ ε - 1)) := by
  have hve : 0 < v ^ ε := Real.rpow_pos_of_pos hv _
  have hExp : Real.exp (-(ε * Real.log v)) = (v ^ ε)⁻¹ := by
    rw [Real.exp_neg, Real.rpow_def_of_pos hv, mul_comm ε]
  rw [inverseCouplingGrowth, ite_eq_right he.ne', hExp] at hc hC
  have hiden : (v ^ ε) * m * ((v ^ ε)⁻¹ / m + (1 - (v ^ ε)⁻¹) / ε) =
      1 + m / ε * (v ^ ε - 1) := by field_simp
  have h1 := mul_le_mul_of_nonneg_left hc (mul_nonneg hve.le hm.le)
  have h2 := mul_le_mul_of_nonneg_left hC (mul_nonneg hve.le hm.le)
  rw [← mul_assoc, mul_comm (v ^ ε * m) c, mul_assoc, hiden, ← div_eq_mul_inv] at h1
  have h2' : v ^ ε * m / γ ≤ C * ((v ^ ε) * m * ((v ^ ε)⁻¹ / m + (1 - (v ^ ε)⁻¹) / ε)) := by
    convert h2 using 1; all_goals ring
  rw [hiden] at h2'
  exact ⟨h1, h2'⟩

private theorem logarithm_size {ε v m γ c C l : ℝ}
    (he : 0 < v) (hm : 0 < m) (hγ : 0 < γ) (hl : 0 < l)
    (hc : 0 < c) (h1 : c * l ≤ v ^ ε * m / γ) (h2 : v ^ ε * m / γ ≤ C * l) :
    |ε * Real.log v + Real.log γ⁻¹ - Real.log l + Real.log m| ≤
      |Real.log c| + |Real.log C| := by
  have hx : 0 < v ^ ε * m / γ := by positivity
  have h3 := abs_log_bound hc ((le_div_iff₀ hl).2 h1) ((div_le_iff₀ hl).2 h2)
  rw [Real.log_div hx.ne' hl.ne', Real.log_div (by positivity : 0 < v ^ ε * m).ne' hγ.ne',
    Real.log_mul (Real.rpow_pos_of_pos he _).ne' hm.ne', Real.log_rpow he] at h3
  rw [Real.log_inv]
  convert h3 using 1; congr 1; ring

private theorem log_chi_ratio {ε : ℝ} {g : ℝ≥0∞} {lam a b δ : ℝ}
    (he : ε < 1 / 10) (ha : 0 < a) (hb : 0 < b) (hδ : δ ≤ 1 / 2)
    (hxa : 0 < cutChi ε g lam a) (hxb : 0 < cutChi ε g lam b)
    (hma : |runningMass ε g lam a - 1| ≤ δ)
    (hmb : |runningMass ε g lam b - 1| ≤ δ) :
    |Real.log (cutChi ε g lam b) - Real.log (cutChi ε g lam a) -
      alphaExp ε * Real.log (b / a)| ≤ 2 * (|Real.log (1/2)| + |Real.log (3/2)|) := by
  have hΓ : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)
  have hlog (x : ℝ) (hx : 0 < x) (hχ : 0 < cutChi ε g lam x) :
      Real.log (runningMass ε g lam x) = -alphaExp ε * Real.log x -
        Real.log (Real.Gamma (1 - alphaExp ε / 2)) + Real.log (cutChi ε g lam x) := by
    have hcut : 0 < cutMass ε x := by unfold cutMass; positivity
    rw [runningMass, Real.log_mul hcut.ne' hχ.ne', cutMass,
      Real.log_div (Real.rpow_pos_of_pos hx _).ne' hΓ.ne', Real.log_rpow hx]
  have h1 := abs_log_bound (x := runningMass ε g lam a) (c := 1/2) (C := 3/2) (by norm_num)
    (by linarith [(abs_le.1 hma).1]) (by linarith [(abs_le.1 hma).2])
  have h2 := abs_log_bound (x := runningMass ε g lam b) (c := 1/2) (C := 3/2) (by norm_num)
    (by linarith [(abs_le.1 hmb).1]) (by linarith [(abs_le.1 hmb).2])
  rw [hlog a ha hxa] at h1
  rw [hlog b hb hxb] at h2
  rw [Real.log_div hb.ne' ha.ne']
  exact abs_le.2 ⟨by linarith [(abs_le.1 h1).2, (abs_le.1 h2).1],
    by linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]⟩

/-- The growth estimate and the equivalent coupling bound, uniformly on
weak intervals starting at the fixed initial length. -/
theorem exists_growth : ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K =>
  ∃ A B cG CG : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < cG ∧ 0 < CG ∧
  ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, ∀ lam : ℝ,
  IsFerroParam g (-lam) → ∀ r R : ℝ, K.Rstar ≤ r → r ≤ R →
  WeakOn K ε g lam (Icc K.Rstar R) →
    let lR := crossoverFactor ε g (R / K.Rstar)
    let lr := crossoverFactor ε g (r / K.Rstar)
    let m := (min g 1).toReal
    0 < runningCoupling ε g lam R ∧
    cG * lR ≤ (R / K.Rstar) ^ ε * m / runningCoupling ε g lam R ∧
    (R / K.Rstar) ^ ε * m / runningCoupling ε g lam R ≤ CG * lR ∧
    Real.exp (-B) * (R/r) ^ alphaExp ε * (lR/lr) ^ (-(1/3 : ℝ) - A*ε) ≤ response ε g lam R r ∧
    response ε g lam R r ≤ Real.exp B * (R/r) ^ alphaExp ε * (lR/lr) ^ (-(1/3 : ℝ) + A*ε) := by
  filter_upwards [responseCoefficient, inverseCouplingEquation, couplingSize, responseLowerBound] with Cw
    ⟨D, hD⟩ ⟨d, hd, E, _, hE⟩ ⟨c, hc, C, hC⟩ ⟨cθ, hcθ, Cθ, hθ⟩
  have hK := forStaticConstants_bounds Cw (δ₀ := 1/2) (by norm_num)
    (G := fun _ => 1) (fun _ _ => one_pos) (fun _ _ => 1)
  refine (((hD.and hE).and (hC.and hθ)).and hK).mono fun K _ ⟨⟨⟨⟨eD, heD, H_D⟩, ⟨eE, heE, H_E⟩⟩,
    ⟨⟨CR, eC, heC, H_C⟩, ⟨eθ, heθ, H_θ⟩⟩⟩, ⟨_, hδ⟩, ⟨_, hgW⟩, hK1⟩ => ?_
  let U := |D| + |E| / 3 + 1
  let A := U / d / d
  let CG := max 1 (max C CR)
  let N := |Real.log c| + |Real.log CG|
  let Nθ := |Real.log cθ| + |Real.log Cθ|
  let NY := 2 * (|Real.log (1/2)| + |Real.log (3/2)|)
  let B := U / d + U + (2*A+2/3)*N + Nθ + NY
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hCG : 0 < CG := one_pos.trans_le (le_max_left _ _)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hB : 0 ≤ B := by dsimp [B, Nθ, NY]; positivity
  refine ⟨A, B, c, CG, hA, hB, hc, hCG, min (min eD eE) (min (min eC eθ) (1/10)),
    lt_min (lt_min heD heE) (lt_min (lt_min heC heθ) (by norm_num)), ?_⟩
  intro ε he he' g lam hf r R hr hR hw
  simp only [lt_min_iff] at he'
  obtain ⟨⟨heD', heE'⟩, ⟨⟨heC', heθ'⟩, he10⟩⟩ := he'
  have he1 : ε ≤ 1 := by linarith
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK1
  have hr0 := hK0.trans_le hr
  have hR0 := hr0.trans_le hR
  let G := fun x => runningCoupling ε g lam x
  let L := fun x => ε * Real.log (x / K.Rstar) + Real.log (G x)⁻¹
  let F := fun x => Real.log (response ε g lam x r / cutChi ε g lam x)
  let ell := fun x => crossoverFactor ε g (x / K.Rstar)
  let m := (min g 1).toReal
  have hm : 0 < m := min_toReal_pos hf.1
  have hsize (x : ℝ) (hx : x ∈ Icc K.Rstar R) :
      0 < G x ∧ c * ell x ≤ (x / K.Rstar) ^ ε * m / G x ∧
        (x / K.Rstar) ^ ε * m / G x ≤ CG * ell x := by
    obtain ⟨hG, hl, hu, _⟩ := H_C ε he.le heC' g lam hf x hx.1 (hw.mono (Icc_subset_Icc_right hx.2))
    have hv : 1 ≤ x / K.Rstar := (le_div_iff₀ hK0).2 (by simpa using hx.1)
    have hT := Real.log_nonneg hv
    have hu' := hu.trans (upper_bound_with_one_constant (a := Real.exp (-(ε * Real.log (x / K.Rstar))) / m)
      (b := inverseCouplingGrowth ε (Real.log (x / K.Rstar))) (div_nonneg (Real.exp_pos _).le hm.le)
      (inverseCouplingGrowth_nonneg he.le hT))
    have hsum : 0 ≤ Real.exp (-(ε * Real.log (x / K.Rstar))) / m +
        inverseCouplingGrowth ε (Real.log (x / K.Rstar)) :=
      add_nonneg (div_nonneg (Real.exp_pos _).le hm.le) (inverseCouplingGrowth_nonneg he.le hT)
    have hu'' := hu'.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (max C CR)) hsum)
    exact ⟨hG, size_convert he (by linarith) hm hG hl hu''⟩
  have hLog (x : ℝ) (hx : x ∈ Icc K.Rstar R) : |L x - Real.log (ell x) + Real.log m| ≤ N := by
    obtain ⟨hG, hl, hu⟩ := hsize x hx
    have hv : 1 ≤ x / K.Rstar := (le_div_iff₀ hK0).2 (by simpa using hx.1)
    exact logarithm_size (by linarith) hm hG (one_pos.trans_le (ell_one_le he hv)) hc hl hu
  have hD' (x : ℝ) (hx : x ∈ Icc r R) :=
    H_D ε he heD' g lam hf r x hr hx.1 (hw.mono (Icc_subset_Icc hr hx.2))
  have hcomp := logComparison (G := G) (F := F) (L := L) hr0 hR he hd hU (fun x hx => by
    have hx' : x ∈ Icc K.Rstar R := ⟨hr.trans hx.1, hx.2⟩
    have hx0 := hr0.trans_le hx.1
    obtain ⟨hG, hdiff, herr, hl, _⟩ := H_E ε he.le heE' g lam hf x hx'.1 (hw x hx')
    obtain ⟨_, _, V, hV, hVe⟩ := hD' x hx
    let z := deriv (fun s => (G s)⁻¹) x
    let β := runningBeta ε g lam x
    let b := x*z + ε / G x
    have hb : d ≤ b := by
      have hh := (abs_le.1 herr).1
      change d ≤ β - E * G x at hl
      change -(E * G x) ≤ x*z - (-(ε / G x) + β) at hh
      dsimp [b]; linarith
    have hbβ : |b - β| ≤ |E| * G x := by
      have heq : b - β = x*z - (-(ε / G x) + β) := by dsimp [b]; ring
      rw [heq]
      exact herr.trans (mul_le_mul_of_nonneg_right (le_abs_self E) hG.le)
    have hZ : HasDerivAt (fun s => (G s)⁻¹) z x := hdiff.hasDerivAt
    have hGd : HasDerivAt G ((ε * G x - b * G x ^ 2) / x) x := by
      have hh := hZ.inv (inv_ne_zero hG.ne')
      convert hh using 1
      · funext y
        simp
      · dsimp [b]
        field_simp [hx0.ne', show G x ≠ 0 from hG.ne']; ring
    have hLd : HasDerivAt L (b * G x / x) x := by
      have hlog := ((hasDerivAt_id x).div_const K.Rstar).log (div_ne_zero hx0.ne' hK0.ne')
      have hlogZ := hZ.log (inv_ne_zero hG.ne')
      have hh := (hlog.const_mul ε).add hlogZ
      convert hh using 1
      · rfl
      · change (x*z + ε / G x) * G x / x = ε * (1 / K.Rstar / (x / K.Rstar)) + z / (G x)⁻¹
        field_simp [hx0.ne', hK0.ne', show G x ≠ 0 from hG.ne']; ring
    refine ⟨b, V/x, hb, hG, (hw x hx').coupling.trans hgW, hLd, hGd, hV, ?_⟩
    have heq : x * (V/x) + b * G x / 3 = (V + 1/3 * β * G x) + (b-β)*G x/3 := by field_simp; ring
    rw [heq]
    refine (abs_add_le ..).trans ?_
    have hf1 : |V + 1/3 * β * G x| ≤ |D| * (G x ^ 2 + G x * (r/x)) :=
      hVe.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hf2 : |(b-β)*G x/3| ≤ |E| / 3 * G x ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hG, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
      have := mul_le_mul_of_nonneg_right hbβ hG.le
      linarith
    have hnon := mul_nonneg (abs_nonneg E) (mul_nonneg hG.le (div_nonneg hr0.le hx0.le))
    have hnon' : 0 ≤ G x ^ 2 + G x * (r/x) := by positivity
    dsimp [U]
    nlinarith only [hf1, hf2, hnon, hnon'])
  have hRlog := hLog R ⟨hr.trans hR, le_rfl⟩
  have hrlog := hLog r ⟨hr, hR⟩
  have hEllR : 0 < ell R := one_pos.trans_le (ell_one_le he ((le_div_iff₀ hK0).2 (by simpa using hr.trans hR)))
  have hEllr : 0 < ell r := one_pos.trans_le (ell_one_le he ((le_div_iff₀ hK0).2 (by simpa using hr)))
  have hAε := mul_nonneg hA he.le
  have hAε' : A*ε ≤ A := mul_le_of_le_one_right hA he1
  have hδL : |L R - L r - (Real.log (ell R) - Real.log (ell r))| ≤ 2*N :=
    abs_le.2 ⟨by linarith [(abs_le.1 hRlog).1, (abs_le.1 hrlog).2],
      by linarith [(abs_le.1 hRlog).2, (abs_le.1 hrlog).1]⟩
  have hcoef := mul_le_mul_of_nonneg_left (show L R - L r ≤ Real.log (ell R) - Real.log (ell r) + 2*N by linarith [(abs_le.1 hδL).2]) hAε
  have hcoef' := mul_le_mul_of_nonneg_right hAε' hN
  change |F R - F r + (L R - L r)/3| ≤ A*ε*(L R - L r) + U/d + U at hcomp
  have hcomp' : |F R - F r + (Real.log (ell R) - Real.log (ell r))/3| ≤
      A*ε*(Real.log (ell R) - Real.log (ell r)) + U/d + U + (2*A+2/3)*N :=
    abs_le.2 ⟨by linarith [(abs_le.1 hcomp).1, (abs_le.1 hδL).2],
      by linarith [(abs_le.1 hcomp).2, (abs_le.1 hδL).1]⟩
  obtain ⟨hθR, hχR, _⟩ := hD' R ⟨hR, le_rfl⟩
  obtain ⟨hθr, hχr, _⟩ := hD' r ⟨le_rfl, hR⟩
  obtain ⟨_, _, _, hθl, hθu⟩ := H_θ ε he.le heθ' g lam hf r r hr le_rfl
    (hw.mono (Icc_subset_Icc hr hR))
  rw [div_self hr0.ne', mul_one] at hθl
  rw [div_self hr0.ne', Real.one_rpow, mul_one] at hθu
  have hθinit := abs_log_bound hcθ hθl hθu
  have hχ := log_chi_ratio he10 hr0 hR0 hδ hχr hχR (hw r ⟨hr,hR⟩).mass (hw R ⟨hr.trans hR,le_rfl⟩).mass
  dsimp [F] at hcomp'
  rw [Real.log_div hθR.ne' hχR.ne', Real.log_div hθr.ne' hχr.ne'] at hcomp'
  have hlow : Real.log (response ε g lam R r) ≥
      -B + alphaExp ε * Real.log (R/r) + (-(1/3 : ℝ)-A*ε) * Real.log (ell R/ell r) := by
    rw [Real.log_div hEllR.ne' hEllr.ne']
    dsimp [B, Nθ, NY]
    linarith [(abs_le.1 hcomp').1, (abs_le.1 hχ).1, (abs_le.1 hθinit).1]
  have hupp : Real.log (response ε g lam R r) ≤
      B + alphaExp ε * Real.log (R/r) + (-(1/3 : ℝ)+A*ε) * Real.log (ell R/ell r) := by
    rw [Real.log_div hEllR.ne' hEllr.ne']
    dsimp [B, Nθ, NY]
    linarith [(abs_le.1 hcomp').2, (abs_le.1 hχ).2, (abs_le.1 hθinit).2]
  have hpow (z p : ℝ) : Real.exp (z + alphaExp ε * Real.log (R/r) + p*Real.log (ell R/ell r)) =
      Real.exp z * (R/r) ^ alphaExp ε * (ell R/ell r) ^ p := by
    rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos (div_pos hR0 hr0),
      Real.rpow_def_of_pos (div_pos hEllR hEllr), mul_comm (alphaExp ε), mul_comm p]
  have hlow' := Real.exp_le_exp.mpr hlow
  have hupp' := Real.exp_le_exp.mpr hupp
  rw [Real.exp_log hθR, hpow] at hlow'
  rw [Real.exp_log hθR, hpow] at hupp'
  exact ⟨(hsize R ⟨hr.trans hR,le_rfl⟩).1, (hsize R ⟨hr.trans hR,le_rfl⟩).2.1,
    (hsize R ⟨hr.trans hR,le_rfl⟩).2.2, hlow', hupp'⟩

end Phi44Eps.Proofs.Crossover
