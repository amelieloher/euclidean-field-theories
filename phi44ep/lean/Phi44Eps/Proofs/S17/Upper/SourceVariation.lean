module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S16.FirstMoment.SpinMean
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S15.GoodTori.Source
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Size.TorusHeat

/-! # The source-dependent covariance term at long lengths

Paper lines 7452–7455. Weighted Cauchy–Schwarz and symmetry of the
covariance difference turn the two row factors into a size weight of
power seventeen at the site of the fixed test vector.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

variable {M : ObsModel}

private theorem sqrt_log_le {t : ℝ} (ht : 0 ≤ t) : √(Real.log (Real.exp 1 + t)) ≤ 1 + t := by
  have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have harg : Real.exp 1 + t ≤ Real.exp 1 * (1 + t) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hexp) ht]
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1 + t) harg
  rw [Real.log_mul (Real.exp_ne_zero _) (by positivity : 1 + t ≠ 0), Real.log_exp] at hlog
  have hlinear := Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [hlog, hlinear, ht, sq_nonneg t]⟩

/-- The good-torus source estimate in the observation size. -/
theorem covariance_source_row {K : GoodTorusConstants} {Rs εs gbar Rmax : ℝ}
    (hM : ObsSetting K Rs εs gbar Rmax M) (ha : M.IsAdmissible) {s : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ Rmax) (q : M.Fld) (x : TorusSite M.N) (p : ℕ) :
    ∑ y, (1 + torusNorm (x - y) / s) ^ p * (M.cov (.ofReal s) x y - M.covAt (.ofReal s) q x y) ≤
      K.Ck p * gbar * s ^ M.α * M.size s x q ^ 8 := by
  have hs0 := ha.s₀_pos.trans hs
  have h1 := hM.good.source_first s ⟨hM.Rstar_le.trans hs.le, hsR⟩ q x p
  have hsize := (obsSizeShift M.N M.ε s q x x hs0).2
  have hamp : 0 ≤ 1 + torusSourceAmplitude M.N M.ε s x q := by
    have := GoodTori.torusSourceAmplitude_nonneg (ε := M.ε) hs0 x q
    linarith
  have e (q : M.Fld) : M.covAt (.ofReal s) q = fieldCov (torusCutLaw M.N M.ε M.g M.lam s q) := by
    rw [ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hs0]
  have h2 (y : TorusSite M.N) : |M.cov (.ofReal s) x y - M.covAt (.ofReal s) q x y| = M.cov (.ofReal s) x y - M.covAt (.ofReal s) q x y :=
    abs_of_nonneg (sub_nonneg.mpr (FirstMoment.covAt_bounds ha hs0 q x y).2)
  calc
    _ = ∑ y, (1 + torusNorm (x - y) / s) ^ p * |M.cov (.ofReal s) x y - M.covAt (.ofReal s) q x y| := by
      exact sum_congr rfl fun y _ => by rw [h2]
    _ ≤ _ := ?_
  rw [ObsModel.cov, e, e]
  refine h1.trans ?_
  calc _ ≤ (K.Ck p * gbar) * s ^ M.α * (1 + torusSourceAmplitude M.N M.ε s x q) ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM.coupling_le s hs.le) (K.Ck_pos p).le) (Real.rpow_nonneg hs0.le _)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hamp hsize 8) (mul_nonneg (mul_nonneg (K.Ck_pos p).le hM.gbar_pos.le) (Real.rpow_nonneg hs0.le _))

/-- The deterministic estimate before taking the expectation in line
7454. The factor involving the source has moved to the test site. -/
theorem source_variation {K : GoodTorusConstants} {Rs εs gbar Rmax : ℝ}
    (hM : ObsSetting K Rs εs gbar Rmax M) (ha : M.IsAdmissible) {s R : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ R) (hR : R ≤ Rmax) (q v : M.Fld) (x₀ : TorusSite M.N) :
    let B := M.cov (.ofReal s) - M.covAt (.ofReal s) q
    ∑ x, (1 + torusNorm (x - x₀) / R) ^ 8 * M.size s x q * (B *ᵥ v) x ^ 2 ≤
      K.Ck 0 * K.Ck 17 * gbar ^ 2 * s ^ (2 * M.α) *
        ∑ y, (1 + torusNorm (y - x₀) / R) ^ 8 * M.size s y q ^ 17 * v y ^ 2 := by
  dsimp only
  let B := M.cov (.ofReal s) - M.covAt (.ofReal s) q
  let w (x : TorusSite M.N) := 1 + torusNorm (x - x₀) / R
  let σ (x : TorusSite M.N) := M.size s x q
  let W (x y : TorusSite M.N) := 1 + torusNorm (x - y) / s
  let C0 := K.Ck 0 * gbar * s ^ M.α
  let C17 := K.Ck 17 * gbar * s ^ M.α
  have hs0 := ha.s₀_pos.trans hs
  have hR0 := hs0.trans_le hsR
  have hB (x y : TorusSite M.N) : 0 ≤ B x y := sub_nonneg.mpr (FirstMoment.covAt_bounds ha hs0 q x y).2
  have hsym (x y : TorusSite M.N) : B x y = B y x := by
    change M.cov (.ofReal s) x y - M.covAt (.ofReal s) q x y = M.cov (.ofReal s) y x - M.covAt (.ofReal s) q y x
    exact congrArg₂ (· - ·) (covariance_comm (fun φ : M.Fld => φ x) (fun φ => φ y)) (covariance_comm (fun φ : M.Fld => φ x) (fun φ => φ y))
  have hσ (x : TorusSite M.N) : 0 ≤ σ x := zero_le_one.trans (one_le_obsSize hs0.le x q)
  have hw (x : TorusSite M.N) : 0 ≤ w x := add_nonneg zero_le_one (div_nonneg (FiniteSet.torusNorm_nonneg _) hR0.le)
  have hW (x y : TorusSite M.N) : 0 ≤ W x y := add_nonneg zero_le_one (div_nonneg (FiniteSet.torusNorm_nonneg _) hs0.le)
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg (K.Ck_pos 0).le hM.gbar_pos.le) (Real.rpow_nonneg hs0.le _)
  have hC17 : 0 ≤ C17 := mul_nonneg (mul_nonneg (K.Ck_pos 17).le hM.gbar_pos.le) (Real.rpow_nonneg hs0.le _)
  have hrow0 (x : TorusSite M.N) : ∑ y, B x y ≤ C0 * σ x ^ 8 := by
    simpa only [B, Matrix.sub_apply, pow_zero, one_mul, C0, σ] using covariance_source_row hM ha hs (hsR.trans hR) q x 0
  have hrow17 (y : TorusSite M.N) : ∑ x, W x y ^ 17 * B x y ≤ C17 * σ y ^ 8 := by
    have e (x : TorusSite M.N) : W x y = W y x := by dsimp [W]; rw [← neg_sub y x, ObsSize.torusNorm_neg]
    calc _ = ∑ x, W y x ^ 17 * B y x := sum_congr rfl fun x _ => by rw [e x, hsym x y]
      _ ≤ _ := covariance_source_row hM ha hs (hsR.trans hR) q y 17
  have hspace (x y : TorusSite M.N) : w x ≤ W x y * w y := by
    have ht := FiniteSet.torusNorm_add_le (x - y) (y - x₀)
    rw [show x - y + (y - x₀) = x - x₀ by abel] at ht
    have hdist := div_le_div_of_nonneg_right ht hR0.le
    rw [add_div] at hdist
    have hratio := div_le_div_of_nonneg_left (FiniteSet.torusNorm_nonneg (x - y)) hs0 hsR
    dsimp [w, W]
    nlinarith only [hdist, hratio, mul_nonneg (div_nonneg (FiniteSet.torusNorm_nonneg (x - y)) hs0.le) (div_nonneg (FiniteSet.torusNorm_nonneg (y - x₀)) hR0.le)]
  have hshift (x y : TorusSite M.N) : σ x ≤ W x y * σ y := by
    have h := (obsSizeShift M.N M.ε s q x y hs0).1
    exact h.trans (mul_le_mul_of_nonneg_right (sqrt_log_le (div_nonneg (FiniteSet.torusNorm_nonneg _) hs0.le)) (hσ y))
  have hpoint (x : TorusSite M.N) : (B *ᵥ v) x ^ 2 ≤ (C0 * σ x ^ 8) * ∑ y, B x y * v y ^ 2 := by
    have h : (B *ᵥ v) x ^ 2 ≤ (∑ y, B x y) * ∑ y, B x y * v y ^ 2 := by
      rw [Matrix.mulVec, dotProduct]
      exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hB x y) (fun y _ => mul_nonneg (hB x y) (sq_nonneg _)) (fun y _ => by ring_nf; exact le_rfl)
    exact h.trans (mul_le_mul_of_nonneg_right (hrow0 x) (sum_nonneg fun y _ => mul_nonneg (hB x y) (sq_nonneg _)))
  change ∑ x, w x ^ 8 * σ x * (B *ᵥ v) x ^ 2 ≤ _
  calc
    _ ≤ ∑ x, w x ^ 8 * σ x * ((C0 * σ x ^ 8) * ∑ y, B x y * v y ^ 2) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (mul_nonneg (pow_nonneg (hw x) _) (hσ x))
    _ = C0 * ∑ y, ∑ x, w x ^ 8 * σ x ^ 9 * B x y * v y ^ 2 := by
      calc _ = ∑ x, ∑ y, C0 * (w x ^ 8 * σ x ^ 9 * B x y * v y ^ 2) := by
            simp only [mul_sum]
            exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
        _ = _ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ C0 * ∑ y, ∑ x, (w y ^ 8 * σ y ^ 9 * v y ^ 2) * (W x y ^ 17 * B x y) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
      have h := mul_le_mul (pow_le_pow_left₀ (hw x) (hspace x y) 8) (pow_le_pow_left₀ (hσ x) (hshift x y) 9) (pow_nonneg (hσ x) _) (pow_nonneg (mul_nonneg (hW x y) (hw y)) _)
      calc _ ≤ ((W x y * w y) ^ 8 * (W x y * σ y) ^ 9) * B x y * v y ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hB x y)) (sq_nonneg _)
        _ = _ := by ring
    _ ≤ C0 * ∑ y, (w y ^ 8 * σ y ^ 9 * v y ^ 2) * (C17 * σ y ^ 8) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow17 y) (mul_nonneg (mul_nonneg (pow_nonneg (hw y) _) (pow_nonneg (hσ y) _)) (sq_nonneg _))
    _ = _ := by
      change _ = _ * ∑ y, w y ^ 8 * σ y ^ 17 * v y ^ 2
      rw [show s ^ (2 * M.α) = (s ^ M.α) ^ 2 by rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; push_cast; ring]
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by dsimp [C0, C17]; ring

/-- The expected source-variation square (7454), before applying the
additional smoothing kernel. The local size moments are supplied by
Lemma 16.2(i), with the source at the cell centre of size at most `Λ`. -/
theorem source_variation_weighted {K : GoodTorusConstants} {Rs εs gbar Rmax : ℝ}
    (hM : ObsSetting K Rs εs gbar Rmax M) (ha : M.IsAdmissible) {s R c D : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ R) (hR : R ≤ Rmax) (hc : 0 < c) (hD : 0 ≤ D)
    (h v : M.Fld) (x₀ : TorusSite M.N)
    (hMoment : ∀ y, Integrable (fun q => M.size s y q ^ 17) (M.obsLaw s (.ofReal R) h) ∧
      ∫ q, M.size s y q ^ 17 ∂M.obsLaw s (.ofReal R) h ≤ D * (1 + torusNorm (y - x₀) / R) ^ 17) :
    M.weightedSq R h x₀ s (fun q => (M.cov (.ofReal s) - M.covAt (.ofReal s) q) *ᵥ v) ≤
      ENNReal.ofReal (K.Ck 0 * K.Ck 17 * gbar ^ 2 * s ^ (2 * M.α) * D * (max 1 (100 / c)) ^ 25 * starNormSq (c / 8) R x₀ v) := by
  let w (y : TorusSite M.N) := 1 + torusNorm (y - x₀) / R
  let A := max 1 (100 / c)
  let C := K.Ck 0 * K.Ck 17 * gbar ^ 2 * s ^ (2 * M.α)
  let F (q : M.Fld) := ∑ y, w y ^ 8 * M.size s y q ^ 17 * v y ^ 2
  let μ := M.obsLaw s (.ofReal R) h
  have hs0 := ha.s₀_pos.trans hs
  have hR0 := hs0.trans_le hsR
  have hA : 1 ≤ A := le_max_left _ _
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (K.Ck_pos 0).le (K.Ck_pos 17).le) (sq_nonneg _)) (Real.rpow_nonneg hs0.le _)
  have hw (y : TorusSite M.N) : 0 ≤ w y := add_nonneg zero_le_one (div_nonneg (FiniteSet.torusNorm_nonneg _) hR0.le)
  have hpoly (y : TorusSite M.N) : w y ^ 25 ≤ A ^ 25 * Real.exp (2 * (c / 8) * torusNorm (y - x₀) / R) := by
    let t := torusNorm (y - x₀) / R
    have ht : 0 ≤ t := div_nonneg (FiniteSet.torusNorm_nonneg _) hR0.le
    have hAc : 1 ≤ A * (c / 100) := by
      calc 1 = (100 / c) * (c / 100) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hp : w y ≤ A * Real.exp (c * t / 100) := by
      calc w y = 1 + t := rfl
        _ ≤ A * (1 + c * t / 100) := by nlinarith only [hA, mul_le_mul_of_nonneg_right hAc ht]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (c * t / 100)) (zero_le_one.trans hA)
    calc _ ≤ (A * Real.exp (c * t / 100)) ^ 25 := pow_le_pow_left₀ (hw y) hp _
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; dsimp [t]; congr 2; ring
  have hi : Integrable F μ := integrable_finsetSum _ fun y _ => ((hMoment y).1.const_mul (w y ^ 8)).mul_const (v y ^ 2)
  have hnon (q : M.Fld) : 0 ≤ F q := sum_nonneg fun y _ => mul_nonneg (mul_nonneg (pow_nonneg (hw y) _) (pow_nonneg (zero_le_one.trans (one_le_obsSize hs0.le y q)) _)) (sq_nonneg _)
  have e : ∫ q, F q ∂μ = ∑ y, w y ^ 8 * (∫ q, M.size s y q ^ 17 ∂μ) * v y ^ 2 := by
    unfold F
    rw [integral_finsetSum _ fun y _ => ((hMoment y).1.const_mul (w y ^ 8)).mul_const (v y ^ 2)]
    exact sum_congr rfl fun y _ => by rw [integral_mul_const, integral_const_mul]
  have hFin : ∫ q, F q ∂μ ≤ D * A ^ 25 * starNormSq (c / 8) R x₀ v := by
    rw [e, starNormSq, mul_sum]
    refine sum_le_sum fun y _ => ?_
    calc _ ≤ w y ^ 8 * (D * w y ^ 17) * v y ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMoment y).2 (pow_nonneg (hw y) _)) (sq_nonneg _)
      _ = D * w y ^ 25 * v y ^ 2 := by ring
      _ ≤ D * A ^ 25 * (Real.exp (2 * (c / 8) * torusNorm (y - x₀) / R) * v y ^ 2) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly y) hD) (sq_nonneg (v y))
        exact h.trans_eq (by ring)
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal (C * F q) ∂μ := lintegral_mono fun q => ENNReal.ofReal_le_ofReal (source_variation hM ha hs hsR hR q v x₀)
    _ = ENNReal.ofReal (C * ∫ q, F q ∂μ) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul C) (.of_forall fun q => mul_nonneg hC (hnon q)), integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hFin hC).trans_eq (by dsimp [C, A]; ring))

end Phi44Eps.Proofs.Upper
