module

public import SigmaModel.Proofs.Tilt.MicroscopicUpper.LogCumulant
public import SigmaModel.Proofs.Entropy.Stable.RectangleLog
public import SigmaModel.Proofs.Entropy.Rectangle.Bound
public import SigmaModel.Proofs.Entropy.Rectangle.Interpolation
public import SigmaModel.Statements.Entropy.Stable
public import SigmaModel.Proofs.Entropy.Roots.LogLimit

/-!
# The analytic part of `TiltMicroscopicUpper`

P2:L5261–5282. `Z0` and `W` are bounded centred variables and `Z z = Z0 + z W`. From a zero
free rectangle for `∫ exp (t Z z)`, real-rooted approximants on the imaginary segment,
sub-Gaussian bounds for real `z` and bounds for the cumulants of `Z z`, the logarithm of
`∫ exp (t (Z0 + W))` is at most its cumulant expansion through order `m`, up to
`C N t ^ (m + 1)`. The constants do not depend on the probability space.
-/

public section

open Finset Filter MeasureTheory
open scoped Topology

namespace SigmaModel.TiltMicroscopicUpper

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The joint cumulant of real variables, read in the complex numbers. -/
theorem jointCumulant_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → Ω → ℝ) :
    Bg.jointCumulant μ (fun i ω => (X i ω : ℂ)) = ((Bg.jointCumulant μ X : ℝ) : ℂ) := by
  unfold Bg.jointCumulant
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun π _ => ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_natCast, Complex.ofReal_prod, ← integral_complex_ofReal]

private theorem jointCumulant_one (f : Ω → ℂ) :
    Bg.jointCumulant μ (fun _ : Fin 1 => f) = ∫ ω, f ω ∂μ := by
  change Bg.Cumulants.subsetCumulant (fun b : Finset (Fin 1) => ∫ ω, ∏ _i ∈ b, f ω ∂μ)
    univ = _
  rw [univ_unique, Bg.Cumulants.subsetCumulant_singleton]
  simp

variable [IsProbabilityMeasure μ]

private theorem integrable_of_bdd {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ω, |f ω| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

/-- The cumulants of `Z0 + z W` are entire functions of `z`. -/
private theorem differentiable_cumulant {Z0 W : Ω → ℝ} (hZ0 : Measurable Z0)
    (hW : Measurable W) {B : ℝ} (hB : ∀ ω, |Z0 ω| ≤ B ∧ |W ω| ≤ B) (p : ℕ) :
    Differentiable ℂ fun z : ℂ =>
      Bg.jointCumulant μ (fun _ : Fin p => fun ω => (Z0 ω : ℂ) + z * W ω) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary Ω)).1
  have hmom (k : ℕ) : Differentiable ℂ fun z : ℂ => ∫ ω, ((Z0 ω : ℂ) + z * W ω) ^ k ∂μ := by
    have he : (fun z : ℂ => ∫ ω, ((Z0 ω : ℂ) + z * W ω) ^ k ∂μ) = fun z =>
        ∑ j ∈ range (k + 1), z ^ (k - j) *
          ((∫ ω, (Z0 ω : ℂ) ^ j * (W ω : ℂ) ^ (k - j) ∂μ) * (k.choose j : ℂ)) := by
      funext z
      have hint (j : ℕ) :
          Integrable (fun ω => (Z0 ω : ℂ) ^ j * (W ω : ℂ) ^ (k - j)) μ := by
        refine Integrable.of_bound (by fun_prop) (B ^ j * B ^ (k - j))
          (Eventually.of_forall fun ω => ?_)
        rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB ω).1 _)
          (pow_le_pow_left₀ (abs_nonneg _) (hB ω).2 _) (by positivity) (pow_nonneg hB0 _)
      have hpt (ω : Ω) : ((Z0 ω : ℂ) + z * W ω) ^ k = ∑ j ∈ range (k + 1),
          z ^ (k - j) * ((Z0 ω : ℂ) ^ j * (W ω : ℂ) ^ (k - j) * (k.choose j : ℂ)) := by
        rw [add_pow]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_pow]
        ring
      simp only [hpt]
      rw [integral_finsetSum _ fun j _ => ((hint j).mul_const _).const_mul _]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_mul_const]
    rw [he]
    fun_prop
  unfold Bg.jointCumulant
  refine Differentiable.fun_sum fun π _ => Differentiable.const_mul ?_ _
  refine Differentiable.fun_finsetProd fun b _ => ?_
  simp only [prod_const]
  exact hmom _

/-- The two-constants step, P2:L5282. -/
private theorem two_constants {ω' M t : ℝ} {l m : ℕ} (hω : 0 < ω') (hω1 : ω' < 1)
    (hM : 0 < M) (ht : 0 < t) (ht1 : t ≤ 1) (hl : (m : ℝ) ≤ 2 * l * ω') :
    (M * t ^ (2 * l + 2)) ^ ω' * (M * t ^ 2) ^ (1 - ω') ≤ M * t ^ (m + 1) := by
  have h1 : (t ^ (2 * l + 2)) ^ ω' = t ^ (((2 * l + 2 : ℕ) : ℝ) * ω') := by
    rw [← Real.rpow_natCast t, ← Real.rpow_mul ht.le]
  have h2 : (t ^ 2) ^ (1 - ω') = t ^ (((2 : ℕ) : ℝ) * (1 - ω')) := by
    rw [← Real.rpow_natCast t, ← Real.rpow_mul ht.le]
  have h3 : M ^ ω' * M ^ (1 - ω') = M := by
    rw [← Real.rpow_add hM, add_sub_cancel, Real.rpow_one]
  rw [Real.mul_rpow hM.le (pow_nonneg ht.le _), Real.mul_rpow hM.le (pow_nonneg ht.le _),
    mul_mul_mul_comm, h3, h1, h2, ← Real.rpow_add ht, ← Real.rpow_natCast t (m + 1)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_) hM.le
  push_cast
  nlinarith

/-- Splitting the sum of orders through `2 l` at order `m`, P2:L5282. -/
private theorem truncate {t B : ℝ} {m l : ℕ} (ht : 0 < t) (ht1 : t ≤ 1) (hml : m ≤ 2 * l)
    (hB : 0 ≤ B) (c : ℕ → ℝ) (hc : ∀ p ∈ Icc 1 (2 * l), |c p| ≤ B) :
    ∑ p ∈ Icc 1 (2 * l), t ^ p / (p.factorial : ℝ) * c p ≤
      (∑ p ∈ Icc 1 m, t ^ p / (p.factorial : ℝ) * c p) + 2 * l * B * t ^ (m + 1) := by
  have hsub : Icc 1 m ⊆ Icc 1 (2 * l) := Icc_subset_Icc_right hml
  rw [← sum_sdiff hsub, add_comm]
  refine add_le_add le_rfl ?_
  have hterm : ∀ p ∈ Icc 1 (2 * l) \ Icc 1 m,
      t ^ p / (p.factorial : ℝ) * c p ≤ B * t ^ (m + 1) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sdiff.1 hp
    have hmp : m + 1 ≤ p := by
      rw [mem_Icc] at hp1 hp2
      omega
    have hfac : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
    have htp : t ^ p / (p.factorial : ℝ) ≤ t ^ (m + 1) :=
      (div_le_self (pow_nonneg ht.le _) hfac).trans (pow_le_pow_of_le_one ht.le ht1 hmp)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t ^ p / (p.factorial : ℝ) by positivity), mul_comm B]
    exact mul_le_mul htp (hc p hp1) (abs_nonneg _) (pow_nonneg ht.le _)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB (pow_nonneg ht.le _))
  have h := card_le_card (sdiff_subset (s := Icc 1 (2 * l)) (t := Icc 1 m))
  rw [Nat.card_Icc] at h
  exact_mod_cast (show (Icc 1 (2 * l) \ Icc 1 m).card ≤ 2 * l by omega)

/-- The cumulant expansion with remainder, P2:L5261–5282, for an abstract pair of centred
bounded variables. -/
theorem log_mgf_le_cumulants (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    ∃ l : ℕ, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z0 W : Ω → ℝ), Measurable Z0 → Measurable W →
    ∀ B : ℝ, (∀ ω, |Z0 ω| ≤ B ∧ |W ω| ≤ B) → ∫ ω, Z0 ω ∂μ = 0 → ∫ ω, W ω ∂μ = 0 →
    ∀ N t : ℝ, 0 < N → 0 < t → t ≤ 1 →
    (∀ z : ℂ, -1 < z.re → z.re < 3 → |z.im| < 3 * δ →
      ∫ ω, Complex.exp (t * ((Z0 ω : ℂ) + z * W ω)) ∂μ ≠ 0) →
    (∀ p ∈ Icc 1 (2 * l + 2), ∀ z : ℂ, ‖z‖ ≤ 6 →
      ‖Bg.jointCumulant μ (fun _ : Fin p => fun ω => (Z0 ω : ℂ) + z * W ω)‖ ≤ K * N) →
    (∀ y : ℝ, |y| ≤ δ → ∃ P : ℕ → Polynomial ℝ,
      (∀ j, (P j).eval 0 = 1 ∧
        (∀ z : ℂ, Polynomial.aeval (-z) (P j) = Polynomial.aeval z (P j)) ∧
        ∀ z : ℂ, Polynomial.aeval z (P j) = 0 → z.im = 0) ∧
      TendstoLocallyUniformly (fun j z => Polynomial.aeval z (P j))
        (fun s : ℂ => ∫ ω, Complex.exp (Complex.I * s * ((Z0 ω : ℂ) + Complex.I * y * W ω))
          ∂μ) atTop) →
    (∀ x : ℝ, -1 < x → x < 3 →
      Real.log (∫ ω, Real.exp (t * (Z0 ω + x * W ω)) ∂μ) ≤ K * N * t ^ 2) →
    Real.log (∫ ω, Real.exp (t * (Z0 ω + W ω)) ∂μ) ≤
      (∑ p ∈ Icc 1 m, t ^ p / (p.factorial : ℝ) *
        Bg.jointCumulant μ (fun _ : Fin p => fun ω => Z0 ω + W ω)) +
      C * N * t ^ (m + 1) := by
  obtain ⟨ω', hω, hω1, hinter⟩ := EntropyRectangleInterpolation.proof δ hδ
  obtain ⟨Cb, hCb, hbound⟩ := EntropyRectangleBound.proof δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) / (2 * ω'))
  obtain ⟨l, hml, hlω⟩ : ∃ l : ℕ, m ≤ 2 * l ∧ (m : ℝ) ≤ 2 * l * ω' := by
    refine ⟨m + k, by omega, ?_⟩
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ω')).1 hk
    have h' : (0 : ℝ) ≤ 2 * m * ω' := by positivity
    push_cast
    nlinarith
  refine ⟨l, fun K hK => ?_⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = Cb * K + 2 * l * K + K + 1 := ⟨_, rfl⟩
  have hCbK : 0 ≤ Cb * K := mul_nonneg hCb.le hK
  have hlK : (0 : ℝ) ≤ 2 * l * K := by positivity
  have hM : 0 < M := by linarith
  refine ⟨M + 2 * l * K, by linarith, ?_⟩
  intro Ω _ μ _ Z0 W hZ0 hW B hB h0 h1 N t hN ht ht1 hnz hcum happ hreal
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary Ω)).1
  let H : ℂ → ℂ := fun z => ∫ ω, Complex.exp (t * ((Z0 ω : ℂ) + z * W ω)) ∂μ
  let U : Set ℂ := {z | -1 < z.re ∧ z.re < 3 ∧ |z.im| < 3 * δ}
  let κ : ℕ → ℂ → ℂ := fun p z =>
    Bg.jointCumulant μ (fun _ : Fin p => fun ω => (Z0 ω : ℂ) + z * W ω)
  -- the transform of a real field
  have hHreal (x : ℝ) : H x = ((∫ ω, Real.exp (t * (Z0 ω + x * W ω)) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    push_cast
    rfl
  have hexpint (x : ℝ) : Integrable (fun ω => Real.exp (t * (Z0 ω + x * W ω))) μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (t * (B + |x| * B)))
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans (hB ω).1) ?_) ht.le
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB ω).2 (abs_nonneg _)
  have hHdiff : Differentiable ℂ H := by
    have he : H = fun z => ∫ ω, Complex.exp ((t : ℂ) * Z0 ω) *
        Complex.exp (z * ((t : ℂ) * W ω)) ∂μ := by
      funext z
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [he]
    intro z
    refine (hasDerivAt_weighted_transform μ (Y := fun ω => (t : ℂ) * W ω)
      (g := fun ω => Complex.exp ((t : ℂ) * Z0 ω)) (by fun_prop) (by fun_prop)
      (M := t * B) (B := Real.exp (t * B)) (fun ω => ?_) (fun ω => ?_) z).differentiableAt
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (hB ω).2 ht.le
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB ω).1) ht.le
  have hzero : ∫ ω, Real.exp (t * Z0 ω) ∂μ = ∫ ω, Real.exp (t * (Z0 ω + 0 * W ω)) ∂μ := by
    simp
  have hone : 1 ≤ ∫ ω, Real.exp (t * (Z0 ω + 0 * W ω)) ∂μ := by
    have hi : Integrable (fun ω => t * Z0 ω + 1) μ :=
      ((integrable_of_bdd μ hZ0 fun ω => (hB ω).1).const_mul t).add (integrable_const 1)
    have h := integral_mono hi (hexpint 0) fun ω => by
      simpa using Real.add_one_le_exp (t * Z0 ω)
    rwa [integral_add ((integrable_of_bdd μ hZ0 fun ω => (hB ω).1).const_mul t)
      (integrable_const 1), integral_const_mul, h0, mul_zero, zero_add, integral_const,
      probReal_univ, one_smul] at h
  have hH0 : H 0 = ((∫ ω, Real.exp (t * (Z0 ω + 0 * W ω)) ∂μ : ℝ) : ℂ) := by
    simpa using hHreal 0
  obtain ⟨G, hG, hexpG, hG0, hGim⟩ := EntropyRectangleLog.proof δ hδ H
    hHdiff.differentiableOn (fun z hz => hnz z hz.1 hz.2.1 hz.2.2)
    (by rw [hH0, Complex.ofReal_re]) (by rw [hH0, Complex.ofReal_re]; linarith)
  have hGre (z : ℂ) (hz : z ∈ U) : (G z).re = Real.log ‖H z‖ := by
    rw [← hexpG z hz, Complex.norm_exp, Real.log_exp]
  -- bound by `t ^ 2` for the logarithm, P2:L5280
  have hGbound (z : ℂ) (hz0 : 0 ≤ z.re) (hz2 : z.re ≤ 2) (hzi : |z.im| ≤ δ) :
      ‖G z / (N : ℂ)‖ ≤ Cb * (K * t ^ 2) := by
    refine hbound (fun z => G z / (N : ℂ)) (K * t ^ 2) (by positivity) (hG.div_const _)
      (fun w hw => ?_) ?_ ?_ z hz0 hz2 hzi
    · rw [Complex.div_ofReal_re, div_le_iff₀ hN, hGre w hw]
      have hle : ‖H w‖ ≤ ∫ ω, Real.exp (t * (Z0 ω + w.re * W ω)) ∂μ := by
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun ω => ?_))
        dsimp only
        rw [Complex.norm_exp]
        simp
      refine (Real.log_le_log (norm_pos_iff.2 (hnz w hw.1 hw.2.1 hw.2.2)) hle).trans ?_
      exact (hreal w.re hw.1 hw.2.1).trans_eq (by ring)
    · rw [Complex.div_ofReal_im, hG0, Complex.ofReal_im, zero_div]
    · rw [Complex.div_ofReal_re, hG0, Complex.ofReal_re]
      refine div_nonneg (Real.log_nonneg ?_) hN.le
      rwa [hH0, Complex.ofReal_re]
  let R : ℂ → ℂ := fun z =>
    G z / (N : ℂ) - ∑ p ∈ Icc 1 (2 * l), κ p z * ((t ^ p / (p.factorial : ℝ) / N : ℝ) : ℂ)
  have hκ1 (z : ℂ) : κ 1 z = 0 := by
    have e0 : Integrable (fun ω => (Z0 ω : ℂ)) μ :=
      (integrable_of_bdd μ hZ0 fun ω => (hB ω).1).ofReal
    have e1 : Integrable (fun ω => z * (W ω : ℂ)) μ :=
      (integrable_of_bdd μ hW fun ω => (hB ω).2).ofReal.const_mul z
    change Bg.jointCumulant μ (fun _ : Fin 1 => fun ω => (Z0 ω : ℂ) + z * W ω) = 0
    rw [jointCumulant_one, integral_add e0 e1, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, h0, h1]
    simp
  have hterm (z : ℂ) (hz : ‖z‖ ≤ 6) (p : ℕ) (hp : p ∈ Icc 1 (2 * l)) :
      ‖κ p z * ((t ^ p / (p.factorial : ℝ) / N : ℝ) : ℂ)‖ ≤ K * t ^ 2 := by
    rw [mem_Icc] at hp
    obtain rfl | hp2 : p = 1 ∨ 2 ≤ p := by omega
    · rw [hκ1, zero_mul, norm_zero]
      positivity
    have hfac : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htp : t ^ p / (p.factorial : ℝ) ≤ t ^ 2 :=
      (div_le_self (pow_nonneg ht.le _) hfac).trans (pow_le_pow_of_le_one ht.le ht1 hp2)
    refine (mul_le_mul (hcum p (mem_Icc.2 ⟨hp.1, by omega⟩) z hz)
      (div_le_div_of_nonneg_right htp hN.le) (by positivity) (mul_nonneg hK hN.le)).trans_eq ?_
    field_simp
  have hrect (z : ℂ) (hz0 : 0 ≤ z.re) (hz2 : z.re ≤ 2) (hzi : |z.im| ≤ δ) :
      ‖R z‖ ≤ M * t ^ 2 := by
    have hz : ‖z‖ ≤ 6 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_nonneg hz0]
      linarith
    have hsum : ‖∑ p ∈ Icc 1 (2 * l), κ p z * ((t ^ p / (p.factorial : ℝ) / N : ℝ) : ℂ)‖ ≤
        2 * l * K * t ^ 2 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (hterm z hz)).trans_eq ?_)
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show 2 * l + 1 - 1 = 2 * l by omega]
      push_cast
      ring
    refine (norm_sub_le _ _).trans ((add_le_add (hGbound z hz0 hz2 hzi) hsum).trans ?_)
    have h : 0 ≤ (K + 1) * t ^ 2 := by positivity
    have e : M * t ^ 2 = Cb * (K * t ^ 2) + 2 * l * K * t ^ 2 + (K + 1) * t ^ 2 := by
      rw [hMdef]
      ring
    linarith
  -- the estimate on the imaginary segment, P2:L5268–5274
  have himag (y : ℝ) (hy : |y| ≤ δ) :
      (H (y * Complex.I) = (H (y * Complex.I)).re ∧ 0 < (H (y * Complex.I)).re) ∧
      (∀ p, 0 < p → (κ p (y * Complex.I)).im = 0) ∧
      |Real.log (H (y * Complex.I)).re -
        ∑ p ∈ Icc 1 (2 * l), t ^ p / (p.factorial : ℝ) * (κ p (y * Complex.I)).re| ≤
          K * N * t ^ (2 * l + 2) := by
    obtain ⟨P, hP, hlim⟩ := happ y hy
    let Y : Ω → ℂ := fun ω => (Z0 ω : ℂ) + (y * Complex.I) * W ω
    let F : ℂ → ℂ := fun s => ∫ ω, Complex.exp (Complex.I * s *
      ((Z0 ω : ℂ) + Complex.I * y * W ω)) ∂μ
    have hF (s : ℂ) : F (-Complex.I * s) = ∫ ω, Complex.exp (s * Y ω) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only [Y]
      congr 1
      linear_combination (-(s * ((Z0 ω : ℂ) + Complex.I * y * W ω))) * Complex.I_mul_I
    have hFt : F (-Complex.I * t) = H (y * Complex.I) := hF t
    obtain ⟨hre, hpos, _, htay⟩ := EntropyRootLogLimit.proof P F hP hlim
    have hY : Measurable Y := by fun_prop
    have hYb (ω : Ω) : ‖Y ω‖ ≤ B + δ * B := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real]
        exact (hB ω).1
      · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        exact mul_le_mul hy (hB ω).2 (norm_nonneg _) hδ.le
    have hder (p : ℕ) (hp : 0 < p) :
        iteratedDeriv p (fun z => Complex.log (F (-Complex.I * z))) 0 = κ p (y * Complex.I) := by
      simp only [hF]
      exact iteratedDeriv_log_transform μ hY hYb p hp
    have hd0 : iteratedDeriv 0 (fun z => Complex.log (F (-Complex.I * z))) 0 = 0 := by
      simp only [iteratedDeriv_zero, hF]
      simp
    refine ⟨?_, fun p hp => ?_, ?_⟩
    · have h := hpos t
      rw [hFt] at h
      exact ⟨h.1, lt_of_lt_of_le one_pos h.2⟩
    · rw [← hder p hp]
      exact hre p
    have h := htay l t
    rw [hFt] at h
    have hsum : ∑ p ∈ range (2 * l + 1),
          (iteratedDeriv p (fun z => Complex.log (F (-Complex.I * z))) 0).re * t ^ p /
            (p.factorial : ℝ) =
        ∑ p ∈ Icc 1 (2 * l), t ^ p / (p.factorial : ℝ) * (κ p (y * Complex.I)).re := by
      have hI : (range (2 * l + 1)).erase 0 = Icc 1 (2 * l) := by
        ext p
        simp only [mem_erase, mem_range, mem_Icc]
        omega
      rw [← sum_erase (range (2 * l + 1)) (a := 0) (by rw [hd0]; simp), hI]
      refine sum_congr rfl fun p hp => ?_
      rw [hder p (mem_Icc.1 hp).1]
      ring
    rw [hsum, hder _ (Nat.succ_pos _)] at h
    refine h.trans ?_
    have hfac : (1 : ℝ) ≤ ((2 * l + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    refine (div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg ht.le _)) hfac).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht.le _))
    refine (Complex.abs_re_le_norm _).trans
      (hcum _ (mem_Icc.2 ⟨by omega, le_rfl⟩) _ ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    linarith
  have hGseg := hGim fun y hy => (himag y hy).1
  have hedge (y : ℝ) (hy : |y| ≤ δ) : ‖R (y * Complex.I)‖ ≤ M * t ^ (2 * l + 2) := by
    obtain ⟨_, hre, h⟩ := himag y hy
    have he : R (y * Complex.I) = (((Real.log (H (y * Complex.I)).re -
        ∑ p ∈ Icc 1 (2 * l), t ^ p / (p.factorial : ℝ) * (κ p (y * Complex.I)).re) / N : ℝ)
          : ℂ) := by
      dsimp only [R]
      rw [hGseg y hy, Complex.ofReal_div, Complex.ofReal_sub, sub_div]
      congr 1
      rw [Complex.ofReal_sum, sum_div]
      refine sum_congr rfl fun p hp => ?_
      have hκ : κ p (y * Complex.I) = ((κ p (y * Complex.I)).re : ℂ) :=
        Complex.ext (Complex.ofReal_re _).symm
          ((hre p (mem_Icc.1 hp).1).trans (Complex.ofReal_im _).symm)
      conv_lhs => rw [hκ]
      push_cast
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine h.trans ?_
    have hKM : K ≤ M := by linarith
    exact (mul_right_comm _ _ _).trans_le (by gcongr)
  have hRdiff : DifferentiableOn ℂ R U := by
    refine (hG.div_const _).sub (DifferentiableOn.fun_sum fun p _ => ?_)
    exact ((differentiable_cumulant μ hZ0 hW hB p).mul_const _).differentiableOn
  have hK1 : {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ δ} ⊆ U := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hR1 : ‖R 1‖ ≤ M * t ^ (m + 1) := by
    refine (hinter R (M * t ^ (2 * l + 2)) (M * t ^ 2) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by omega)) hM.le)
      (hRdiff.mono fun z hz => hK1 ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
      (hRdiff.continuousOn.mono hK1) (fun z hz => hrect z hz.1 hz.2.1 hz.2.2) hedge).trans
      (two_constants hω hω1 hM ht ht1 hlω)
  -- conclusion at `z = 1`
  have h1U : (1 : ℂ) ∈ U := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    simpa using hδ
  have hc (p : ℕ) : κ p 1 =
      ((Bg.jointCumulant μ (fun _ : Fin p => fun ω => Z0 ω + W ω) : ℝ) : ℂ) := by
    rw [← jointCumulant_ofReal]
    change Bg.jointCumulant μ _ = _
    congr 1
    funext _ ω
    push_cast
    ring
  have hlog : (G 1).re = Real.log (∫ ω, Real.exp (t * (Z0 ω + W ω)) ∂μ) := by
    have h := hHreal 1
    simp only [Complex.ofReal_one, one_mul] at h
    rw [hGre 1 h1U, h, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
  have hsplit : Real.log (∫ ω, Real.exp (t * (Z0 ω + W ω)) ∂μ) = N * (R 1).re +
      ∑ p ∈ Icc 1 (2 * l), t ^ p / (p.factorial : ℝ) *
        Bg.jointCumulant μ (fun _ : Fin p => fun ω => Z0 ω + W ω) := by
    have hre : (R 1).re = (G 1).re / N - ∑ p ∈ Icc 1 (2 * l),
        Bg.jointCumulant μ (fun _ : Fin p => fun ω => Z0 ω + W ω) *
          (t ^ p / (p.factorial : ℝ) / N) := by
      dsimp only [R]
      rw [Complex.sub_re, Complex.div_ofReal_re, Complex.re_sum]
      refine congrArg _ (sum_congr rfl fun p _ => ?_)
      rw [hc, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre, hlog, mul_sub, mul_div_cancel₀ _ hN.ne', mul_sum, sub_add, ← sum_sub_distrib,
      sum_eq_zero fun p _ => ?_, sub_zero]
    field_simp
    ring
  have htail := truncate (B := K * N) ht ht1 hml (mul_nonneg hK hN.le)
    (fun p => Bg.jointCumulant μ (fun _ : Fin p => fun ω => Z0 ω + W ω)) (fun p hp => by
      have h := hcum p (mem_Icc.2 ⟨(mem_Icc.1 hp).1, le_trans (mem_Icc.1 hp).2 (by omega)⟩) 1
        (by norm_num)
      change ‖κ p 1‖ ≤ K * N at h
      rwa [hc, Complex.norm_real, Real.norm_eq_abs] at h)
  have hR : N * (R 1).re ≤ N * (M * t ^ (m + 1)) :=
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hR1) hN.le
  have e : (M + 2 * l * K) * N * t ^ (m + 1) =
      N * (M * t ^ (m + 1)) + 2 * l * (K * N) * t ^ (m + 1) := by ring
  rw [hsplit]
  linarith

end SigmaModel.TiltMicroscopicUpper
