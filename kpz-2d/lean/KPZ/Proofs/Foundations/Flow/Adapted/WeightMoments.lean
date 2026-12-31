module

public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Flow.Adapted.GaussianMoments
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Uniform Gaussian moment bounds for products of weights

The variance of each path-profile increment is bounded by the strip length times
the diagonal covariance. For a finite tuple the norms of the profiles add.
The deterministic renormalization is Lipschitz in time.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.Adapted

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

private noncomputable def varianceScale (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) :=
  Real.sqrt |periodize l (pairPotential η d v) 0|

private theorem profile_sub_le (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (X : Path) :
    ‖pathProfile η d v l (Icc 0 t) X - pathProfile η d v l (Icc 0 s) X‖ ≤
      varianceScale η d v l * Real.sqrt (t - s) := by
  let F (r : ℝ) := pathProfile η d v l (Icc 0 r) X
  let W := periodize l (pairPotential η d v) 0
  have hc {r u : ℝ} (hr : 0 ≤ r) (hru : r ≤ u) : ⟪F u, F r⟫_ℝ = r * W := by
    have hfin (b : ℝ) : volume (Icc 0 b) < ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    rw [Profile.inner_profile η hd hv hl measurableSet_Icc (hfin u) measurableSet_Icc (hfin r),
      inter_eq_right.mpr (Icc_subset_Icc_right hru)]
    simp only [sub_self]
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hr,
      sub_zero, smul_eq_mul]
  have hsq : ‖F t - F s‖ ^ 2 = W * (t - s) := by
    rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, hc (hs.trans hst) le_rfl,
      hc hs hst, hc hs le_rfl]
    ring
  rw [varianceScale, ← Real.sqrt_mul (abs_nonneg _)]
  exact Real.le_sqrt_of_sq_le (hsq.trans_le (mul_le_mul_of_nonneg_right (le_abs_self W) (sub_nonneg.mpr hst)))

private theorem profile_le (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t) (X : Path) :
    ‖pathProfile η d v l (Icc 0 t) X‖ ≤ varianceScale η d v l * Real.sqrt t := by
  have hi : pathProfile η d v l (Icc 0 0) X = 0 := by
    have hfin : volume (Icc (0 : ℝ) 0) < ∞ := by simp
    have hx := Profile.inner_profile η hd hv hl measurableSet_Icc hfin measurableSet_Icc hfin X X
    simp only [inter_self, Icc_self, Measure.restrict_singleton, Real.volume_singleton,
      zero_smul, integral_zero_measure, real_inner_self_eq_norm_sq] at hx
    rw [Icc_self]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  simpa only [hi, sub_zero] using profile_sub_le (η := η) hd hv hl le_rfl ht X

private theorem ae_eval_sum (hξ : IsWhiteNoise l ξ P) {ι : Type*}
    (S : Finset ι) (f : ι → NoiseSpace l) :
    ξ (∑ i ∈ S, f i) =ᵐ[P] fun ω => ∑ i ∈ S, ξ (f i) ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω h
      simp only [one_smul, add_zero, one_mul] at h
      linarith
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [hξ.ae_eval_smul_add 1 (f i) (∑ j ∈ S, f j), ih] with ω hadd hsum
      simpa only [one_smul, one_mul, hsum] using hadd

private noncomputable def sumProfile {n : ℕ} (X : Fin n → Path) (t : ℝ) : NoiseSpace l :=
  ∑ i, pathProfile η d v l (Icc 0 t) (X i)

private theorem sumProfile_sub_le (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {N n : ℕ} (hn : n ≤ N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (X : Fin n → Path) :
    ‖sumProfile (η := η) (d := d) (v := v) (l := l) X t - sumProfile (η := η) (d := d) (v := v) X s‖ ≤
      (N : ℝ) * varianceScale η d v l * Real.sqrt (t - s) := by
  unfold sumProfile
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin n, varianceScale η d v l * Real.sqrt (t - s) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        profile_sub_le (η := η) hd hv hl hs hst (X i))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by unfold varianceScale; positivity)

private theorem sumProfile_le (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {N n : ℕ} (hn : n ≤ N) {t : ℝ} (ht : 0 ≤ t) (X : Fin n → Path) :
    ‖sumProfile (η := η) (d := d) (v := v) (l := l) X t‖ ≤
      (N : ℝ) * varianceScale η d v l * Real.sqrt t := by
  unfold sumProfile
  calc
    _ ≤ ∑ _ : Fin n, varianceScale η d v l * Real.sqrt t :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        profile_le (η := η) hd hv hl ht (X i))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by unfold varianceScale; positivity)

private theorem prod_weight_ae (hξ : IsWhiteNoise l ξ P)
    {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (X : Fin n → Path) :
    (fun ω => ∏ i, weight η d v ξ (Icc 0 t) (X i) ω) =ᵐ[P]
      fun ω => Real.exp (ξ (sumProfile (η := η) (d := d) (v := v) X t) ω - (n : ℝ) * pairPotential η d v 0 * t / 2) := by
  filter_upwards [ae_eval_sum hξ Finset.univ (fun i => pathProfile η d v l (Icc 0 t) (X i))]
    with ω hω
  simp only [weight, ← Real.exp_sum, sumProfile, hω, ← measureReal_def, Real.volume_real_Icc_of_le ht,
    sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  ring

private theorem ae_neg_eval (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) :
    (fun ω => -ξ h ω) =ᵐ[P] ξ (-h) := by
  have hzero := hξ.ae_eval_smul_add 1 0 0
  simp only [one_smul, add_zero, one_mul] at hzero
  filter_upwards [ae_eval_sub hξ 0 h, hzero] with ω he hz
  rw [zero_sub] at he
  simpa only [show ξ 0 ω = 0 by linarith, zero_sub] using he

private theorem holder_double {p : ℝ} (hp : 0 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal (2 * p)) (ENNReal.ofReal p) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * p),
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  norm_num

private theorem eLpNorm_const_probability [IsProbabilityMeasure P] {q : ℝ} (hq : 0 < q) (a : ℝ) :
    eLpNorm (fun _ : Ω => a) (ENNReal.ofReal q) P = ENNReal.ofReal |a| := by
  rw [eLpNorm_const' a (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
    measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs]

public theorem uniform_product_weight_moments (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (N : ℕ) {p T : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
        ∀ {n : ℕ}, n ≤ N → ∀ (X : Fin n → Path) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
          eLpNorm (fun ω => ∏ i, weight η d v ξ (Icc 0 t) (X i) ω) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal C ∧
          eLpNorm (fun ω => (∏ i, weight η d v ξ (Icc 0 t) (X i) ω)⁻¹) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal C ∧
          eLpNorm (fun ω => (∏ i, weight η d v ξ (Icc 0 t) (X i) ω) -
              ∏ i, weight η d v ξ (Icc 0 s) (X i) ω) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (C * Real.sqrt (t - s)) := by
  let q := 2 * p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    dsimp [q]
    linarith
  let J := eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal q) (gaussianReal 0 1)
  have hJ : J < ∞ := (memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top).eLpNorm_lt_top
  let A := (N : ℝ) * varianceScale η d v l
  let D := (N : ℝ) * |pairPotential η d v 0| / 2
  let E := Real.exp (q * (A * Real.sqrt T) ^ 2 / 2 + D * T)
  let K := A * J.toReal + D * Real.sqrt T
  have hA : 0 ≤ A := by dsimp [A, varianceScale]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := E + K * (E + E)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hEC : E ≤ C := le_add_of_nonneg_right (by positivity)
  have hKC : K * (E + E) ≤ C := le_add_of_nonneg_left hE
  have hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (by dsimp [q]; linarith)
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ ξ hξ n hn X s t hs hst htT
  let H := sumProfile (η := η) (d := d) (v := v) (l := l) X
  let a (r : ℝ) := (n : ℝ) * pairPotential η d v 0 * r / 2
  let U (r : ℝ) (ω : Ω) := ξ (H r) ω - a r
  have hU (r : ℝ) : Measurable (U r) :=
    (hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)).sub_const _
  have hcoef : |(n : ℝ) * pairPotential η d v 0 / 2| ≤ D := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (abs_nonneg _))
      (by norm_num)
  have hshift {r u : ℝ} (hru : r ≤ u) : |a u - a r| ≤ D * (u - r) := by
    have he : a u - a r = ((n : ℝ) * pairPotential η d v 0 / 2) * (u - r) := by
      dsimp [a]
      ring
    rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hru)]
    exact mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hru)
  have ha0 : a 0 = 0 := by simp [a]
  have hnorm {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) : ‖H r‖ ≤ A * Real.sqrt T :=
    (sumProfile_le (η := η) hd hv hl hn hr X).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrT) hA)
  have ha {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) : |a r| ≤ D * T := by
    have hb := hshift hr
    rw [ha0, sub_zero, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hrT hD)
  have hexp {r : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
      eLpNorm (Real.exp ∘ U r) (ENNReal.ofReal q) P ≤ ENNReal.ofReal E := by
    change eLpNorm (fun ω => Real.exp (ξ (H r) ω - a r)) _ P ≤ _
    rw [eLpNorm_exp_eval_sub hξ (H r) hq0 (a r)]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hn' := hnorm hr hrT
    have ha' := (neg_le_abs (a r)).trans (ha hr hrT)
    have hsq : ‖H r‖ ^ 2 ≤ (A * Real.sqrt T) ^ 2 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_left hsq hq0.le, ha']
  have hinv :
      eLpNorm (fun ω => (Real.exp (U t ω))⁻¹) (ENNReal.ofReal q) P ≤ ENNReal.ofReal E := by
    have heq : (fun ω => (Real.exp (U t ω))⁻¹) =ᵐ[P]
        fun ω => Real.exp (ξ (-H t) ω - (-a t)) := by
      filter_upwards [ae_neg_eval hξ (H t)] with ω hω
      rw [← Real.exp_neg, ← hω]
      congr 1
      dsimp [U]
      ring
    rw [eLpNorm_congr_ae heq, eLpNorm_exp_eval_sub hξ (-H t) hq0 (-a t), norm_neg]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hn' := hnorm (hs.trans hst) htT
    have ha' := (le_abs_self (a t)).trans (ha (hs.trans hst) htT)
    have hsq : ‖H t‖ ^ 2 ≤ (A * Real.sqrt T) ^ 2 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_left hsq hq0.le, ha']
  have hdiff : eLpNorm (U t - U s) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (K * Real.sqrt (t - s)) := by
    have heq : (U t - U s) =ᵐ[P] (ξ (H t - H s) - fun _ => a t - a s) := by
      filter_upwards [ae_eval_sub hξ (H t) (H s)] with ω hω
      simp only [Pi.sub_apply, ← hω, U]
      ring
    rw [eLpNorm_congr_ae heq]
    refine (eLpNorm_sub_le hq1).trans ?_
    rw [eLpNorm_eval hξ, eLpNorm_const_probability hq0]
    change ENNReal.ofReal ‖H t - H s‖ * J + ENNReal.ofReal |a t - a s| ≤ _
    rw [← ENNReal.ofReal_toReal hJ.ne, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hδ := sub_nonneg.mpr hst
    have hsqrt : Real.sqrt (t - s) ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith)
    have hlip : D * (t - s) ≤ D * Real.sqrt T * Real.sqrt (t - s) := by
      calc
        D * (t - s) = (D * Real.sqrt (t - s)) * Real.sqrt (t - s) := by
          rw [mul_assoc, Real.mul_self_sqrt hδ]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hD)
          (Real.sqrt_nonneg _)
    calc
      _ ≤ (A * Real.sqrt (t - s)) * J.toReal + D * (t - s) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (sumProfile_sub_le (η := η) hd hv hl hn hs hst X) ENNReal.toReal_nonneg) (hshift hst)
      _ ≤ _ := by
        dsimp [K]
        linarith only [hlip]
  have hprodT := prod_weight_ae (η := η) (d := d) (v := v) hξ (hs.trans hst) X
  have hprodS := prod_weight_ae (η := η) (d := d) (v := v) hξ hs X
  have hprodInv : (fun ω => (∏ i, weight η d v ξ (Icc 0 t) (X i) ω)⁻¹) =ᵐ[P]
      fun ω => (Real.exp (U t ω))⁻¹ := hprodT.fun_comp (fun x : ℝ => x⁻¹)
  have hprodSub := hprodT.sub hprodS
  refine ⟨?_, ?_, ?_⟩
  · rw [eLpNorm_congr_ae hprodT]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans
      ((hexp (hs.trans hst) htT).trans (ENNReal.ofReal_le_ofReal hEC))
  · rw [eLpNorm_congr_ae hprodInv]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans (hinv.trans (ENNReal.ofReal_le_ofReal hEC))
  · change eLpNorm ((fun ω => ∏ i, weight η d v ξ (Icc 0 t) (X i) ω) -
      (fun ω => ∏ i, weight η d v ξ (Icc 0 s) (X i) ω)) (ENNReal.ofReal p) P ≤ _
    rw [eLpNorm_congr_ae hprodSub]
    let : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal q) (ENNReal.ofReal p) := holder_double hp0
    refine (eLpNorm_exp_sub_exp_le (hU t) (hU s) hq1).trans ?_
    calc
      _ ≤ ENNReal.ofReal (K * Real.sqrt (t - s)) * (ENNReal.ofReal E + ENNReal.ofReal E) :=
        mul_le_mul' hdiff (add_le_add (hexp (hs.trans hst) htT) (hexp hs (hst.trans htT)))
      _ = ENNReal.ofReal ((K * (E + E)) * Real.sqrt (t - s)) := by
        rw [← ENNReal.ofReal_add hE hE, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKC (Real.sqrt_nonneg _))

end KPZ.Foundations.Adapted
