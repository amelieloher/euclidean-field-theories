module

public import KPZ.Proofs.Sec05.Gauss.PeriodicProduct
public import KPZ.Proofs.Sec05.Gauss.WeightedMoments
import Mathlib.Analysis.MeanInequalities
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Common.Lattice

/-!
The logarithmic envelope of the disk product and its weighted Gaussian
moments. Weighted moments also bound the product with one pair omitted in
the final evaluation of the source.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ContDiff

namespace KPZ

/-- A nonnegative majorant for the product on a subset of pairs. -/
@[expose] public noncomputable def gaussFactorEnvelope {n : ℕ} (l : ℝ≥0∞)
    (u : ℝ) (χ : Plane → ℝ) (c : GaussPair n → Plane) (S : Finset (GaussPair n))
    (x : GaussianConfigSpace n) : ℝ :=
  1 + ∑ e ∈ S, periodize l (fun z => gaussProfileCorrection χ z / u)
    (gaussPairDisplacement e.1.1 e.1.2 x - c e)

private theorem gauss_log_integral {h u K : ℝ} (hh : 0 < h) (hu : 0 < u) (hK : 0 ≤ K)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h₀ : ∀ z, 0 ≤ gaussProfileCorrection χ z)
    (hbound : ∀ z : Plane, ‖z‖ ≤ 1 / 2 → gaussProfileCorrection χ z ≤
      K * u * (1 + Real.log (1 / max ‖z‖ h)))
    {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun z => (gaussProfileCorrection χ z / u) ^ k) ∧
      (∫ z, (gaussProfileCorrection χ z / u) ^ k) ≤ K ^ k * ∫ z, gaussContactLog z ^ k := by
  let F (z : Plane) := gaussProfileCorrection χ z / u
  have hF := ((gauss_profileCorrection_smooth hχ).continuous.div_const u).measurable
  have hF₀ (z : Plane) : 0 ≤ F z := div_nonneg (h₀ z) hu.le
  have hB : ∀ᵐ z : Plane ∂volume, F z ^ k ≤ K ^ k * gaussContactLog z ^ k := by
    filter_upwards [Measure.ae_ne (volume : Measure Plane) 0] with z hz
    rw [← mul_pow]
    refine pow_le_pow_left₀ (hF₀ z) ?_ _
    by_cases hclose : ‖z‖ ≤ 1 / 2
    · have hnorm := norm_pos_iff.mpr hz
      have hp : 0 < 1 / max ‖z‖ h := one_div_pos.mpr (hh.trans_le (le_max_right _ _))
      have hlog := Real.log_le_log hp (one_div_le_one_div_of_le hnorm (le_max_left _ _))
      have hzball : z ∈ Metric.ball 0 (3 / 4) := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      rw [gaussContactLog, Set.indicator_of_mem hzball]
      apply (div_le_iff₀ hu).mpr
      calc
        gaussProfileCorrection χ z ≤ K * u * (1 + Real.log (1 / max ‖z‖ h)) := hbound z hclose
        _ ≤ K * u * (1 + Real.log (1 / ‖z‖)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (mul_nonneg hK hu.le)
        _ = _ := by ring
    · dsimp only [F]
      rw [gauss_profileCorrection_zero χ (le_of_not_ge hclose), zero_div]
      exact mul_nonneg hK (gauss_contactLog_nonneg _)
  have hi := (gauss_contactLog_pow_integrable hk).const_mul (K ^ k)
  have hI := hi.mono' (hF.pow_const k).aestronglyMeasurable
    (hB.mono fun z hz => by rwa [Real.norm_of_nonneg (pow_nonneg (hF₀ z) _)])
  exact ⟨hI, (integral_mono_ae hI hi hB).trans_eq (integral_const_mul _ _)⟩

private theorem gauss_weighted_sum_power {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Finset I) (F : I → X → ℝ) {A : X → ℝ}
    (hA : Measurable A) (hA₀ : ∀ x, 0 ≤ A x) (hAi : Integrable A μ)
    (hF : ∀ i ∈ S, Measurable (F i)) (hF₀ : ∀ i ∈ S, ∀ x, 0 ≤ F i x)
    {k : ℕ} (hk : k ≠ 0) (hI : ∀ i ∈ S, Integrable (fun x => A x * F i x ^ k) μ)
    {J : ℝ} (_hJ : 0 ≤ J) (hb : ∀ i ∈ S, (∫ x, A x * F i x ^ k ∂μ) ≤ J * ∫ x, A x ∂μ) :
    Integrable (fun x => A x * (1 + ∑ i ∈ S, F i x) ^ k) μ ∧
      (∫ x, A x * (1 + ∑ i ∈ S, F i x) ^ k ∂μ) ≤
        (2 : ℝ) ^ k * (1 + (S.card : ℝ) ^ (k - 1 : ℝ) * ((S.card : ℝ) * J)) *
          ∫ x, A x ∂μ := by
  let D := (S.card : ℝ) ^ (k - 1 : ℝ)
  let t (x : X) := ∑ i ∈ S, F i x
  let P (x : X) := ∑ i ∈ S, A x * F i x ^ k
  have ht (x : X) : 0 ≤ t x := Finset.sum_nonneg fun i hi => hF₀ i hi x
  have hD : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp (x : X) : t x ^ k ≤ D * ∑ i ∈ S, F i x ^ k := by
    have H := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S (f := fun i => F i x)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk : (1 : ℝ) ≤ k) (fun i hi => hF₀ i hi x)
    simpa only [Real.rpow_natCast] using H
  have H (x : X) : A x * (1 + t x) ^ k ≤ (2 : ℝ) ^ k * (A x + D * P x) := by
    have hd (x : X) : (1 + t x) ^ k ≤ (2 : ℝ) ^ k * (1 + t x ^ k) := by
      by_cases hh : t x ≤ 1
      · exact (pow_le_pow_left₀ (add_nonneg zero_le_one (ht x)) (show 1 + t x ≤ 2 by linarith) _).trans
          (le_mul_of_one_le_right (by positivity) (by linarith only [pow_nonneg (ht x) k]))
      · have hb := pow_le_pow_left₀ (add_nonneg zero_le_one (ht x))
          (show 1 + t x ≤ 2 * t x by linarith [le_of_not_ge hh]) k
        rw [mul_pow] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
    have hj := mul_le_mul_of_nonneg_left (hp x) (hA₀ x)
    rw [← mul_assoc, mul_comm (A x) D, mul_assoc, Finset.mul_sum] at hj
    have H := mul_le_mul_of_nonneg_left (hd x) (hA₀ x)
    calc
      _ ≤ A x * ((2 : ℝ) ^ k * (1 + t x ^ k)) := H
      _ = (2 : ℝ) ^ k * (A x + A x * t x ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hj _) (by positivity)
  have hP : Integrable P μ := integrable_finsetSum _ hI
  have hJ' : Integrable (fun x => (2 : ℝ) ^ k * (A x + D * P x)) μ :=
    (hAi.add (hP.const_mul D)).const_mul _
  have hi : Integrable (fun x => A x * (1 + t x) ^ k) μ :=
    hJ'.mono' (hA.mul ((measurable_const.add (Finset.measurable_sum S hF)).pow_const k)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hA₀ x) (pow_nonneg (by linarith only [ht x]) _))]
        exact H x)
  refine ⟨hi, (integral_mono hi hJ' H).trans ?_⟩
  rw [integral_const_mul, integral_add hAi (hP.const_mul D), integral_const_mul]
  change (2 : ℝ) ^ k * ((∫ x, A x ∂μ) + D * ∫ x, P x ∂μ) ≤ _
  have hKP : (∫ x, P x ∂μ) ≤ (S.card : ℝ) * J * ∫ x, A x ∂μ := by
    dsimp only [P]
    rw [integral_finsetSum _ hI, mul_assoc]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
      (g := fun _ => J * ∫ x, A x ∂μ) hb
  have hL := mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hKP hD) (∫ x, A x ∂μ)) (by positivity : 0 ≤ (2 : ℝ) ^ k)
  exact hL.trans_eq (by dsimp only [D]; ring)

/-- Gaussian moments of the envelope, including weights depending on another pair. -/
public theorem gauss_product_envelope_moments (n : ℕ) {K : ℝ} (hK : 0 ≤ K) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l → 2 ≤ l.toReal →
      ∀ {h u : ℝ}, 0 < h → 0 < u →
      ∀ {χ : Plane → ℝ}, ContDiff ℝ ∞ χ → (∀ z, 0 ≤ gaussProfileCorrection χ z) →
      (∀ z : Plane, ‖z‖ ≤ 1 / 2 → gaussProfileCorrection χ z ≤
        K * u * (1 + Real.log (1 / max ‖z‖ h))) →
      ∀ (c : GaussPair n → Plane) (S : Finset (GaussPair n)),
      ∀ {A : GaussianConfigSpace n → ℝ}, Measurable A → (∀ x, 0 ≤ A x) →
      (∀ e ∈ S, ∃ k : Fin n, (k = e.1.1 ∨ k = e.1.2) ∧
        ∀ X y, A (toLp 2 (Function.update X k y)) = A (toLp 2 X)) →
      Integrable A (stdGaussian (GaussianConfigSpace n)) →
      let μ := stdGaussian (GaussianConfigSpace n)
      let Z := gaussFactorEnvelope l u χ c S
      Integrable (fun x => A x * Z x ^ k) μ ∧
        (∫ x, A x * Z x ^ k ∂μ) ≤ C * ∫ x, A x ∂μ := by
  obtain ⟨B, hB, hmoment⟩ := gauss_real_pair_moment
  let N := (Fintype.card (GaussPair n) : ℝ)
  let J := B * (K ^ k * ∫ z, gaussContactLog z ^ k)
  have hJ : 0 ≤ J := by
    dsimp only [J]
    exact mul_nonneg hB (mul_nonneg (pow_nonneg hK _) (integral_nonneg fun z =>
      pow_nonneg (gauss_contactLog_nonneg z) _))
  let C := (2 : ℝ) ^ k * (1 + N ^ (k - 1 : ℝ) * (N * J))
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hC : 0 ≤ C := mul_nonneg (by positivity)
    (add_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg hN _) (mul_nonneg hN hJ)))
  refine ⟨C, hC, ?_⟩
  intro l hl₀ hl h u hh hu χ hχ h₀ hbound c S A hA hA₀ hfree hAi
  let μ := stdGaussian (GaussianConfigSpace n)
  let F (z : Plane) := gaussProfileCorrection χ z / u
  let G (e : GaussPair n) (x : GaussianConfigSpace n) :=
    periodize l F (gaussPairDisplacement e.1.1 e.1.2 x - c e)
  have hF := ((gauss_profileCorrection_smooth hχ).continuous.div_const u).measurable
  have hF₀ (z : Plane) : 0 ≤ F z := div_nonneg (h₀ z) hu.le
  have hFs (z : Plane) (hz : 3 / 4 ≤ ‖z‖) : F z = 0 := by
    dsimp only [F]
    rw [gauss_profileCorrection_zero χ (by linarith), zero_div]
  obtain ⟨hi, hb⟩ := gauss_log_integral hh hu hK hχ h₀ hbound hk
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hG (e : GaussPair n) : Measurable (G e) := Measurable.tsum (fun β : lattice l =>
    hF.comp ((gaussPairDisplacement e.1.1 e.1.2).continuous.measurable.sub_const
      (c e) |>.sub_const (β : Plane)))
  have hG₀ (e : GaussPair n) (x : GaussianConfigSpace n) : 0 ≤ G e x :=
    tsum_nonneg fun _ => hF₀ _
  have hm (e : GaussPair n) (he : e ∈ S) :
      Integrable (fun x => A x * G e x ^ k) μ ∧ (∫ x, A x * G e x ^ k ∂μ) ≤ J * ∫ x, A x ∂μ := by
    obtain ⟨j, hj, hjA⟩ := hfree e he
    have hpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have H := hmoment hl₀ hl e (c e) j hj hF hF₀ hFs hpos
      (by simpa only [Real.rpow_natCast] using hi) hA hA₀ hjA hAi
    simp only [Real.rpow_natCast] at H
    exact ⟨H.1, H.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hB)
      (integral_nonneg hA₀))⟩
  obtain ⟨hI, hbound'⟩ := gauss_weighted_sum_power S G hA hA₀ hAi
    (fun e _ => hG e) (fun e _ => hG₀ e) hk (fun e he => (hm e he).1) hJ (fun e he => (hm e he).2)
  refine ⟨hI, hbound'.trans ?_⟩
  have hSN : (S.card : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast S.card_le_univ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hk₁ : (0 : ℝ) ≤ k - 1 := sub_nonneg.mpr hk'
  have hSN' := Real.rpow_le_rpow (Nat.cast_nonneg S.card) hSN hk₁
  have hmass := integral_nonneg (μ := μ) (f := A) hA₀
  dsimp only [C]
  gcongr

end KPZ
