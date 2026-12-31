module

public import SigmaModel.Statements.Point.Heat
public import SigmaModel.Proofs.Point.EarlyWeight.Iteration
public import SigmaModel.Proofs.Point.EarlyWeight.Initial
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Model.Closable.ModelClosable

/-! # PointEarlyWeight, L7742–L7767.
The squared weighted energy is controlled by a contraction at half time.
The uniform unweighted positive-time bound is supplied by PointHeatGradient. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open PointEarlyWeightTools

private theorem half_length_comparisons {β s : ℝ} (h : 2 < β * s) :
    pointLength β (s / 2) ≤ pointLength β s ∧
      pointLength β s ≤ 2 * pointLength β (s / 2) := by
  rw [diffusion_length_half h]
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ho : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have ht : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hr : 0 ≤ pointLength β (s / 2) := zero_le_one.trans (diffusion_length_ge_one _ _)
  exact ⟨by simpa using mul_le_mul_of_nonneg_right ho hr, mul_le_mul_of_nonneg_right ht hr⟩

private theorem small_length {β s : ℝ} (h : β * s ≤ 2) : pointLength β s ≤ 2 := by
  unfold pointLength
  apply max_le (by norm_num)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  exact (Real.sqrt_le_sqrt h).trans (by nlinarith [hsq, Real.sqrt_nonneg 2])

private theorem harmonic_gradients_at_times {R n l : ℕ} [NeZero R] (hn : 3 ≤ n)
    (β : ℝ) (hβ : 0 < β) (hR : 3 ≤ R) (x : Site R R) :
    let μ := torusLaw β R R n
    ∃ d : ℝ → (Fin l → Fin n) → FormL2 μ,
      (∀ t, 0 ≤ t → ∀ i,
        WithLp.toLp 2 (heat μ t (harmonicL2 μ l x i), d t i) ∈ gradGraph μ) ∧
      (∑ i, ‖d 0 i‖ ^ 2) = spinEigenvalue n l ∧
      ∀ i, ∀ᵐ z ∂μ.prod Measure.count, z.2 ≠ x → d 0 i z = 0 := by
  classical
  intro μ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have hG := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨d₀, hd₀, he₀, hsupport⟩ := harmonic_supported_energy (by omega) μ hG x (l := l)
  obtain ⟨P, hP, -, hheat⟩ := ModelHeatCalculus.proof μ hG
  have hex (t : ℝ) (ht : 0 < t) (i : Fin l → Fin n) :
      ∃ d : FormL2 μ, WithLp.toLp 2 (heat μ t (harmonicL2 μ l x i), d) ∈ gradGraph μ := by
    obtain ⟨d, hd, _, _⟩ := Bg.SpectrumSmoothing.proof _ _ _ P hP t (harmonicL2 μ l x i) ht
    exact ⟨d, by rwa [hheat t]⟩
  choose D hD using hex
  let d (t : ℝ) (i : Fin l → Fin n) := if ht : 0 < t then D t ht i else d₀ i
  have hzero : d 0 = d₀ := by funext i; simp [d]
  refine ⟨d, ?_, by rwa [hzero], by rwa [hzero]⟩
  intro t ht i
  rcases ht.eq_or_lt with rfl | ht
  · rw [hzero, (ModelHeatSemigroup.proof μ hG).2.1, one_apply_eq_self]
    exact hd₀ i
  · simpa [d, ht] using hD t ht i

/-- The uniform unweighted bound at times above the microscopic cutoff,
as given by the heat gradient estimate at the diffusion length. -/
private theorem energy_from_heat {R n l : ℕ} [NeZero R] (β : ℝ) (hβ : 0 < β)
    (x : Site R R) {t B C : ℝ} (ht : 1 ≤ β * t) (hB : 0 < B)
    (d e : (Fin l → Fin n) → FormL2 (torusLaw β R R n))
    (hG : Bg.Spectrum.IsClosedGraph (gradGraph (torusLaw β R R n)))
    (hd : ∀ i, WithLp.toLp 2 (heat _ t (harmonicL2 _ l x i), d i) ∈ gradGraph _)
    (he : ∀ i, WithLp.toLp 2 (heat _ (pointTime β (pointLength β t))
      (harmonicL2 _ l x i), e i) ∈ gradGraph _)
    (h : pointTime β (pointLength β t) * (∑ i, ‖e i‖ ^ 2) ≤
      C / B * (B / β) ^ harmonicExponent n l) :
    (∑ i, ‖d i‖ ^ 2) ≤ C * pointGradientScale n l β (pointLength β t) B ^ 2 := by
  have heq := diffusion_time_eq hβ ht
  have hh : d = e := by
    funext i
    apply RangeOffSupport.gradient_unique hG (hd i)
    simpa only [heq] using he i
  rw [hh]
  exact heat_energy_scale hβ hB
    (zero_lt_one.trans_le (diffusion_length_ge_one _ _)) C _ h

theorem PointEarlyWeight.proof_of (hheat : PointHeatGradient.Stmt) : PointEarlyWeight.Stmt := by
  classical
  intro n hn a ha l hl
  obtain ⟨C₀, B₀, hC₀, hB₀, hheat⟩ := hheat n hn a ha l hl
  let P := Real.exp 8 ^ 2
  let Q := 4 * (n : ℝ) ^ (harmonicExponent n l - 1)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [Q]; positivity
  let ε := (2 * P * Q)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨D, hD, hinterp⟩ := exp_sq_interpolation hε
  let C := 2 * (P * Q * |spinEigenvalue n l| + P * Q * D * C₀ + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hbase : P * |spinEigenvalue n l| * Q ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg (mul_nonneg hP.le hQ.le) (abs_nonneg (spinEigenvalue n l)),
      mul_nonneg (mul_nonneg (mul_nonneg hP.le hQ.le) hD.le) hC₀.le]
  have hrec : P * (ε * C + D * C₀) * Q ≤ C := by
    have he : P * ε * Q = 1 / 2 := by dsimp [ε]; field_simp
    calc
      _ = (P * ε * Q) * C + P * Q * D * C₀ := by ring
      _ = C / 2 + P * Q * D * C₀ := by rw [he]; ring
      _ ≤ C := by
        dsimp [C]
        nlinarith only [mul_nonneg (mul_nonneg hP.le hQ.le) (abs_nonneg (spinEigenvalue n l))]
  refine ⟨C, B₀, hC, hB₀, ?_⟩
  intro β s B hs hrem hB R _ hR hsize x
  have hβ : 0 < β := (by positivity : 0 < (2 * Real.pi)⁻¹).trans_le hrem.2.1
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have hG := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨d, hd, hd₀, hsup⟩ := harmonic_gradients_at_times (l := l) hn β hβ hR x
  have hunweighted (t b : ℝ) (ht : 1 ≤ β * t)
      (hb : IsRemaining n β (pointLength β t) b) (hBb : B₀ ≤ b) :
      (∑ i, ‖d t i‖ ^ 2) ≤ C₀ * pointGradientScale n l β (pointLength β t) b ^ 2 := by
    have ht₀ : 0 ≤ t := by
      by_contra! h
      linarith [mul_neg_of_pos_of_neg hβ h]
    obtain ⟨e, he, he'⟩ := hheat β (pointLength β t) b hb hBb R hR hsize x
    exact energy_from_heat β hβ x ht (by linarith) (d t) e hG (hd t ht₀) he he'
  have hprop (v t : ℝ) (hv : 0 ≤ v) (hvt : v ≤ t) :
      weightedEnergy x (pointLength β t) (d t) ≤
        P * weightedEnergy x (pointLength β t) (d v) :=
    weightedEnergy_propagation hβ (by omega) x v t hv hvt
      (harmonicL2 μ l x) (d v) (d t) (hd v hv) (hd t (hv.trans hvt))
  have hind (m : ℕ) : ∀ t b : ℝ, 0 < t → β * t ≤ m →
      IsRemaining n β (pointLength β t) b → B₀ ≤ b →
      weightedEnergy x (pointLength β t) (d t) ≤
        C * pointGradientScale n l β (pointLength β t) b ^ 2 := by
    induction m with
    | zero =>
      intro t b ht htm
      norm_num at htm
      linarith [mul_pos hβ ht]
    | succ m ih =>
      intro t b ht htm hb hBb
      have hb1 : 1 ≤ b := hB₀.trans hBb
      let K := pointGradientScale n l β (pointLength β t) b ^ 2
      by_cases ht2 : β * t ≤ 2
      · have hk : 1 ≤ Q * K := gradientScale_small hn hl hb hb1 (small_length ht2)
        have hh := hprop 0 t le_rfl ht.le
        rw [weightedEnergy_initial x _ _ hsup, hd₀] at hh
        calc
          _ ≤ P * |spinEigenvalue n l| := hh.trans
            (mul_le_mul_of_nonneg_left (le_abs_self _) hP.le)
          _ ≤ P * |spinEigenvalue n l| * (Q * K) := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hk
              (mul_nonneg hP.le (abs_nonneg _))
          _ ≤ C * K := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
      · have ht2' : 2 < β * t := lt_of_not_ge ht2
        have ⟨hrle, hrnear⟩ := half_length_comparisons ht2'
        obtain ⟨b', hb', hbb', hb'near⟩ := remaining_shorten_two hn hb hb1
          (diffusion_length_ge_one _ _) hrle hrnear
        have hBb' := hBb.trans hbb'
        have ht' : 0 < t / 2 := by positivity
        have htm' : β * (t / 2) ≤ m := by
          push_cast at htm
          have hm : (1 : ℝ) ≤ m := by linarith only [htm, ht2']
          linarith
        have hK := gradientScale_ratio hn hl hβ (by linarith : 0 < b) hbb'
          (zero_lt_one.trans_le (diffusion_length_ge_one _ _))
          (zero_lt_one.trans_le (diffusion_length_ge_one _ _)) hrnear hb'near
        have hU := hunweighted (t / 2) b' (by linarith only [ht2']) hb' hBb'
        have hW := ih (t / 2) b' ht' htm' hb' hBb'
        have hi := weightedEnergy_half ht2' hinterp x (d (t / 2))
        calc
          _ ≤ P * weightedEnergy x (pointLength β t) (d (t / 2)) :=
            hprop (t / 2) t ht'.le (by linarith)
          _ ≤ P * (ε * weightedEnergy x (pointLength β (t / 2)) (d (t / 2)) +
              D * ∑ i, ‖d (t / 2) i‖ ^ 2) := mul_le_mul_of_nonneg_left hi hP.le
          _ ≤ P * (ε * C + D * C₀) *
              pointGradientScale n l β (pointLength β (t / 2)) b' ^ 2 := by
            calc
              _ ≤ P * (ε * (C * pointGradientScale n l β (pointLength β (t / 2)) b' ^ 2) +
                  D * (C₀ * pointGradientScale n l β (pointLength β (t / 2)) b' ^ 2)) :=
                mul_le_mul_of_nonneg_left (add_le_add
                  (mul_le_mul_of_nonneg_left hW hε.le) (mul_le_mul_of_nonneg_left hU hD.le)) hP.le
              _ = _ := by ring
          _ ≤ P * (ε * C + D * C₀) * (Q * K) :=
            mul_le_mul_of_nonneg_left hK (by positivity)
          _ ≤ C * K := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hrec (sq_nonneg _)
  obtain ⟨m, hm⟩ := exists_nat_ge (β * s)
  refine ⟨d s, hd s hs.le, ?_⟩
  rw [weightedEnergy_eq]
  exact ENNReal.ofReal_le_ofReal (hind m s B hs hm hrem hB)

end SigmaModel
