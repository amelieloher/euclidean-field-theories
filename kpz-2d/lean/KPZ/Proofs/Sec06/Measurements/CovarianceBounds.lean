module

public import KPZ.Statements.Sec06.Covariance
import KPZ.Proofs.Sec06.Measurements.Bounds
import KPZ.Proofs.Sec06.Measurements.Cell
import KPZ.Proofs.Closed.BoundedCovarianceDecay
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Sec05.Interval.Constants
import KPZ.Proofs.Foundations.Maps.Torus

/-! A common integrable envelope for the covariance remainder and the coefficient
differences in Steps 1 and 2 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

/-- The spatial envelope has finite mass on the plane. -/
@[expose] public def envelope (y : Plane) : ℝ := (1 + ‖y‖) ^ (-3 : ℝ)

private theorem truncate_covariance (k : ℕ) (u : ℝ) (A : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (k + 2), u ^ j * A j) =
      u * expansionPolynomial k u (fun j => A (j + 1)) + u ^ (k + 2) * A (k + 2) := by
  rw [show Finset.Icc 1 (k + 2) = Finset.Ico 1 ((k + 2) + 1) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range, show k + 2 + 1 - 1 = k + 1 + 1 by omega,
      Finset.sum_range_succ, expansionPolynomial, Finset.mul_sum]
  rw [show 1 + (k + 1) = k + 2 by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm 1 j, pow_succ, smul_eq_mul]
  ring

public theorem covariance_envelope (H : SmoothedCovarianceExpansion.Stmt)
    (η : Mollifier) (k : ℕ) :
    ∃ U σ D : ℝ, 0 < U ∧ 0 < σ ∧ 0 < D ∧
    ∃ (A : ℝ → ℝ≥0∞ → ℕ → ℝ × Plane → ℝ) (B : ℕ → ℝ × Plane → ℝ),
      (∀ d l j (p : ℝ × Plane), p.2 ∉ cell l → A d l j p = 0) ∧
      (∀ j ≤ k, Measurable (B j) ∧ ∀ d l, Measurable (A d l j)) ∧
      (∀ d ∈ Ioc (0 : ℝ) 1, ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Plane,
          (y ∈ cell l → A d l 0 (t, y) = linearSmoothedCovariance η d l t y) ∧
          ∀ j ≤ k, |A d l j (t, y)| ≤ D * envelope y ∧
            |B j (t, y)| ≤ D * envelope y ∧
            |A d l j (t, y) - B j (t, y)| ≤
              D * envelope y * (d ^ σ + l.toReal ^ (-σ))) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
        1 ≤ l → l < ⊤ → ∀ d v, WeakCoupling η U d v →
        ∀ μ, IsStationaryLaw η d v l μ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ cell l,
          let u := referenceCoupling η d v
          let κ := stationaryMeanCovariance η d v μ P ξ t 1 0 y
          |κ - u * expansionPolynomial k u (fun j => A d l j (t, y))| ≤
            D * envelope y * u ^ (k + 2) := by
  obtain ⟨U, θ, α, C, hU, hθ, hα, hC, A, B, hM, hFirst, hDecay, hRem⟩ :=
    H η (k + 2) (by omega)
  obtain ⟨Uw, hUw, hUw₁, _, _, _, _, hWindow, _⟩ := Foundations.weakCouplingCoordinate η
  let σ := min θ 1 / 2
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ ≤ 1 := by dsimp only [σ]; linarith [min_le_right θ (1 : ℝ)]
  let α' : ℝ := max α (k + 3 : ℕ)
  let q := max (α + 6) (max 4 (((k : ℝ) + 2) * α' + 3 * ((k : ℝ) + 3)))
  have hqα : α + 6 ≤ q := le_max_left _ _
  have hq₄ : 4 ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hqr : (k + 2 : ℝ) * α' + 3 * (k + 3) ≤ q :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hq : 0 < q := by linarith
  obtain ⟨E, hE, hCoeff⟩ := hDecay q hq
  obtain ⟨F, hF, hCov⟩ := boundedCovarianceDecay η 1 q le_rfl hq
  let G := C + F + (k + 2 : ℝ) * E
  let D := G + 4 * E + 2 * C
  have hG : 0 < G := by dsimp [G]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let A' (d : ℝ) (l : ℝ≥0∞) (j : ℕ) := {z : ℝ × Plane | z.2 ∈ cell l}.indicator (A d l (j + 1))
  let B' (j : ℕ) := B (j + 1)
  have hw (y : Plane) : 0 ≤ envelope y := Real.rpow_nonneg (by positivity) _
  refine ⟨min U Uw, σ, D, lt_min hU hUw, hσ, hD, A', B', ?_, ?_, ?_, ?_⟩
  · intro d l j p hp
    exact Set.indicator_of_notMem (s := {z : ℝ × Plane | z.2 ∈ cell l}) hp _
  · intro j hj
    obtain ⟨hb, ha⟩ := hM (j + 1) (by omega) (by omega)
    exact ⟨hb, fun d l => (ha d l).indicator ((Maps.measurableSet_cell l).preimage measurable_snd)⟩
  · intro d hd l hl hlt t ht y
    have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
    have hL₀ : 0 < l.toReal := zero_lt_one.trans_le hL
    have hr : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hr₀ := zero_lt_one.trans_le hr
    let r := 1 + ‖y‖
    have hd₀ := hd.1
    have hpow (p : ℝ) (hp : p ≤ q) : r ^ (-q) ≤ r ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg hp)
    constructor
    · intro hy
      rw [show A' d l 0 (t, y) = A d l 1 (t, y) from Set.indicator_of_mem (show (t,y) ∈ {z : ℝ × Plane | z.2 ∈ cell l} from hy) _]
      exact (hFirst t ht d hd.1 hd.2 l hl hlt y).1
    intro j hj
    obtain ⟨hb, ha⟩ := hCoeff (j + 1) (by omega) (by omega) t ht y
    have hB : |B' j (t, y)| ≤ E * envelope y :=
      hb.trans (mul_le_mul_of_nonneg_left (hpow 3 (by linarith)) hE.le)
    have hB' := hB.trans (mul_le_mul_of_nonneg_right (show E ≤ D by dsimp [D]; linarith) (hw y))
    refine ⟨?_, hB', ?_⟩
    · by_cases hy : y ∈ cell l
      · change |{z : ℝ × Plane | z.2 ∈ cell l}.indicator _ (t, y)| ≤ _
        rw [Set.indicator_of_mem (show (t,y) ∈ {z : ℝ × Plane | z.2 ∈ cell l} from hy)]
        specialize ha d hd.1 hd.2 l hl hlt
        rw [(cell_geometry hl hlt y).1 hy |>.2] at ha
        exact (ha.trans (mul_le_mul_of_nonneg_left (hpow 3 (by linarith)) hE.le)).trans
          (mul_le_mul_of_nonneg_right (show E ≤ D by dsimp [D]; linarith) (hw y))
      · change |{z : ℝ × Plane | z.2 ∈ cell l}.indicator _ (t, y)| ≤ _
        rw [Set.indicator_of_notMem (show (t,y) ∉ {z : ℝ × Plane | z.2 ∈ cell l} from hy), abs_zero]
        exact mul_nonneg hD.le (hw y)
    · by_cases hy : y ∈ cell l
      · obtain ⟨hrep, hn⟩ := (cell_geometry hl hlt y).1 hy
        have hAb := ha d hd.1 hd.2 l hl hlt
        rw [hn] at hAb
        have hg := (hFirst t ht d hd.1 hd.2 l hl hlt y).2 (j + 1) (by omega) (by omega)
        rw [hrep, hn] at hg
        change |{z : ℝ × Plane | z.2 ∈ cell l}.indicator _ (t, y) - B (j+1) (t, y)| ≤ _
        rw [Set.indicator_of_mem (show (t,y) ∈ {z : ℝ × Plane | z.2 ∈ cell l} from hy)]
        let M := C + 2 * E
        have hM₀ : 0 ≤ M := by dsimp [M]; positivity
        have hG' : |A d l (j+1) (t,y) - B (j+1) (t,y)| ≤
            M * r ^ α * (d ^ θ + l.toReal ^ (-θ)) := by
          refine hg.trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith : C ≤ M)
              (Real.rpow_nonneg hr₀.le _)) (by positivity)
        have hD' : |A d l (j+1) (t,y) - B (j+1) (t,y)| ≤ M * r ^ (-α - 6) := by
          calc
            _ ≤ |A d l (j+1) (t,y)| + |B (j+1) (t,y)| := abs_sub _ _
            _ ≤ E * r ^ (-q) + E * r ^ (-q) := add_le_add hAb hb
            _ = (2 * E) * r ^ (-q) := by ring
            _ ≤ _ := mul_le_mul (by dsimp [M]; linarith) (by
              convert hpow (α + 6) hqα using 2; ring) (by positivity) hM₀
        have hi := covariance_comparison_bound hM₀ hr₀ (by positivity)
          (abs_nonneg _) hG' hD'
        apply hi.trans
        have hroot :
            (d ^ θ + l.toReal ^ (-θ)) ^ (1 / 2 : ℝ) ≤ d ^ σ + l.toReal ^ (-σ) := by
          have ha₀ : 0 ≤ d ^ θ := by positivity
          have hb₀ : 0 ≤ l.toReal ^ (-θ) := by positivity
          calc
            _ ≤ Real.sqrt (d ^ θ) + Real.sqrt (l.toReal ^ (-θ)) := by
              rw [← Real.sqrt_eq_rpow]
              apply (Real.sqrt_le_iff).mpr
              refine ⟨by positivity, ?_⟩
              nlinarith only [Real.sq_sqrt ha₀, Real.sq_sqrt hb₀,
                mul_nonneg (Real.sqrt_nonneg (d ^ θ)) (Real.sqrt_nonneg (l.toReal ^ (-θ)))]
            _ ≤ _ := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hd.1.le,
                ← Real.rpow_mul hL₀.le]
              have hσθ : σ ≤ θ * (1 / 2 : ℝ) := by
                dsimp [σ]
                linarith [min_le_left θ (1 : ℝ)]
              exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hσθ)
                (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
        exact mul_le_mul (mul_le_mul_of_nonneg_right (show M ≤ D by dsimp [M, D]; linarith)
          (hw y)) hroot (by positivity) (mul_nonneg hD.le (hw y))
      · change |{z : ℝ × Plane | z.2 ∈ cell l}.indicator _ (t, y) - B (j+1) (t, y)| ≤ _
        rw [Set.indicator_of_notMem (show (t,y) ∉ {z : ℝ × Plane | z.2 ∈ cell l} from hy), zero_sub, abs_neg]
        have hside := (cell_geometry hl hlt y).2 hy
        have hpow' : r ^ (-4 : ℝ) ≤ envelope y * (2 * l.toReal ^ (-σ)) := by
          have hinv : r⁻¹ ≤ 2 * l.toReal⁻¹ := by
            rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hr₀ hL₀]
            simp only [one_mul]
            linarith
          rw [show (-4 : ℝ) = -3 + -1 by norm_num, Real.rpow_add hr₀, Real.rpow_neg_one]
          apply mul_le_mul_of_nonneg_left (hinv.trans ?_) (hw y)
          rw [← Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num)
        calc
          _ ≤ E * r ^ (-q) := hb
          _ ≤ E * r ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left (hpow 4 hq₄) hE.le
          _ ≤ E * (envelope y * (2 * l.toReal ^ (-σ))) := mul_le_mul_of_nonneg_left hpow' hE.le
          _ ≤ _ := by
            have hh : 2 * E ≤ D := by dsimp [D]; linarith
            calc
              _ = (2 * E) * envelope y * l.toReal ^ (-σ) := by ring
              _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hh (hw y))
                (le_add_of_nonneg_left (by positivity)) (by positivity) (mul_nonneg hD.le (hw y))
  · intro Ω _ P _ l ξ hξ hl hlt d v hweak μ hμ t ht y hy u κ
    have hu : 0 < u := hweak.coupling_pos
    have hu₁ : u ≤ 1 := (hweak.coupling_le.trans (min_le_right _ _)).trans hUw₁
    have hW := (hWindow d v (Interval.weakCoupling_mono hweak (min_le_right _ _))).2.2.1
    have hc := (hRem Ω P l ξ hξ hl hlt d v
      (Interval.weakCoupling_mono hweak (min_le_left _ _)) μ hμ).2.2 t ht y
    have hCov' := (hCov l hl hlt Ω P ξ hξ d v hW hweak.d_le_one μ hμ t ht y).2.2
    let r := 1 + ‖y‖
    have hr : 1 ≤ r := by dsimp [r]; linarith [norm_nonneg y]
    have hn := (cell_geometry hl hlt y).1 hy |>.2
    rw [hn] at hc hCov'
    change _ ≤ F * r ^ (-q) at hCov'
    let S := ∑ j ∈ Finset.Icc 1 (k + 2), u ^ j * A d l j (t,y)
    have hs (j : ℕ) (hj : j ∈ Finset.Icc 1 (k+2)) :
        |A d l j (t,y)| ≤ E * r ^ (-q) := by
      rw [Finset.mem_Icc] at hj
      have hh := (hCoeff j hj.1 hj.2 t ht y).2 d hweak.d_pos hweak.d_le_one l hl hlt
      rwa [hn] at hh
    have hS : |S| ≤ (k + 2 : ℝ) * (E * r ^ (-q)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j ∈ Finset.Icc 1 (k + 2), E * r ^ (-q) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul, abs_of_nonneg (pow_nonneg hu.le _)]
          exact (mul_le_mul_of_nonneg_left (hs j hj) (pow_nonneg hu.le _)).trans
            (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu.le hu₁))
        _ = _ := by simp
    have hbig : |κ - S| ≤ G * r ^ (-((k + 3 - 1 : ℝ) * α' + 3 * (k + 3))) := by
      calc
        _ ≤ |κ| + |S| := abs_sub _ _
        _ ≤ F * r ^ (-q) + (k + 2 : ℝ) * (E * r ^ (-q)) := add_le_add hCov' hS
        _ ≤ _ := by
          rw [show (k + 3 - 1 : ℝ) = k + 2 by ring]
          calc
            _ = (F + (k + 2 : ℝ) * E) * r ^ (-q) := by ring
            _ ≤ _ := mul_le_mul (by dsimp [G]; linarith)
              (Real.rpow_le_rpow_of_exponent_le hr (neg_le_neg hqr)) (by positivity) hG.le
    have hlocal (hlog : u * Real.log r ≤ 1) : |κ - S| ≤ G * r ^ α' * u ^ (k + 3) := by
      refine (hc hlog).trans ?_
      have hCG : C ≤ G := by dsimp [G]; linarith [mul_nonneg (by positivity : 0 ≤ (k : ℝ) + 2) hE.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hCG
        (Real.rpow_le_rpow_of_exponent_le hr (le_max_left _ _)) (by positivity) hG.le)
        (pow_nonneg hu.le _)
    have hi := covariance_remainder_bound (n := k + 3) (by omega) hG.le hr hu
      (show ((k + 3 : ℕ) : ℝ) ≤ α' by exact le_max_right _ _) (abs_nonneg (κ-S))
      hlocal (by push_cast; exact hbig)
    rw [show k + 3 - 1 = k + 2 by omega] at hi
    have hdrop := hs (k+2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hdrop' : |u ^ (k+2) * A d l (k+2) (t,y)| ≤ E * envelope y * u ^ (k+2) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hu.le _), mul_comm (E * envelope y)]
      exact mul_le_mul_of_nonneg_left (hdrop.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hE.le)) (pow_nonneg hu.le _)
    have he (j : ℕ) : A' d l j (t,y) = A d l (j+1) (t,y) := Set.indicator_of_mem (show (t,y) ∈ {z : ℝ × Plane | z.2 ∈ cell l} from hy) _
    simp_rw [he]
    rw [show κ - u * expansionPolynomial k u (fun j => A d l (j + 1) (t, y)) =
        (κ - S) + u ^ (k + 2) * A d l (k + 2) (t,y) by
          rw [show S = _ from truncate_covariance k u (fun j => A d l j (t,y))]
          ring]
    refine (abs_add_le _ _).trans ((add_le_add hi hdrop').trans ?_)
    change G * envelope y * u ^ (k + 2) + E * envelope y * u ^ (k + 2) ≤ _
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [D]; linarith) (hw y)) (pow_nonneg hu.le _)

end KPZ.MeasurementExpansion
