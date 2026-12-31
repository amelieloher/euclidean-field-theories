module

public import KPZ.Statements.Weak.Observation
import KPZ.Proofs.Common.ExpansionBounds
import KPZ.Proofs.Observation.Expansion

/-!
# Proposition 6.13 of the original paper (Proposition 6.16 of paper 1) at a general law

The proof of `KPZ.weakRadiusMeasurements_of` (original paper), copied with the measurements at the law ν:
the expansions of order two of N and Q/u are divided, which gives 1/(2π g) to second order.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace KPZ.Observation

/-- At ν = β the general statement is Proposition 6.13 of the original paper, by definition. -/
public theorem weakRadiusMeasurementsAt_beta_iff :
    WeakRadiusMeasurementsAt observationTimeLaw ↔ KPZ.WeakRadiusMeasurements.Stmt :=
  Iff.rfl

/-- Remainder of the division `N³/(Q/u)` after order two, divided by u³. -/
private def divisionRemainder (z : Fin 7 → ℝ) : ℝ :=
  let u := z 0; let n1 := z 1; let n2 := z 2; let q1 := z 3; let q2 := z 4
  let E := z 5; let F := z 6
  let eTerms : ℝ := E^3*u^6 + 3*E^2*n1*u^4 + 3*E^2*n2*u^5 + 3*E^2*u^3 +
    3*E*n1^2*u^2 + 6*E*n1*n2*u^3 + 6*E*n1*u + 3*E*n2^2*u^4 + 6*E*n2*u^2 + 3*E
  let withF : ℝ := eTerms - 3*F*n1^2*u^2 + 3*F*n1*q1*u^2 - 3*F*n1*u - 3*F*n2*u^2 -
    F*q1^2*u^2 + F*q1*u + F*q2*u^2 - F
  let withN : ℝ := withF + n1^3 + 3*n1^2*n2*u - 3*n1^2*q1 - 3*n1^2*q2*u +
    3*n1*n2^2*u^2 + 6*n1*n2 + 3*n1*q1^2 + 3*n1*q1*q2*u - 3*n1*q2 +
    n2^3*u^3 + 3*n2^2*u - 3*n2*q1 - 3*n2*q2*u
  withN - q1^3 - q1^2*q2*u + 2*q1*q2 + q2^2*u

private theorem continuous_divisionRemainder : Continuous divisionRemainder := by unfold divisionRemainder; fun_prop

private theorem divisionRemainder_eq (u n1 n2 q1 q2 E F : ℝ) :
    (1 + n1*u + n2*u^2 + E*u^3)^3 - (1 + q1*u + q2*u^2 + F*u^3) *
      (1 + (3*n1-q1)*u + (3*n2+3*n1^2-q2-3*n1*q1+q1^2)*u^2) =
    u^3 * divisionRemainder ![u,n1,n2,q1,q2,E,F] := by
  simp [divisionRemainder]; ring

private theorem divisionRemainder_bound (K : ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ z : Fin 7 → ℝ, (∀ i, |z i| ≤ K) → |divisionRemainder z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin 7 => isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
    continuous_divisionRemainder.continuousOn
  refine ⟨max M 1, by positivity, fun z hz => ?_⟩
  have := hM z (fun i _ => abs_le.mp (hz i))
  exact (Real.norm_eq_abs _ ▸ this).trans (le_max_left _ _)

private theorem real_coefficient_bounds {k : ℕ} {C θ d l : ℝ} {A B : ℕ → ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (h : KPZ.ExpansionCoefficients (fun x : ℝ => ‖x‖ₑ) k C θ d l A B) (j : ℕ) (hj : j ≤ k) :
    |A j| ≤ C ∧ |A j - B j| ≤ C * (d ^ θ + l ^ (-θ)) := by
  obtain ⟨h1, h2⟩ := h j hj
  have e : 0 ≤ C * (d ^ θ + l ^ (-θ)) := by positivity
  constructor
  · rw [← Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp (by rw [ofReal_norm]; exact h1)
  · rw [← Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff e).mp (by rw [ofReal_norm]; exact h2)

private theorem reciprocal_measurement_bound
    {C1 K M u N Q g δ d : ℝ} {l : ℝ≥0∞}
    {A : Fin 3 → ℝ → ℝ≥0∞ → ℕ → ℝ} {B : Fin 3 → ℕ → ℝ}
    (hK1 : 1 ≤ K) (hC1K : C1 ≤ K) (hM0 : 0 < M)
    (hM1 : ∀ z : Fin 7 → ℝ, (∀ i, |z i| ≤ K) → |divisionRemainder z| ≤ M)
    (hu : 0 < u) (hu1 : u ≤ 1) (hδ : 0 ≤ δ)
    (hA : ∀ (i : Fin 3) (j : ℕ), j ≤ 2 →
      |A i d l j| ≤ K ∧ |A i d l j - B i j| ≤ K * δ)
    (hB : ∀ (i : Fin 3) (j : ℕ), j ≤ 2 → |B i j| ≤ K)
    (hN : |N - (1 + A 0 d l 1 * u + A 0 d l 2 * u ^ 2)| ≤ C1 * u ^ 3)
    (hQ : |Q / u - (1 + A 2 d l 1 * u + A 2 d l 2 * u ^ 2)| ≤ C1 * u ^ 3)
    (hNpos : 0 < N) (hQpos : 0 < Q) (hQhalf : 1 / 2 ≤ Q / u)
    (hg : g = Q / (2 * Real.pi * N ^ 3)) :
    let c₀ := 3 * B 0 1 - B 2 1
    let c₁ := 3 * B 0 2 + 3 * B 0 1 ^ 2 - B 2 2 - 3 * B 0 1 * B 2 1 + B 2 1 ^ 2
    |(2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u| ≤
      (2 * M + 30 * K ^ 2) * (u ^ 2 + δ) := by
  intro c₀ c₁
  have hQu : 0 < Q / u := div_pos hQpos hu
  -- inverse coupling
  let n1 := A 0 d l 1; let n2 := A 0 d l 2; let q1 := A 2 d l 1; let q2 := A 2 d l 2
  let E := (N - (1 + n1 * u + n2 * u ^ 2)) / u ^ 3
  let F := (Q / u - (1 + q1 * u + q2 * u ^ 2)) / u ^ 3
  have hu3 : 0 < u ^ 3 := by positivity
  have hEb : |E| ≤ K := by
    simp only [E]; rw [abs_div, abs_of_pos hu3, div_le_iff₀ hu3]
    exact hN.trans (mul_le_mul_of_nonneg_right hC1K hu3.le)
  have hFb : |F| ≤ K := by
    simp only [F]; rw [abs_div, abs_of_pos hu3, div_le_iff₀ hu3]
    exact hQ.trans (mul_le_mul_of_nonneg_right hC1K hu3.le)
  have hNE : N = 1 + n1 * u + n2 * u ^ 2 + E * u ^ 3 := by simp only [E]; field_simp; ring
  have hQF : Q / u = 1 + q1 * u + q2 * u ^ 2 + F * u ^ 3 := by simp only [F]; field_simp; ring
  let b1 := 3 * n1 - q1
  let b2 := 3 * n2 + 3 * n1 ^ 2 - q2 - 3 * n1 * q1 + q1 ^ 2
  have hG : |divisionRemainder ![u, n1, n2, q1, q2, E, F]| ≤ M := by
    apply hM1
    intro i
    fin_cases i
    · simpa [abs_of_pos hu] using hu1.trans hK1
    · exact (hA 0 1 (by norm_num)).1
    · exact (hA 0 2 le_rfl).1
    · exact (hA 2 1 (by norm_num)).1
    · exact (hA 2 2 le_rfl).1
    · exact hEb
    · exact hFb
  have key : N ^ 3 - Q / u * (1 + b1 * u + b2 * u ^ 2) = u ^ 3 * divisionRemainder ![u, n1, n2, q1, q2, E, F] := by
    rw [hNE, hQF]; exact divisionRemainder_eq u n1 n2 q1 q2 E F
  have hinv : (2 * Real.pi * g)⁻¹ - u⁻¹ - b1 - b2 * u =
      u ^ 2 * divisionRemainder ![u, n1, n2, q1, q2, E, F] / (Q / u) := by
    have e1 : (2 * Real.pi * g)⁻¹ = N ^ 3 / Q := by
      rw [hg]; have := Real.pi_pos; field_simp
    rw [e1, eq_div_iff hQu.ne']
    have e2 : u ^ 2 * divisionRemainder ![u, n1, n2, q1, q2, E, F] =
        (N ^ 3 - Q / u * (1 + b1 * u + b2 * u ^ 2)) / u := by rw [key]; field_simp
    rw [e2]; field_simp; ring
  have hfirst : |(2 * Real.pi * g)⁻¹ - u⁻¹ - b1 - b2 * u| ≤ 2 * M * u ^ 2 := by
    rw [hinv, abs_div, abs_mul, abs_of_pos (pow_pos hu 2), abs_of_pos hQu, div_le_iff₀ hQu]
    calc u ^ 2 * |divisionRemainder ![u, n1, n2, q1, q2, E, F]| ≤ u ^ 2 * M := by gcongr
      _ = 2 * M * u ^ 2 * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  have dn1 := (hA 0 1 (by norm_num)).2
  have dn2 := (hA 0 2 le_rfl).2
  have dq1 := (hA 2 1 (by norm_num)).2
  have dq2 := (hA 2 2 le_rfl).2
  have bn1 := (hA 0 1 (by norm_num)).1
  have bq1 := (hA 2 1 (by norm_num)).1
  have Bn1 := hB 0 1 (by norm_num)
  have Bq1 := hB 2 1 (by norm_num)
  have hb1 : |b1 - c₀| ≤ 4 * (K * δ) := by
    have : b1 - c₀ = 3 * (n1 - B 0 1) - (q1 - B 2 1) := by simp only [b1, c₀]; ring
    rw [this]
    calc _ ≤ |3 * (n1 - B 0 1)| + |q1 - B 2 1| := abs_sub _ _
      _ ≤ 3 * (K * δ) + K * δ := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]; gcongr
      _ = _ := by ring
  have hb2 : |b2 - c₁| ≤ 18 * K * (K * δ) := by
    have : b2 - c₁ = (3 * (n2 - B 0 2) + 3 * ((n1 + B 0 1) * (n1 - B 0 1))) +
        (-(q2 - B 2 2) - 3 * (n1 * (q1 - B 2 1))) +
        (-3 * (B 2 1 * (n1 - B 0 1)) + (q1 + B 2 1) * (q1 - B 2 1)) := by
      simp only [b2, c₁]; ring
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hKδ : 0 ≤ K * δ := mul_nonneg hK0 hδ
    have hthree : (0 : ℝ) ≤ 3 := by norm_num
    have htwoK : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK0
    have hle : K * δ ≤ K * (K * δ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK1 hKδ
    have t1 : |3 * (n2 - B 0 2)| ≤ 3 * K * (K * δ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      calc 3 * |n2 - B 0 2| ≤ 3 * (K * δ) := mul_le_mul_of_nonneg_left dn2 hthree
        _ ≤ 3 * K * (K * δ) := by linarith only [hle]
    have t2 : |3 * ((n1 + B 0 1) * (n1 - B 0 1))| ≤ 6 * K * (K * δ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_mul]
      have hsum : |n1 + B 0 1| ≤ 2 * K := (abs_add_le _ _).trans (by linarith only [bn1, Bn1])
      calc _ ≤ 3 * (2 * K * (K * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsum dn1 (abs_nonneg _) htwoK) hthree
        _ = _ := by ring
    have t3 : |-(q2 - B 2 2)| ≤ K * (K * δ) := by
      rw [abs_neg]; exact dq2.trans hle
    have t4 : |3 * (n1 * (q1 - B 2 1))| ≤ 3 * K * (K * δ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_mul]
      calc _ ≤ 3 * (K * (K * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul bn1 dq1 (abs_nonneg _) hK0) hthree
        _ = _ := by ring
    have t5 : |-3 * (B 2 1 * (n1 - B 0 1))| ≤ 3 * K * (K * δ) := by
      rw [abs_mul, abs_mul, show |(-3 : ℝ)| = 3 by norm_num]
      calc _ ≤ 3 * (K * (K * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul Bq1 dn1 (abs_nonneg _) hK0) hthree
        _ = _ := by ring
    have t6 : |(q1 + B 2 1) * (q1 - B 2 1)| ≤ 2 * K * (K * δ) := by
      rw [abs_mul]
      have hsum : |q1 + B 2 1| ≤ 2 * K := (abs_add_le _ _).trans (by linarith only [bq1, Bq1])
      exact mul_le_mul hsum dq1 (abs_nonneg _) htwoK
    rw [this]
    refine (abs_add_three _ _ _).trans ?_
    have s1 := abs_add_le (3 * (n2 - B 0 2)) (3 * ((n1 + B 0 1) * (n1 - B 0 1)))
    have s2 := abs_sub (-(q2 - B 2 2)) (3 * (n1 * (q1 - B 2 1)))
    have s3 := abs_add_le (-3 * (B 2 1 * (n1 - B 0 1))) ((q1 + B 2 1) * (q1 - B 2 1))
    linarith only [s1, s2, s3, t1, t2, t3, t4, t5, t6]
  have split : (2 * Real.pi * g)⁻¹ - u⁻¹ - c₀ - c₁ * u =
      ((2 * Real.pi * g)⁻¹ - u⁻¹ - b1 - b2 * u) + (b1 - c₀) + (b2 - c₁) * u := by ring
  rw [split]
  refine (abs_add_three _ _ _).trans ?_
  have l3 : |(b2 - c₁) * u| ≤ 18 * K * (K * δ) := by
    rw [abs_mul, abs_of_pos hu]
    calc _ ≤ 18 * K * (K * δ) * 1 := by gcongr
      _ = _ := mul_one _
  have hKδ : 0 ≤ K ^ 2 * δ := by positivity
  have hKK : K * δ ≤ K ^ 2 * δ := by
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 (by decide : 2 ≠ 0)) hδ
  calc _ ≤ 2 * M * u ^ 2 + 4 * (K * δ) + 18 * K * (K * δ) := by gcongr
    _ ≤ (2 * M + 30 * K ^ 2) * (u ^ 2 + δ) := by
      have z1 : 0 ≤ K ^ 2 * u ^ 2 := by positivity
      have z2 : 0 ≤ M * δ := by positivity
      linarith only [hKK, hKδ, z1, z2]

/-- Proposition 6.13 of the original paper (Proposition 6.16 of paper 1, coupling normalised with 2π) for
every law of observation times in (0, 1]. -/
public theorem weakRadiusMeasurements : WeakRadiusMeasurements.Stmt := by
  intro ν hν η
  obtain ⟨u2, θ, C1, hu2, hθ, hC1, A, B, hAB, hmain⟩ := scalarMeasurementsExpansion ν hν η 2
  -- enlarge the constant
  let K := 3 * C1 + 1
  have hK1 : 1 ≤ K := by simp only [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hC1K : C1 ≤ K := by simp only [K]; linarith
  have hB (i : Fin 3) (j : ℕ) (hj : j ≤ 2) : |B i j| ≤ K := by
    have h1 := ((hAB i).2 1 ⟨one_pos, le_rfl⟩ 1 le_rfl ENNReal.one_lt_top).2
    obtain ⟨a1, a2⟩ := real_coefficient_bounds hC1.le zero_le_one (by simp) h1 j hj
    simp only [ENNReal.toReal_one, Real.one_rpow] at a2
    have : |B i j| ≤ |A i 1 1 j| + |A i 1 1 j - B i j| := by
      have := abs_sub_abs_le_abs_sub (B i j) (A i 1 1 j)
      rw [abs_sub_comm (B i j)] at this; linarith
    simp only [K]; linarith
  obtain ⟨M, hM0, hM1⟩ := divisionRemainder_bound K
  let c₀ := 3 * B 0 1 - B 2 1
  let c₁ := 3 * B 0 2 + 3 * B 0 1 ^ 2 - B 2 2 - 3 * B 0 1 * B 2 1 + B 2 1 ^ 2
  let C₀ := 2 * M + 30 * K ^ 2
  refine ⟨min u2 (1 / (6 * K)), θ, C₀, c₀, c₁, lt_min hu2 (by positivity), hθ,
    by simp only [C₀]; positivity, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ u g
  have hw2 : KPZ.WeakCoupling η u2 d v :=
    {hw with coupling_le := hw.coupling_le.trans (min_le_left _ _)}
  have hu : 0 < u := hw.coupling_pos
  have huK : u ≤ 1 / (6 * K) := hw.coupling_le.trans (min_le_right _ _)
  have huK' : 6 * K * u ≤ 1 := by rwa [le_div_iff₀' (by positivity)] at huK
  have hu1 : u ≤ 1 :=
    (le_mul_of_one_le_left hu.le (by linarith only [hK1] : 1 ≤ 6 * K)).trans huK'
  obtain ⟨-, -, -, herr⟩ := hmain Ω P l ξ hξ hl hlt d v hw2 μ hμ
  have hd0 := hw.d_pos
  have hl0 : 0 ≤ l.toReal := ENNReal.toReal_nonneg
  have hco (i : Fin 3) := (hAB i).2 d ⟨hd0, hw.d_le_one⟩ l hl hlt
  let δ := d ^ θ + l.toReal ^ (-θ)
  have hδ : 0 ≤ δ := by simp only [δ]; positivity
  have hA (i : Fin 3) (j : ℕ) (hj : j ≤ 2) : |A i d l j| ≤ K ∧ |A i d l j - B i j| ≤ K * δ := by
    obtain ⟨a1, a2⟩ := real_coefficient_bounds hC1.le hd0.le hl0 (hco i).2 j hj
    exact ⟨a1.trans hC1K, a2.trans (mul_le_mul_of_nonneg_right hC1K hδ)⟩
  have hE (i : Fin 3) := KPZ.abs_quadratic_remainder hC1.le hu.le (herr i)
  have hN : |KPZ.spread μ - (1 + A 0 d l 1 * u + A 0 d l 2 * u ^ 2)| ≤ C1 * u ^ 3 := by
    have := hE 0; rw [(hco 0).1] at this; exact this
  have hV : |Observation.pointVariance ν η d v μ P ξ / u - (1 + A 1 d l 1 * u + A 1 d l 2 * u ^ 2)| ≤
      C1 * u ^ 3 := by
    have := hE 1; rw [(hco 1).1] at this; exact this
  have hQ : |Observation.measuredNoise ν η d v μ P ξ / u - (1 + A 2 d l 1 * u + A 2 d l 2 * u ^ 2)| ≤
      C1 * u ^ 3 := by
    have := hE 2; rw [(hco 2).1] at this; exact this
  clear hE herr
  let N := KPZ.spread μ
  let V := Observation.pointVariance ν η d v μ P ξ
  let Q := Observation.measuredNoise ν η d v μ P ξ
  -- order zero
  have small (i : Fin 3) (X : ℝ) (h : |X - (1 + A i d l 1 * u + A i d l 2 * u ^ 2)| ≤ C1 * u ^ 3) :
      |X - 1| ≤ 3 * K * u := by
    have b1 := (hA i 1 (by norm_num)).1
    have b2 := (hA i 2 le_rfl).1
    have hu2 : u ^ 2 ≤ u := sq_le hu.le hu1
    have hu3 : u ^ 3 ≤ u := pow_le_of_le_one hu.le hu1 (by decide)
    calc |X - 1| = |(X - (1 + A i d l 1 * u + A i d l 2 * u ^ 2)) + A i d l 1 * u +
          A i d l 2 * u ^ 2| := by congr 1; ring
      _ ≤ |X - (1 + A i d l 1 * u + A i d l 2 * u ^ 2)| + |A i d l 1 * u| + |A i d l 2 * u ^ 2| :=
          abs_add_three _ _ _
      _ ≤ K * u + K * u + K * u := by
          rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (pow_pos hu 2)]
          gcongr
          exact h.trans (mul_le_mul hC1K hu3 (by positivity) hK0.le)
      _ = _ := by ring
  have hN1 := small 0 _ hN
  have hV1 := small 1 _ hV
  have hQ1 := small 2 _ hQ
  have hNhalf : 1 / 2 ≤ N := by linarith only [(abs_le.mp hN1).1, huK']
  have hQhalf : 1 / 2 ≤ Q / u := by linarith only [(abs_le.mp hQ1).1, huK']
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hQpos : 0 < Q := (div_pos_iff_of_pos_right hu).mp (hhalf.trans_le hQhalf)
  have hNpos : 0 < N := hhalf.trans_le hNhalf
  have hg : g = Q / (2 * Real.pi * N ^ 3) := rfl
  have hKsq : K ≤ K ^ 2 := le_self_pow₀ hK1 (by decide)
  have hC₀K : 3 * K ≤ C₀ := by
    simp only [C₀]
    linarith only [hKsq, hM0, hK0]
  have scale (X : ℝ) : |X - u| = u * |X / u - 1| := by
    rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu]; congr 1; field_simp
  refine ⟨by rw [hg]; positivity, hN1.trans (mul_le_mul_of_nonneg_right hC₀K hu.le), ?_, ?_⟩
  · rw [scale V, scale Q]
    calc u * |V / u - 1| + u * |Q / u - 1| ≤ u * (3 * K * u) + u * (3 * K * u) := by gcongr
      _ = 6 * K * u ^ 2 := by ring
      _ ≤ C₀ * u ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simp only [C₀]
        linarith only [hKsq, hM0, hK0]
  have hsum : u ^ 2 + d ^ θ + l.toReal ^ (-θ) = u ^ 2 + δ := by
    exact add_assoc _ _ _
  rw [hsum]
  exact reciprocal_measurement_bound hK1 hC1K hM0 hM1 hu hu1 hδ hA hB
    hN hQ hNpos hQpos hQhalf hg

end KPZ.Observation
