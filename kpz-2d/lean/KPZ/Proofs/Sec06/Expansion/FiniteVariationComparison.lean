module

public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.FiniteComparison
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.Expansion.GaussianWindow
import KPZ.Proofs.Sec06.Expansion.ComparisonGrowth
import KPZ.Proofs.Sec06.Expansion.OutputWindow
import KPZ.Proofs.Sec06.Expansion.VariationTests
import KPZ.Proofs.Sec06.Expansion.HeightCancellation
import KPZ.Proofs.Sec06.Expansion.WindowRate
import KPZ.Proofs.Sec06.OneStep.Adjoint

/-! The finite annular comparison in ordinary variation on the lifted
space, sufficient to take the simultaneous limits in Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Trial OneStep

private theorem projected_polynomial {η : Mollifier} {K n N n₀ n₁ n₂ r₁ r₂ : ℕ}
    {A : ℝ} {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ} {d T : ℝ} {l : ℝ≥0∞}
    {P : ℕ → PositionMeasures (n₀+n₁+n₂)}
    (D : PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hs : 0 < smoothingSchedule l T N)
    (hm : n₀+n₁+n₂ ≤ n) {j : ℕ} (hj : j ≤ K) : IsProjectedMeasure l (P j) := by
  rw [D.polynomial,observationPolynomialCoefficient]
  refine projected_sum _ _ (fun a ha => ?_)
  have ha' := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  exact ((D.output a (ha'.trans hj)).2 _ (D.interval_projected hl hlt hs N 0 _
    (j-a) (by omega) (by omega) (by omega))).1

private theorem integrateSigned_test_sub {n : ℕ} (ν ρ : PositionMeasures n)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hB : ∀ X, |f X| ≤ 1) :
    integrateSigned (ν-ρ) f = integrateSigned ν f - integrateSigned ρ f :=
  VectorMeasure.integral_sub_vectorMeasure
    (signedIntegrable_bdd ν hf hB) (signedIntegrable_bdd ρ hf hB)

/-- Over the shared window the variation difference is geometrically small
in the truncation length. The rate may be chosen before enlarging the
minimum length. -/
public theorem finitePolynomial_windowVariation (η : Mollifier) (K n : ℕ)
    {A αmax c : ℝ} (hA : 1 ≤ A) (hαmax : 0 ≤ αmax) (hc : 0 < c)
    {αs : ℕ → ℕ → ℝ} {αo : ℕ → ℕ → ℕ → ℝ}
    (hαs : ∀ m q, 3 ≤ αs m q) (hαo : ∀ m r q, 3 ≤ αo m r q)
    (hmaxs : ∀ m ≤ n+2*K, ∀ q < K, αs m q ≤ αmax)
    (hmaxo : ∀ m ≤ n, ∀ r ≤ n, ∀ q < K, αo m r q ≤ αmax) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ {d e : ℝ}, 0 < d → d ≤ 1 → 0 < e → e ≤ 1 → ∀ {N : ℕ}, N₀ ≤ N →
    2*d ≤ Real.exp (-(αmax*N)) → 2*e ≤ Real.exp (-(αmax*N)) →
    ∀ {l L : ℝ≥0∞}, 1 ≤ l → l < ⊤ → 1 ≤ L → L < ⊤ →
    (2:ℝ)^(N+2) ≤ l.toReal → (2:ℝ)^(N+2) ≤ L.toReal →
    ∀ {T : ℝ}, T ∈ Icc 0 1 → ∀ {n₀ n₁ n₂ r₁ r₂ : ℕ}, n₀+n₁+n₂+r₁+r₂ ≤ n →
    ∀ {P Q : ℕ → PositionMeasures (n₀+n₁+n₂)},
    PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ P →
    PolynomialData η K n A αs αo e L T N n₀ n₁ n₂ r₁ r₂ Q →
    ∀ j ≤ K, weightedVariation 1 (P j-Q j) ≤ ENNReal.ofReal ((4*(n:ℝ)+2)*Real.exp (-c*N)) := by
  obtain ⟨γ,A₀,C,hγ,hA₀,hC,hcmp⟩ := finitePolynomial_twoPeriods η K n
  obtain ⟨B,hB,hamp⟩ := comparisonPrefactor_exponential hA hA₀ hC hαmax K
  let γ' := min γ (1/128)
  have hγ' : 0 < γ' := lt_min hγ (by norm_num)
  obtain ⟨N₀,hN₀⟩ := exceptionalMass_absorbs_growth (B := B) hc hγ'
  refine ⟨max 1 N₀,le_max_left _ _,?_⟩
  intro d e hd hd₁ he he₁ N hN hda hea l L hl hlt hL hLt hlN hLN T hT n₀ n₁ n₂ r₁ r₂ hm P Q D E j hj
  have hs : 0 < (2:ℝ)^N*(1+T) := mul_pos (by positivity) (by linarith only [hT.1])
  have hsP := schedule_before_torus_scale hlt hT hlN N le_rfl
  have hsQ := schedule_before_torus_scale hLt hT hLN N le_rfl
  have hp := projected_polynomial D hl hlt (hsP ▸ hs) (by omega) hj
  have hq := projected_polynomial E hL hLt (hsQ ▸ hs) (by omega) hj
  apply ordinaryVariation_le_of_tests
  intro f hf hbf
  obtain ⟨hfp,hfP⟩ := projected_unitTest hl hlt hf hbf
  obtain ⟨hfq,hfQ⟩ := projected_unitTest hL hLt hf hbf
  rw [integrateSigned_test_sub _ _ hf hbf,← hfP _ hp,← hfQ _ hq]
  apply ENNReal.ofReal_le_ofReal
  let z := min l.toReal L.toReal
  let U := A * (1+(N:ℝ))^A
  let H := A₀ * Real.exp (2*αmax*N)
  let R := (((K:ℝ)+1)*C)^(N+1)*(U*H)^j
  let Δ := Real.exp (-γ'*z^2/(2^N))
  have hΔ : 0 ≤ Δ := (Real.exp_pos _).le
  have htail₁ : Real.exp (-(z/4)^2/8) ≤ Δ := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul,neg_div,neg_div,neg_le_neg_iff,div_le_iff₀ (by positivity : 0 < (2:ℝ)^N)]
    have hh := mul_le_mul_of_nonneg_right (min_le_right γ (1/128)) (sq_nonneg z)
    have hpow : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
    have ht := le_mul_of_one_le_right (show 0 ≤ (1/128:ℝ)*z^2 by positivity) hpow
    nlinarith only [hh,ht]
  have htail₂ : Real.exp (-γ*z^2/(2^N)) ≤ Δ :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg z)) (by positivity))
  have h := hcmp hA hαmax hαs hαo hmaxs hmaxo hd hd₁ he he₁
    ((le_max_left _ _).trans hN) hda hea hl hlt hL hLt hlN hLN hT hm D E j hj _ hfp _ hfq
  have hm' : (n₀+n₁+n₂:ℕ) ≤ n := by omega
  have hDiff := freeOutput_projection_test_difference hl hlt hL hLt hT hf hbf
  have htest : (∫ X, |(f ∘ projectPositions l) X - (f ∘ projectPositions L) X|
      ∂freeOutputLaw T n₀ n₁ n₂) ≤ 4*(n:ℝ)*Δ :=
    hDiff.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm') (by norm_num))
      htail₁ (Real.exp_pos _).le (by positivity))
  calc
    _ ≤ _ := h
    _ ≤ R * (4*(n:ℝ)*Δ + (N+1)*(2*Δ)) :=
      mul_le_mul_of_nonneg_left (add_le_add htest
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail₂ (by norm_num))
          (by positivity))) (by positivity)
    _ ≤ (4*(n:ℝ)+2)*(R*(N+1)*Δ) := by
      have hh : (1:ℝ) ≤ N+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
      have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ R*4*(n:ℝ)*Δ by positivity)
      nlinarith only [hh']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right (hamp hj) hΔ).trans
        (hN₀ N ((le_max_right _ _).trans hN) z (le_min hlN hLN))

end KPZ.Expansion
