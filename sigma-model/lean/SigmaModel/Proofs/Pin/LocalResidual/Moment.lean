module

public import SigmaModel.Proofs.Pin.LocalResidual.Good
public import SigmaModel.Proofs.Pin.LocalResidual.Estimate
public import SigmaModel.Proofs.Lift.FlatScore.ChartData

/-! Absorption of the score and exceptional-patch bounds in L4560–L4569. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PinLocalResidual

open Tools

theorem score_scale (b a K B Cy Cs : ℝ)
    (hb : 1 ≤ b) :
    K*(spinNoise b^2*B)*(Cy*b)*(Cs*b^(-a-2)) =
      K*B*Cy*Cs*b^(-a-2) := by
  rw [LiftFlatScore.spinNoise_sq (zero_lt_one.trans_le hb)]
  field_simp

theorem exceptional_scale (b a p K Q : ℝ) (E : ℕ)
    (hb : 1 ≤ b) (hp : 0 < p) (hQ : 0 ≤ Q) :
    K*b^E*(Q*b^(-(((E:ℝ)+a+2)*p)))^(1/p) = K*Q^(1/p)*b^(-a-2) := by
  have hb0 := zero_lt_one.trans_le hb
  rw [Real.mul_rpow hQ (by positivity), ← Real.rpow_mul hb0.le]
  have he : -(((E:ℝ)+a+2)*p)*(1/p) = -(E:ℝ)-a-2 := by field_simp; ring
  rw [he, show b^E = b^(E:ℝ) by rw [Real.rpow_natCast]]
  calc
    _ = K*Q^(1/p)*(b^(E:ℝ)*b^(-(E:ℝ)-a-2)) := by ring
    _ = _ := by rw [← Real.rpow_add hb0]; congr 2; ring

/-- A polynomial budget on the exceptional set, together with a power-small
approximation and score norm on the good set, gives a power-small finite source sum. -/
theorem sum_moment_step {Ω I G V : Type*} [MeasurableSpace Ω] [Fintype I]
    [NormedAddCommGroup V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b a p K B Cy Cs N Q : ℝ) (E : ℕ)
    (hb : 1 ≤ b) (hp : 1 ≤ p)
    (hK : 0 < K) (hB : 0 ≤ B) (hCy : 0 ≤ Cy) (hCs : 0 ≤ Cs)
    (hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (T : Finset G) (S : Finset I) (hT : (T.card:ℝ) ≤ Cy*b) (hS : (S.card:ℝ) ≤ N*b)
    (f : I → Ω → V) (score : G → Ω → ℝ) (bad : Set Ω)
    (hbad : MeasurableSet bad)
    (hμ : μ bad ≤ ENNReal.ofReal (Q*b^(-(((E:ℝ)+a+2)*p))))
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hzero : ∀ i ∉ S, ∀ q, f i q = 0)
    (hscore0 : ∀ y q, 0 ≤ score y q)
    (hscore : ∀ y ∈ T, eLpNorm (score y) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Cs*b^(-a-2)))
    (hgood : ∀ i ∈ S, ∀ q ∉ bad, ‖f i q‖ ≤ K*(spinNoise b*b^(-a-3)) +
      K*(spinNoise b^2*B)*(∑ y ∈ T, score y q))
    (hexception : ∀ i ∈ S, ∀ q ∈ bad, ‖f i q‖ ≤ K*b^E) :
    (∀ i, MemLp (f i) (ENNReal.ofReal p) μ) ∧
      (∑ i, eLpNorm (f i) (ENNReal.ofReal p) μ) ≤
        ENNReal.ofReal (N*(K+K*B*Cy*Cs+K*Q^(1/p))*b^(-a)) := by
  classical
  have hb0 := zero_lt_one.trans_le hb
  have hp0 := zero_lt_one.trans_le hp
  have hnoise : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hnoise1 : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hb)
  let u : Ω → ℝ := fun q => K*(spinNoise b^2*B)*(∑ y ∈ T, score y q)
  have hu : ∀ q, 0 ≤ u q := fun q => by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hscore0 y q)
  have hnorm : eLpNorm u (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (K*B*Cy*Cs*b^(-a-2)) := by
    refine (score_sum_norm hp (by positivity) T score hscore).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ K*(spinNoise b^2*B)*(Cy*b)*(Cs*b^(-a-2)) := by gcongr
      _ = _ := score_scale b a K B Cy Cs hb
  let A := (K+K*B*Cy*Cs+K*Q^(1/p))*b^(-a-2)
  have hA : 0 ≤ A := by positivity
  have hmem (i : I) (hi : i ∈ S) :
      MemLp (f i) (ENNReal.ofReal p) μ ∧ eLpNorm (f i) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal A := by
    obtain ⟨hm,hn⟩ := residual_moment hp (by positivity : 0 ≤ K*(spinNoise b*b^(-a-3)))
      (by positivity : 0 ≤ K*b^E)
      (by positivity : 0 ≤ Q*b^(-(((E:ℝ)+a+2)*p)))
      (by positivity : 0 ≤ K*B*Cy*Cs*b^(-a-2)) hbad (hf i) hu hμ
      (hgood i hi) (hexception i hi) hnorm
    refine ⟨hm,hn.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [exceptional_scale b a p K Q E hb hp0 hQ]
    have hbase : K*(spinNoise b*b^(-a-3)) ≤ K*b^(-a-2) := by
      calc
        _ ≤ K*(1*b^(-a-3)) := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr; linarith
    dsimp [A]
    nlinarith
  refine ⟨fun i => ?_,?_⟩
  · by_cases hi : i ∈ S
    · exact (hmem i hi).1
    · have hz : f i = 0 := funext (hzero i hi)
      rw [hz]
      exact MemLp.zero
  · refine (sum_residual_moments μ _ S f A (N*b) hA hS hzero
      (fun i hi => (hmem i hi).2)).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [A]
    have hh : b*b^(-a-2) ≤ b^(-a) := by
      conv_lhs => lhs; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb0]
      exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    calc
      _ = N*(K+K*B*Cy*Cs+K*Q^(1/p))*(b*b^(-a-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

end SigmaModel.PinLocalResidual
