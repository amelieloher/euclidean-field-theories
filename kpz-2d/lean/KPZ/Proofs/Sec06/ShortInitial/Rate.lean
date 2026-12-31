module

public import KPZ.Proofs.Sec06.ShortInitial.TestBounds
public import KPZ.Proofs.Sec06.ShortInitial.WeightComparison

/-! The projected planar limit and the rate after weighting and taking marginals. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

public theorem assemble_rate {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {T : ℝ} (hT : T ∈ Icc 0 1) {d θ C D K : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hC : 0 < C) (hK : 0 < K) (k n N : ℕ) (a : ObservationShape) (ha : a.size ≤ n)
    (hD : coefficientSum k n * (2^n * C + 4^N * K * C) ≤ D)
    (A B : ∀ s, PositionMeasures (augmented a s).positions)
    (hp : IsProjectedMeasure l (assemble a k l T A))
    (hAB : ∀ s ∈ terms a k, weightedVariation 1 (A s - (B s).map (projectPositions l)) ≤
      ENNReal.ofReal (C * (d ^ θ + l.toReal ^ (-θ))))
    (hB : ∀ s ∈ terms a k, weightedVariation (fun X => Real.exp (radius ⊤ X ^ 2 / C))
      (B s) ≤ ENNReal.ofReal C)
    (hw : ∀ s ∈ terms a k, ∀ X, |weight a s l T X - weight a s ⊤ T X| ≤
        4^N * K * l.toReal⁻¹ * Real.exp (radius ⊤ X ^ 2 / C)) :
    weightedVariation 1 (assemble a k l T A - (assemble a k ⊤ T B).map (projectPositions l)) ≤
      ENNReal.ofReal (D * (d ^ min θ 1 + l.toReal ^ (-min θ 1))) := by
  have hL : 1 ≤ l.toReal := by simpa using ENNReal.toReal_mono hlt.ne hl
  have hpos := zero_lt_one.trans_le hL
  let R := d ^ min θ 1 + l.toReal ^ (-min θ 1)
  have hR : 0 ≤ R := by unfold R; positivity
  have hr : d ^ θ + l.toReal ^ (-θ) ≤ R :=
    add_le_add (Real.rpow_le_rpow_of_exponent_ge hd hd' (min_le_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _)))
  have hi : l.toReal⁻¹ ≤ R := by
    refine le_trans ?_ (le_add_of_nonneg_left (Real.rpow_nonneg hd.le _))
    simpa only [Real.rpow_neg hpos.le, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right θ 1))
  apply dual hl hlt (Expansion.projected_sub hp (project_eq hl hlt _))
  intro f hf hper hb
  rw [signed_sub _ _ hf hb, project_integral hl _ hf hb]
  simp only [periodic_project hl hper]
  rw [assemble_integral a k hl T A hf hb, assemble_integral a k le_top T B hf hb,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD hR)
  rw [mul_assoc (coefficientSum k n)]
  apply scalar_sum_bound a k n ha _ (by positivity)
  intro s hs
  let F (p : ℝ≥0∞) := fun X => weight a s p T X * f (forget a s X)
  obtain ⟨hm, hpf, hbf⟩ := lifted_test a s hl hT hf hper hb
  obtain ⟨hm', _, hbf'⟩ := lifted_test a s le_top hT hf (by
    rintro β hβ X
    have hz : β = 0 := by
      funext i
      obtain ⟨u, hu⟩ := hβ i
      simp [← hu]
    rw [hz, add_zero]) hb
  have first : |integrateSigned (A s) (F l) - integrateSigned (B s) (F l)| ≤ 2^n * C * R := by
    have hh := signed_bound_one (by positivity : 0 ≤ C * (d^θ + l.toReal^(-θ)))
      (by positivity : (0 : ℝ) ≤ 2^a.positions) (hAB s hs) hbf
    rw [signed_sub _ _ hm hbf, project_integral hl _ hm hbf] at hh
    simp only [periodic_project hl hpf] at hh
    refine hh.trans ?_
    rw [← mul_assoc]
    have hn : a.positions ≤ n := by unfold ObservationShape.size at ha; omega
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hC.le)
      hr (by positivity) (by positivity)
  have second : |integrateSigned (B s) (F l) - integrateSigned (B s) (F ⊤)| ≤ 4^N*K*C*R := by
    have he : integrateSigned (B s) (fun X => F l X - F ⊤ X) =
        integrateSigned (B s) (F l) - integrateSigned (B s) (F ⊤) :=
      VectorMeasure.integral_fun_sub (signed_bounded _ hm hbf) (signed_bounded _ hm' hbf')
    rw [← he]
    refine le_trans (signed_bound hC.le (by positivity : 0 ≤ 4^N*K*l.toReal⁻¹) (hB s hs) ?_) ?_
    · intro X
      unfold F
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hw s hs X)
    · rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [add_mul]
  exact (abs_sub_le _ (integrateSigned (B s) (F l)) _).trans (add_le_add first second)

end KPZ.ShortInitial
