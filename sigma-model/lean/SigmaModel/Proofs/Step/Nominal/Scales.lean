module

public import SigmaModel.Proofs.Step.Nominal.Strength

/-! Uniform scale choices for NominalTerms (L2089, L2092, L2130). -/

public section

namespace SigmaModel.Nominal

@[expose] noncomputable def nominalThreshold (s c C K : ℝ) : ℝ :=
  4 + 512*s*K + 1024*s/c + 256*K + 512/c + 100*C*K

structure NominalScales (X : StepData) (s c C K J : ℝ) : Prop where
  u_pos : 0 < X.u'
  u_le : X.u' ≤ 1
  M_pos : 0 < X.M'
  poly_load : 512*s ≤ K⁻¹*X.M'
  energy_load : 1024*s ≤ c*X.M'
  poly_tail : 256/K⁻¹ ≤ J
  energy_tail : 512/c ≤ J
  lipschitz : 5*(C*K)*(X.u'^2+4*X.b⁻¹^2) ≤ X.eps

theorem nominal_scales (X : StepData) {s c C K J : ℝ}
    (hs : 0 ≤ s) (hc : 0 < c) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hJ : nominalThreshold s c C K ≤ J) (h : X.IsLarge 4 J) :
    NominalScales X s c C K J := by
  have hK0 := zero_lt_one.trans_le hK
  have hC0 := zero_lt_one.trans_le hC
  have hJ4 : 4 ≤ J := by
    unfold nominalThreshold at hJ
    linarith [mul_nonneg (by positivity : 0 ≤ 512*s) hK0.le,
      div_nonneg (by positivity : 0 ≤ 1024*s) hc.le, div_nonneg (by norm_num : (0 : ℝ) ≤ 512) hc.le,
      mul_nonneg (by positivity : 0 ≤ 100*C) hK0.le]
  have hJp : 512*s*K ≤ J := by
    unfold nominalThreshold at hJ
    linarith [div_nonneg (by positivity : 0 ≤ 1024*s) hc.le,
      div_nonneg (by norm_num : (0 : ℝ) ≤ 512) hc.le,
      mul_nonneg (by positivity : 0 ≤ 100*C) hK0.le]
  have hJe : 1024*s/c ≤ J := by
    unfold nominalThreshold at hJ
    linarith [mul_nonneg (by positivity : 0 ≤ 512*s) hK0.le,
      div_nonneg (by norm_num : (0 : ℝ) ≤ 512) hc.le,
      mul_nonneg (by positivity : 0 ≤ 100*C) hK0.le]
  have hJpt : 256*K ≤ J := by
    unfold nominalThreshold at hJ
    linarith [mul_nonneg (by positivity : 0 ≤ 512*s) hK0.le,
      div_nonneg (by positivity : 0 ≤ 1024*s) hc.le, div_nonneg (by norm_num : (0 : ℝ) ≤ 512) hc.le,
      mul_nonneg (by positivity : 0 ≤ 100*C) hK0.le]
  have hJet : 512/c ≤ J := by
    unfold nominalThreshold at hJ
    linarith [mul_nonneg (by positivity : 0 ≤ 512*s) hK0.le,
      div_nonneg (by positivity : 0 ≤ 1024*s) hc.le,
      mul_nonneg (by positivity : 0 ≤ 100*C) hK0.le]
  have hJl : 100*C*K ≤ J := by
    unfold nominalThreshold at hJ
    linarith [mul_nonneg (by positivity : 0 ≤ 512*s) hK0.le,
      div_nonneg (by positivity : 0 ≤ 1024*s) hc.le, div_nonneg (by norm_num : (0 : ℝ) ≤ 512) hc.le]
  have hu : 0 < X.u' := h.ratioU.1.trans_le h.ratioU.2.1
  have hp : X.p ≤ X.big := by
    unfold StepData.big
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have he := eps_pos_of_large X h
  have hbig := h.normal.big
  have hU : X.u' ≤ 4*X.eps*X.big :=
    (large_u_bound X h).trans (by gcongr)
  have hU₁ : X.u' ≤ 1 := by
    refine hU.trans ?_
    calc
      _ = 4*X.big*X.eps := by ring
      _ ≤ J*X.big^4*X.eps := by
        gcongr
        simpa using pow_le_pow_right₀ hbig (show 1 ≤ 4 by decide)
      _ ≤ 1 := h.small
  have hb := zero_lt_one.trans_le h.normal.strength
  have heps := eps_sq_eq_inv X hb
  have hu2 : X.u'^2 ≤ 16*X.eps^2*X.big^2 := by
    calc
      _ ≤ (4*X.eps*X.big)^2 := pow_le_pow_left₀ hu.le hU 2
      _ = _ := by ring
  have hb2 : X.b⁻¹^2 ≤ X.eps^2 := by
    rw [← heps, ← pow_mul]
    exact pow_le_pow_of_le_one he.le (eps_le_one X h) (by decide)
  refine ⟨hu, hU₁, ?_, ?_, ?_, ?_, hJet, ?_⟩
  · have hh := hJ4.trans h.range.2
    exact_mod_cast (show (0 : ℝ) < X.M' by linarith)
  · rw [inv_mul_eq_div]
    exact (le_div_iff₀ hK0).mpr (hJp.trans h.range.2)
  · simpa only [mul_comm c] using (div_le_iff₀ hc).mp (hJe.trans h.range.2)
  · simpa using hJpt
  · have hpow : 1 ≤ X.big^2 := one_le_pow₀ hbig
    have hε2 : X.eps^2 ≤ X.eps^2*X.big^2 :=
      le_mul_of_one_le_right (sq_nonneg _) hpow
    calc
      _ ≤ 100*C*K*X.eps^2*X.big^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hu2
          (show 0 ≤ 5*(C*K) by positivity),
          mul_le_mul_of_nonneg_left (hb2.trans hε2)
            (show 0 ≤ 20*(C*K) by positivity)]
      _ ≤ (J*X.big^4*X.eps)*X.eps := by
        rw [show 100*C*K*X.eps^2*X.big^2 = 100*C*K*X.big^2*X.eps*X.eps by ring]
        gcongr; norm_num
      _ ≤ X.eps := by simpa using mul_le_mul_of_nonneg_right h.small he.le

end SigmaModel.Nominal


