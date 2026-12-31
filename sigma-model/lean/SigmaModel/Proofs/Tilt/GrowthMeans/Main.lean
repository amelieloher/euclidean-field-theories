module

public import SigmaModel.Statements.Tilt.Growth
public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Proofs.Tilt.BlockVariance.Proof
public import SigmaModel.Proofs.Tilt.GrowthMeans.Step
public import SigmaModel.Proofs.Tilt.GrowthMeans.Bounds

/-!
# TiltGrowthMeans, P2:L5503–5506 (proof at P2:L5465–5506)

The conditional means of the logarithm of the gain and of the local cost under one actual reverse
step. The statement is proved from `ConditionalInverse`.

The order of the constants: the covariance constant of the block (TiltBlockVariance), the
prediction constant and the edge-average constant at the rate `aPred/4` precede `L`; the rate
`α` of the step, the moment constant and the radii follow the core; the clock follows the rules.
-/

public section

noncomputable section

namespace SigmaModel

open MeasureTheory Compact Stiff Cal Tilt TiltGrowthMeans

/-- The product of the spin exponent and the stiffness step. -/
private theorem spinNu_mul_stiffGamma (d L : ℕ) (hd : 2 ≤ d) :
    spinNu (d+1) 1 * stiffGamma (d+1) L = d * (Real.log L / (2*Real.pi)) / 2 := by
  have h : ((d : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have e1 : spinNu (d+1) 1 = d / ((d : ℝ) - 1) / 2 := by
    unfold spinNu harmonicExponent
    push_cast
    congr 2 <;> ring
  have e2 : stiffGamma (d+1) L = ((d : ℝ) - 1) * Real.log L / (2*Real.pi) := by
    unfold stiffGamma
    push_cast
    ring
  rw [e1, e2]
  field_simp

theorem TiltGrowthMeans.proof_of (h₁ : ConditionalInverse.Stmt) : TiltGrowthMeans.Stmt := by
  intro k hn hφ _ hcsp _ hα _ _ _ hc hB haP _ _ _ _
  obtain ⟨d, hdk⟩ : ∃ d, k.n = d+1 := ⟨k.n - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  obtain ⟨Cbv, hCbv, Hbv⟩ := TiltBlockVariance.proof k.n hn k.φ hφ k.B k.aPred hB haP
  obtain ⟨Kp, hKp, Hpred⟩ := exists_predict_bounds haP hB
  obtain ⟨KP, hKP0, HKP⟩ := exists_edgeAverage_sq_le (α := k.aPred/4) (by positivity)
  obtain ⟨L₀, hL₀, Hstep⟩ := exists_step_pairs h₁ k hn hφ hcsp hα hc hB haP
    (K2 := 4*Kp) (by positivity)
  have hS0 := S0_nonneg
  have hC4 := C4_pos
  obtain ⟨A1, hA1⟩ : ∃ A, A = (d : ℝ) * Cbv / 2 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A, A = 4 * Kp^2 * KP := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A, A = 4 * S0 * d * Cbv := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ A, A = 132 * 18 * 64 * Kp^2 * KP * C4 * S0 := ⟨_, rfl⟩
  have hA10 : 0 ≤ A1 := by rw [hA1]; positivity
  have hA20 : 0 ≤ A2 := by rw [hA2]; positivity
  have hA30 : 0 ≤ A3 := by rw [hA3]; positivity
  have hA40 : 0 ≤ A4 := by rw [hA4]; positivity
  refine ⟨1 + A1 + A2 + A3 + A4, L₀, by linarith, by omega, fun L hL hLd core hcore hcoreL => ?_⟩
  obtain ⟨α, M, τ₀, σ₀, hα0, hαa, hM, hτ₀, hσ₀, Hr⟩ := Hstep L hL hLd core hcore hcoreL
  have hcore' := hcore
  simp only [RuleCore.starred, Prod.mk.injEq] at hcore'
  obtain ⟨hcn, hcφ, -, -, -, -, -, -, -, -, -, hcB, hcaP⟩ := hcore'
  obtain ⟨CLbv, hCLbv, Hbv'⟩ := Hbv L (by omega) hLd core hcn hcoreL hcφ hcB hcaP
  obtain ⟨Kα, hKα0, HKα⟩ := exists_edgeAverage_sq_le hα0
  obtain ⟨B1, hB1⟩ : ∃ A, A = (d : ℝ) * CLbv / 2 + M := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ A, A = 2 * M * Kα := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ A, A = 4 * S0 * (d * CLbv + M) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ A, A = 132 * 64 * C4 * S0 * M * Kα := ⟨_, rfl⟩
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  have hB30 : 0 ≤ B3 := by rw [hB3]; positivity
  have hB40 : 0 ≤ B4 := by rw [hB4]; positivity
  refine ⟨1 + B1 + B2 + B3 + B4, τ₀, σ₀, by linarith, hτ₀, hσ₀, fun r hr hv hrad => ?_⟩
  obtain ⟨H₀, hH₀, Hs⟩ := Hr r hr hv hrad
  refine ⟨H₀, hH₀, fun s hs D hH E hEv i V hV x => ?_⟩
  have S := Hs s hs D hH E hEv i V hV
  have hCI := hEv.1
  have hbv := Hbv' r hr hv (freeInput_of_valid hv) s hs D hCI i
  have hrn : r.n = d+1 := by rw [hr, hcn, hdk]
  have hrL : r.L = L := by rw [hr, hcoreL]
  have hraP : r.aPred = k.aPred := by rw [hr, hcaP]
  have hrB : r.B = k.B := by rw [hr, hcB]
  have hrφ : r.φ = k.φ := by rw [hr, hcφ]
  have hφr : IsBump r.φ := hrφ.symm ▸ hφ
  have hsn : s.n = d+1 := hCI.1.trans hrn
  have hsL : s.L = L := hCI.2.1.trans hrL
  obtain ⟨sn, sL, sH, sβ, sD₀, sR, smesh⟩ := s
  dsimp only at hsn hsL
  subst sn
  intro y dd
  have hgL : (Schedule.grid _ hs true i).L = L := hsL
  have hτ : 0 ≤ r.t.τ := by
    have h := hrad.1
    exact h.le
  have hbound : (Schedule.grid _ hs true i).PredictionBound r.φ (D.incoming true i).K
      k.aPred k.B := by
    rw [← hraP, ← hrB]
    exact S.pred
  have hnear : ∀ a : ℝ, 0 ≤ a → a ≤ k.aPred/4 →
      PredictNear (Schedule.grid _ hs true i) r.φ (D.incoming true i).K V Kp a := by
    intro a ha0 ha
    have h := Hpred _ S.legal _ _ _ hbound S.sum_P V a ha0 ha
    exact ⟨h.1, h.2⟩
  have hP := hnear (k.aPred/4) (by positivity) le_rfl
  have hPα := hnear α hα0.le hαa
  have : NeZero (Schedule.grid _ hs true i).coarse := (Schedule.grid _ hs true i).coarse_pos
  have : NeZero ((⟨d+1, sL, sH, sβ, sD₀, sR, smesh⟩ : Schedule).sideAt true i.succ) :=
    Schedule.levelNeZero _ hs true i.succ
  have hvar := hbv.2 y
  have hgain := step_gain_bound (d := d) hφr S (αP := k.aPred/4) (KP := KP) (Kα := Kα)
    (Cbv := Cbv) (CLbv := CLbv) hKp.le hM.le hτ hCLbv.le hP hPα y (HKP _ _ V y)
    (HKα _ _ V y) (by rw [hgL, hrφ]; exact hvar)
  have hcost := step_cost_bound (d := d) S (αP := k.aPred/4) (KP := KP) (Kα := Kα)
    (Cbv := Cbv) (CLbv := CLbv) hKp.le hM.le hτ hKP0.le hKα0.le hCbv.le hCLbv.le hP hPα
    (HKP _ _ V) (HKα _ _ V) (by rw [hrφ]; exact hbv.1) x
  obtain ⟨e, hee⟩ : ∃ e, e = edgeCost (R := (Schedule.grid _ hs true i).coarse) (n := d+1) V y :=
    ⟨_, rfl⟩
  have edd : dd = e := hee.symm
  rw [edd]
  rw [← hee] at hgain hcost
  have hb : 0 < D.b i.val := zero_lt_one.trans_le S.strength
  have he : 0 ≤ e := by
    rw [hee]
    exact GrowthAsm.edgeCost_nonneg _ _
  have hR : 0 ≤ D.b i.val ^ (-(3/2 : ℝ)) := Real.rpow_nonneg hb.le _
  have hτe : 0 ≤ r.t.τ * e := mul_nonneg hτ he
  have hsum : ∀ c : ℝ, 0 ≤ c → c ≤ 1 + B1 + B2 + B3 + B4 →
      c * D.b i.val ^ (-(3/2 : ℝ)) ≤ (1 + B1 + B2 + B3 + B4) * D.b i.val ^ (-(3/2 : ℝ)) :=
    fun c _ h => mul_le_mul_of_nonneg_right h hR
  constructor
  · refine hgain.trans ?_
    rw [hrn, hrL, spinNu_mul_stiffGamma d L hd, hgL, ← hA1, ← hA2, ← hB1, ← hB2]
    have h2 : ((d : ℝ) * (Real.log L / (2*Real.pi)) / 2 + A1) / D.b i.val ≤
        (d * (Real.log L / (2*Real.pi)) / 2 + (1 + A1 + A2 + A3 + A4)) / D.b i.val :=
      div_le_div_of_nonneg_right (by linarith) hb.le
    have h3 : A2 * e ≤ (1 + A1 + A2 + A3 + A4) * e :=
      mul_le_mul_of_nonneg_right (by linarith) he
    have h4 := hsum B1 hB10 (by linarith)
    have h5 : B2 * (r.t.τ * e) ≤ (1 + B1 + B2 + B3 + B4) * (r.t.τ * e) :=
      mul_le_mul_of_nonneg_right (by linarith) hτe
    linarith
  · refine hcost.trans ?_
    rw [hrL, hgL, ← hA3, ← hA4, ← hB3, ← hB4]
    have h2 : A3 / D.b i.val ≤ (1 + A1 + A2 + A3 + A4) / D.b i.val :=
      div_le_div_of_nonneg_right (by linarith) hb.le
    have h3 : A4 / (L : ℝ)^2 * e ≤ (1 + A1 + A2 + A3 + A4) / (L : ℝ)^2 * e :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) he
    have h4 := hsum B3 hB30 (by linarith)
    have h5 : B4 * (r.t.τ * e) ≤ (1 + B1 + B2 + B3 + B4) * (r.t.τ * e) :=
      mul_le_mul_of_nonneg_right (by linarith) hτe
    linarith

end SigmaModel
