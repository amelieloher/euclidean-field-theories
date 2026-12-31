module

public import KPZ.Statements.SHF.FreeEnergy
import KPZ.Proofs.SHF.FreeEnergy.LargeDisks.Many
import KPZ.Proofs.SHF.FreeEnergy.TheoremD.Units
import KPZ.Proofs.SHF.Transfer.Unconditional

/-!
# Corollary 1.2 of the SHF paper (large disks), given Theorem C

Source: `paper-shf/sections/01-introduction.tex:258-264` (Corollary 1.2 `c.BCT`), proof
`06-fluctuations.tex:200-212` (Step 2): with `θ = ϑ - γ_E + log 2`, `R = R_*(θ)` and
`T = t/(2R²) = t e^ϑ e^{-γ_E-θ_*}`, `Z^θ_{0,t/2}(B̄_{q'} × ℝ²) = R² Z^{θ_*}_{0,T}(B̄_{q'/R} × ℝ²)`
(pathwise: `measure_dilate_ball`), `γ_* T = -2c_# t e^ϑ`, and Step 1 (`many_disks`) at the scale
`T` gives the mass `≥ (t/144) e^{2(c - c_#) t e^ϑ - εκ t e^ϑ} ≥ t e^{δ' t e^ϑ}` with probability
`≥ 1 - C T^{-1/2}`.

Departure from the printed route: Step 1 is proved from Theorem C(e) (disks of radius `√T`)
instead of Lemma 6.2 passed to the limit; see `LargeDisks/Disk.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.LargeDisksProof

open TheoremDProof

/-- The real inequality of Step 2: `t e^{δ' u} ≤ R² · ½(2m+1)² T e^{(γ_* - ε)T}`. -/
theorem final_real {t u T R2 X κ cs c δ' gap ε γs : ℝ} {m : ℕ} (hR2T : R2 * T = t / 2)
    (ht : 0 < t) (hT : T = κ * u) (hu : 0 ≤ u) (hX : X = Real.exp (c * u)) (hX0 : 0 ≤ X)
    (h2m : X / 6 ≤ 2 * m + 1) (hγκ : γs * κ = -2 * cs) (hεκ : ε * κ ≤ gap / 2)
    (hgap : gap = 2 * (c - cs) - δ') (h144 : Real.log 144 ≤ gap / 2 * u) :
    t * Real.exp (δ' * u) ≤
      R2 * (((2 * m + 1) ^ 2 : ℝ) / 2 * (T * Real.exp ((γs - ε) * T))) := by
  have hsq : X ^ 2 / 36 ≤ ((2 * m + 1) ^ 2 : ℝ) := by
    have := pow_le_pow_left₀ (by positivity) h2m 2
    nlinarith
  have hexp1 : Real.exp (-(2 * cs) * u - gap / 2 * u) ≤ Real.exp ((γs - ε) * T) := by
    refine Real.exp_le_exp.2 ?_
    rw [hT]
    have : ε * κ * u ≤ gap / 2 * u := mul_le_mul_of_nonneg_right hεκ hu
    nlinarith
  have hX2 : X ^ 2 = Real.exp (2 * c * u) := by
    rw [hX, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h144' : 144 ≤ Real.exp (gap / 2 * u) := by
    calc (144 : ℝ) = Real.exp (Real.log 144) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 h144
  have hcomb : Real.exp (2 * c * u) * Real.exp (-(2 * cs) * u - gap / 2 * u) =
      Real.exp (δ' * u) * Real.exp (gap / 2 * u) := by
    rw [← Real.exp_add, ← Real.exp_add, hgap]
    congr 1
    ring
  have he0 := Real.exp_pos ((γs - ε) * T)
  have hd0 := Real.exp_pos (δ' * u)
  calc t * Real.exp (δ' * u) ≤ t / 144 * (Real.exp (δ' * u) * Real.exp (gap / 2 * u)) := by
        have h := mul_le_mul_of_nonneg_left h144'
          (le_of_lt (mul_pos (div_pos ht (by norm_num : (0 : ℝ) < 144)) hd0))
        linarith
    _ = t / 2 * (X ^ 2 / 72) * Real.exp (-(2 * cs) * u - gap / 2 * u) := by
        rw [hX2, ← hcomb]; ring
    _ ≤ t / 2 * (((2 * m + 1) ^ 2 : ℝ) / 2) * Real.exp ((γs - ε) * T) := by
        have h1 : X ^ 2 / 72 ≤ ((2 * m + 1) ^ 2 : ℝ) / 2 := by linarith
        have h2 : 0 ≤ X ^ 2 / 72 := by positivity
        have h3 : 0 < t / 2 := by positivity
        have h4 := Real.exp_pos (-(2 * cs) * u - gap / 2 * u)
        calc t / 2 * (X ^ 2 / 72) * Real.exp (-(2 * cs) * u - gap / 2 * u)
            ≤ t / 2 * (((2 * m + 1) ^ 2 : ℝ) / 2) * Real.exp (-(2 * cs) * u - gap / 2 * u) := by
              gcongr
          _ ≤ _ := by gcongr
    _ = R2 * (((2 * m + 1) ^ 2 : ℝ) / 2 * (T * Real.exp ((γs - ε) * T))) := by
        rw [← hR2T]; ring

/-- The probability bound of Step 2: `2K T^a/(εT) ≤ C' u^{-1/2}` for `T = κu ≥ 1`, `a ≤ 1/2`. -/
theorem prob_bound {K a ε κ u T C : ℝ} (hK : 0 ≤ K) (ha : a ≤ 1 / 2) (hε : 0 < ε) (hκ : 0 < κ)
    (hu : 0 < u) (hT : T = κ * u) (hT1 : 1 ≤ T) (hC : 2 * K / ε / κ ^ (1 / 2 : ℝ) ≤ C) :
    2 * (K * T ^ a / (ε * T)) ≤ C * u ^ (-(1 / 2 : ℝ)) := by
  have hT0 : 0 < T := by linarith
  have h1 : 2 * (K * T ^ a / (ε * T)) = 2 * K / ε * T ^ (a - 1) := by
    rw [Real.rpow_sub_one hT0.ne']
    field_simp
  have h2 : T ^ (a - 1) ≤ T ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have h3 : T ^ (-(1 / 2 : ℝ)) = (κ ^ (1 / 2 : ℝ))⁻¹ * u ^ (-(1 / 2 : ℝ)) := by
    rw [hT, Real.mul_rpow hκ.le hu.le, Real.rpow_neg hκ.le]
  have hu' : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu.le _
  have hK' : 0 ≤ 2 * K / ε := by positivity
  rw [h1]
  calc 2 * K / ε * T ^ (a - 1) ≤ 2 * K / ε * T ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hK'
    _ = 2 * K / ε / κ ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by rw [h3]; ring
    _ ≤ C * u ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hC hu'

end KPZ.SHF.LargeDisksProof

namespace KPZ.SHF

open LargeDisksProof TheoremDProof

/-- **Corollary 1.2 (large disks)**, given Theorem C (`c.BCT`,
`paper-shf/sections/01-introduction.tex:258-264`; proof `06-fluctuations.tex:200-212`). -/
theorem largeDisks_of (hC : TheoremC.Stmt) : LargeDisks.Stmt := by
  intro η Ω _ P _ Z₀ hZ₀ γ₀ cs c δ' hc hδ' hδ'c
  obtain ⟨T₁, K, a, hT₁, hK, ha0, ha1, hmany⟩ := many_disks hC η
  obtain ⟨δ'', T₀', C', c', -, -, -, -, hc', Cpα', -, hB⟩ := transfer_partBounds.2 η
  obtain ⟨-, -, hγu, -⟩ := hB Ω P Z₀ hZ₀
  set γs := flowFreeEnergy P Z₀ 1 with hγsdef
  have hγs : γs < 0 := by linarith
  have hγ₀ := gammaZero_thetaStar η P Z₀
  rw [← hγsdef] at hγ₀
  have hcsdef : cs = |gammaZero η (thetaStar η) P Z₀| *
      Real.exp (-Real.eulerMascheroniConstant) / 2 := rfl
  set κ := Real.exp (-Real.eulerMascheroniConstant - thetaStar η) with hκdef
  have hκ : 0 < κ := Real.exp_pos _
  have hγκ : γs * κ = -2 * cs := by
    rw [hcsdef, hγ₀, abs_of_neg (mul_neg_of_pos_of_neg (Real.exp_pos _) hγs), hκdef, thetaStar,
      sub_neg_eq_add, Real.exp_add]
    ring
  have hcs0 : 0 ≤ cs := by positivity
  set gap := 2 * (c - cs) - δ' with hgap
  have hgap0 : 0 < gap := by linarith
  set ε := min (gap / (2 * κ)) (-γs / 2) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hεneg : γs + ε < 0 := by linarith [min_le_right (gap / (2 * κ)) (-γs / 2)]
  have hεκ : ε * κ ≤ gap / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (gap / (2 * κ)) (-γs / 2)) hκ.le
    rw [← hεdef] at this
    calc ε * κ ≤ gap / (2 * κ) * κ := this
      _ = gap / 2 := by field_simp
  have hc0 : 0 < c := by linarith
  refine ⟨max (max (T₁ / κ) (Real.log 8 / c)) (max (2 * Real.log 144 / gap)
    (2 * K / ε / κ ^ (1 / 2 : ℝ))), fun ϑ t ht hCu => ?_⟩
  show ENNReal.ofReal (1 - _ * (t * Real.exp ϑ) ^ (-(1 / 2 : ℝ))) ≤
    P {ω | ENNReal.ofReal (t * Real.exp (δ' * t * Real.exp ϑ)) ≤
      dilate (unitLength η (ϑ - Real.eulerMascheroniConstant + Real.log 2)) Z₀ 0 (t / 2) ω
        (Metric.closedBall (0 : Plane) (Real.exp (c * t * Real.exp ϑ) * Real.sqrt t) ×ˢ
          Set.univ)}
  set u := t * Real.exp ϑ with hudef
  have hu1 : T₁ / κ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCu
  have hu2 : Real.log 8 / c ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCu
  have hu3 : 2 * Real.log 144 / gap ≤ u :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hCu
  have hCK : 2 * K / ε / κ ^ (1 / 2 : ℝ) ≤ max (max (T₁ / κ) (Real.log 8 / c))
      (max (2 * Real.log 144 / gap) (2 * K / ε / κ ^ (1 / 2 : ℝ))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hu0 : 0 < u := by positivity
  set R := unitLength η (ϑ - Real.eulerMascheroniConstant + Real.log 2) with hRdef
  have hR : 0 < R := unitLength_pos η _
  set T := κ * u with hTdef
  have hTR : t / 2 / R ^ 2 = T := by
    rw [hRdef, unitLength_sq, div_eq_mul_inv, ← Real.exp_neg, hTdef, hκdef, hudef]
    rw [show -(thetaStar η - (ϑ - Real.eulerMascheroniConstant + Real.log 2)) =
      (-Real.eulerMascheroniConstant - thetaStar η) + ϑ + Real.log 2 by ring, Real.exp_add,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hR2T : R ^ 2 * T = t / 2 := by
    rw [← hTR]; field_simp
  have hT1 : T₁ ≤ T := by
    rw [div_le_iff₀ hκ] at hu1
    rw [hTdef]; linarith
  have hT1' : 1 ≤ T := le_trans hT₁ hT1
  set X := Real.exp (c * u) with hXdef
  have hX8 : 8 ≤ X := by
    rw [div_le_iff₀ hc0] at hu2
    calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      _ ≤ X := Real.exp_le_exp.2 (by linarith)
  set m := ⌊(X - 1) / 6⌋₊ with hmdef
  have h6m : (6 * m + 1 : ℝ) ≤ X := by
    have := Nat.floor_le (show 0 ≤ (X - 1) / 6 by linarith)
    rw [← hmdef] at this
    linarith
  have h2m : X / 6 ≤ 2 * m + 1 := by
    have := Nat.lt_floor_add_one ((X - 1) / 6)
    rw [← hmdef] at this
    linarith
  have h144 : Real.log 144 ≤ gap / 2 * u := by
    rw [div_le_iff₀ hgap0] at hu3
    linarith
  have hprob := hmany Ω P Z₀ hZ₀ ε T m hε hεneg hT1
  set E := {ω | ENNReal.ofReal (((2 * m + 1) ^ 2 : ℝ) / 2 *
      (T * Real.exp ((γs - ε) * T))) ≤
    Z₀ 0 T ω (Metric.closedBall (0 : Plane) ((6 * m + 1) * Real.sqrt T) ×ˢ Set.univ)} with hE
  -- the event of Step 1 is contained in the event of the corollary
  have hsub : E ⊆ {ω | ENNReal.ofReal (t * Real.exp (δ' * t * Real.exp ϑ)) ≤
      dilate R Z₀ 0 (t / 2) ω (Metric.closedBall (0 : Plane)
        (Real.exp (c * t * Real.exp ϑ) * Real.sqrt t) ×ˢ Set.univ)} := by
    intro ω hω
    simp only [hE, Set.mem_ofPred_eq] at hω ⊢
    rw [measure_dilate_ball Z₀ hR, smul_zero, hTR]
    have hrad : (6 * m + 1) * Real.sqrt T ≤ Real.exp (c * t * Real.exp ϑ) * Real.sqrt t / R := by
      have hsT : Real.sqrt T * R ≤ Real.sqrt t := by
        have : Real.sqrt T * R = Real.sqrt (t / 2) := by
          rw [← hR2T, mul_comm (R ^ 2), Real.sqrt_mul (show (0 : ℝ) ≤ T by linarith) (R ^ 2),
            Real.sqrt_sq hR.le]
        rw [this]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [show c * t * Real.exp ϑ = c * u by rw [hudef]; ring, ← hXdef, le_div_iff₀ hR]
      calc (6 * m + 1) * Real.sqrt T * R ≤ X * (Real.sqrt T * R) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right h6m (by positivity)
        _ ≤ X * Real.sqrt t := mul_le_mul_of_nonneg_left hsT (by positivity)
    have hreal := final_real (R2 := R ^ 2) (m := m) (δ' := δ') hR2T ht hTdef hu0.le hXdef
      (by positivity) h2m hγκ hεκ hgap h144
    rw [show δ' * t * Real.exp ϑ = δ' * u by rw [hudef]; ring]
    calc ENNReal.ofReal (t * Real.exp (δ' * u))
        ≤ ENNReal.ofReal (R ^ 2 * (((2 * m + 1) ^ 2 : ℝ) / 2 *
          (T * Real.exp ((γs - ε) * T)))) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (((2 * m + 1) ^ 2 : ℝ) / 2 *
          (T * Real.exp ((γs - ε) * T))) := ENNReal.ofReal_mul (sq_nonneg R)
      _ ≤ ENNReal.ofReal (R ^ 2) * Z₀ 0 T ω
          (Metric.closedBall (0 : Plane) ((6 * m + 1) * Real.sqrt T) ×ˢ Set.univ) := by
          gcongr
      _ ≤ _ := by gcongr
  -- the probability
  have hb := prob_bound hK ha1 hε hκ hu0 hTdef hT1' hCK
  have hC0 : 0 ≤ max (max (T₁ / κ) (Real.log 8 / c)) (max (2 * Real.log 144 / gap)
      (2 * K / ε / κ ^ (1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (le_trans (by positivity) hCK) (Real.rpow_nonneg hu0.le _)
  have h1 : 1 ≤ P E + P {ω | ¬ ENNReal.ofReal (((2 * m + 1) ^ 2 : ℝ) / 2 *
      (T * Real.exp ((γs - ε) * T))) ≤
      Z₀ 0 T ω (Metric.closedBall (0 : Plane) ((6 * m + 1) * Real.sqrt T) ×ˢ Set.univ)} := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P (E ∪ {ω | ¬ ENNReal.ofReal (((2 * m + 1) ^ 2 : ℝ) / 2 *
          (T * Real.exp ((γs - ε) * T))) ≤ Z₀ 0 T ω (Metric.closedBall (0 : Plane)
            ((6 * m + 1) * Real.sqrt T) ×ˢ Set.univ)}) := by
          refine measure_mono fun ω _ => ?_
          by_cases h : ω ∈ E
          · exact Or.inl h
          · exact Or.inr h
      _ ≤ _ := measure_union_le _ _
  calc ENNReal.ofReal (1 - max (max (T₁ / κ) (Real.log 8 / c)) (max (2 * Real.log 144 / gap)
        (2 * K / ε / κ ^ (1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ)))
      = 1 - ENNReal.ofReal (max (max (T₁ / κ) (Real.log 8 / c)) (max (2 * Real.log 144 / gap)
        (2 * K / ε / κ ^ (1 / 2 : ℝ))) * u ^ (-(1 / 2 : ℝ))) := by
        rw [ENNReal.ofReal_sub _ hC0, ENNReal.ofReal_one]
    _ ≤ 1 - P {ω | ¬ ENNReal.ofReal (((2 * m + 1) ^ 2 : ℝ) / 2 *
          (T * Real.exp ((γs - ε) * T))) ≤ Z₀ 0 T ω (Metric.closedBall (0 : Plane)
            ((6 * m + 1) * Real.sqrt T) ×ˢ Set.univ)} :=
        tsub_le_tsub_left (hprob.trans (ENNReal.ofReal_le_ofReal hb)) 1
    _ ≤ P E := tsub_le_iff_right.2 h1
    _ ≤ _ := measure_mono hsub

end KPZ.SHF
