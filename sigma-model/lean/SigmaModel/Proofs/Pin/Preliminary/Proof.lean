module

public import SigmaModel.Proofs.Pin.Preliminary.HistoryGrowth
public import SigmaModel.Proofs.Lift.Preliminary.Scales
public import SigmaModel.Proofs.Loc.History.Marginals

/-! PinPreliminaryGrowth, L4661–L4666. Telescope the square comparison, sum the
contracting gradient recurrence, and use the logarithmic stiffness budget. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel

open PinPreliminary
open LiftPreliminary (ScaleData scale_data log_weight_budget)

private theorem noise_log_budget {b B : ℕ → ℝ} {k : ℕ}
    (hpos : ∀ i ≤ k, 1 ≤ b i) (hB : ∀ i ≤ k, 1 ≤ B i)
    (hlog : ∀ i ≤ k, Real.log (b i) ≤ 2 * (1 + Real.log (B i)))
    (i : ℕ) :
    (∑ l ∈ Finset.Ico i k, (spinNoise (b l) * Real.log (b l)) ^ 2) ≤
      4 * (∑ l ∈ Finset.Ico i k, |(b l)⁻¹| * (1 + Real.log (B l)) ^ 2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have hlk := (Finset.mem_Ico.mp hl).2.le
  have hb : 0 < b l := zero_lt_one.trans_le (hpos l hlk)
  have hs : Real.log (b l) ^ 2 ≤ (2 * (1 + Real.log (B l))) ^ 2 :=
    (sq_le_sq₀ (Real.log_nonneg (hpos l hlk))
      (by linarith [Real.log_nonneg (hB l hlk)])).mpr (hlog l hlk)
  rw [mul_pow, SpinPredictionBounds.noise_sq hb, abs_of_nonneg (inv_nonneg.mpr hb.le)]
  calc
    _ ≤ (b l)⁻¹ * (2 * (1 + Real.log (B l))) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hb.le)
    _ = _ := by ring

private theorem one_step_covariance {n L : ℕ} [NeZero L] (R : PinRun n L)
    (X : TorusChain) (C : ℕ → Lattice → Lattice → ℝ) (i : ℕ)
    (h : (R.lift i).covariance = C i) :
    X.liftPred R.grid (fun j => (R.lift j).covariance) i 1 = X.liftPred R.grid C i 1 := by
  simp only [TorusChain.liftPred, predChain, Nat.add_zero, ObsFold.kerMul_one_left, h]

private theorem squareData_of_step {n L J : ℕ} [NeZero L] (R : PinRun n L)
    (X : TorusChain) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ) (p Cp K ρ U : ℝ)
    (ε : ℕ → ℝ) (gA : ℕ → ℝ) (F : FormClass)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
    (hfree : IsFreeTower R.grid κ C) (hκ : ∀ i, IsForm F (κ i))
    (hg : ∀ i, (R.grid i).IsRegular gA) (hX : X.IsCompatible R.grid k)
    (hrows : ∀ i j, i ≤ j → j ≤ k.val → ∀ x, ∑ y, |predBetween X R.grid C i j x y| ≤ U)
    (hcov : ∀ i < k.val, (R.lift i).covariance = C i)
    {S : Set (X.Grp k)} (hstart : PinStart X k S A)
    (hmem : ∀ i : Fin (J + 1), i.val ≤ k.val → ∀ x,
      MemLp (fun q => liftAtSite (R.atLevel X k A i q).1 x) (ENNReal.ofReal p) (R.law X J))
    (hstep : PinSquareStepAt R X (fun i => (R.lift i).covariance) k A p Cp (1-Cp⁻¹) ε)
    (hK : Cp ≤ K) (hρ : 1-Cp⁻¹ ≤ ρ) (hε : ∀ i < k.val, 0 ≤ ε i) :
    SquareData X (R.law X J) p k.val (fun i x q => liftAtSite (R.atLevel X k A i q).1 x)
      ε K ρ U (fun i => X.liftPred R.grid C i 1) (predBetween X R.grid C) := by
  refine ⟨?_, ?_, hε, hrows, predBetween_self X R.grid C, ?_, ?_, ?_⟩
  · intro j hj x
    exact hmem ⟨j, by omega⟩ hj x
  · intro x q
    rw [PinRun.atLevel_top]
    exact (hstart.2.2.1 q x).1
  · intro i j hij hj
    exact predBetween_succ hg hκ hfree i j hij (hX j hj)
  · intro j hj
    have hs := (hstep ⟨j, by omega⟩ hj).2.1
    dsimp only at hs
    refine hs.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hρ) le_rfl) ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hK (hε j hj))) le_rfl
  · intro j hj
    have hs := (hstep ⟨j, by omega⟩ hj).2.2
    dsimp only at hs
    rw [one_step_covariance R X C j (hcov j hj)] at hs
    exact hs.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hK) le_rfl)

/-- Preliminary growth from the comparison on the same regular history. -/
theorem PinPreliminaryGrowth.proof_of (hComparison : PinComparison.Stmt) :
    PinPreliminaryGrowth.Stmt := by
  intro n hn φ A F hφ
  obtain ⟨L₀c, hComparison⟩ := hComparison n hn φ A F hφ
  obtain ⟨U, L₀r, hU, hrows⟩ := LiftPredMatrices.proof A F
  refine ⟨max 3 (max L₀c L₀r), ?_⟩
  intro L _ hL hL₀ hdy K C_L σ d c C hreg hσ hc hcC
  have hL3 : 3 ≤ L := by omega
  have hLc : L₀c ≤ L := by omega
  have hLr : L₀r ≤ L := by omega
  have hgrid := hreg.2.1
  have hg i : (K.grid i).IsRegular A := by rw [hgrid]; exact hreg.1
  obtain ⟨Cr, transportMin, hCr, htransport, hComparison⟩ :=
    hComparison L hL hLc hdy K C_L σ d c C hreg hσ hc hcC
  refine ⟨Cr, transportMin, hCr, htransport, ?_⟩
  intro transport htr P Dlog H M₀ hP hH hM p hp
  obtain ⟨Cp, C₂p, hCp, hC₂p, hComparison⟩ :=
    hComparison transport htr P Dlog H M₀ hP hH hM p hp
  let Kc := max 2 Cp
  have hKc : 2 ≤ Kc := le_max_left _ _
  have hKpos : 0 < Kc := by linarith
  let ρ := 1 - Kc⁻¹
  have hρ : 0 ≤ ρ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith [inv_pos.mpr hKpos]
  obtain ⟨Cg, hCg, hgrowth⟩ := history_growth Kc ρ U hKpos.le hρ hρ' hU.le
  obtain ⟨Dsum, Tsum, hDsum, hTsum, hbudget⟩ := log_weight_budget hn hL M₀ hM.le
  let Cfinal := max Cg (4 * Cg * Dsum)
  have hCfinal : 0 < Cfinal := (by linarith : 0 < Cg).trans_le (le_max_left _ _)
  refine ⟨Cfinal, C₂p, hCfinal, hC₂p, ?_⟩
  intro M hM'
  obtain ⟨a, actionMin, liftMin, pinMin, qMin, ha, haction, hq, hComparison⟩ :=
    hComparison M hM'
  refine ⟨a, actionMin, liftMin, pinMin, qMin, ha, haction, hq, ?_⟩
  intro qScore hqScore actionOrder hactionOrder Jorder hJorder J' hJ' Cjet Cscore hCscore
  obtain ⟨Ce, P₀, hCe, hP₀, hComparison⟩ :=
    hComparison qScore hqScore actionOrder hactionOrder Jorder hJorder J' hJ' Cjet Cscore hCscore
  refine ⟨Ce, max P₀ 2, hCe, by positivity, ?_⟩
  intro Pper hPper
  obtain ⟨Bcomp, hBcomp, hComparison⟩ :=
    hComparison Pper ((le_max_left _ _).trans hPper)
  obtain ⟨Bscale, _, hscales⟩ := scale_data hn hL3 (φ := φ) hM
    ((le_max_right _ _).trans hPper) Tsum
  refine ⟨max Bcomp Bscale, hBcomp.trans_le (le_max_left _ _), ?_⟩
  intro s β b B Y κ Cfree J m₀ j t w _ _ hκ hκ0 hfree hhist hmargin hbig D hfamily hscore
  let X := rectChain t w
  let R : PinRun n L := ⟨K.grid, b, β, D, J', transport⟩
  have hm : m₀ < J := hhist.2.2.2.2.1
  have hJ : J ≤ s.N := hhist.2.1.le
  have hX : X.IsCompatible K.grid J := hhist.2.1.compatible
  have hX' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by rw [← hgrid]; exact hX
  have hsc := hscales hH hJ hm hhist.1 hX' hmargin ((le_max_right _ _).trans hbig)
  let : IsProbabilityMeasure (R.law X J) :=
    (LocHistoryMarginals.proof n hn K.grid A b β J X hX
      (fun i hi => ⟨hg i, hsc.pos i hi.le⟩)).1
  have hComp := hComparison s β b B Y κ Cfree J m₀ j t w hκ hκ0 hfree hhist hmargin
    ((le_max_left _ _).trans hbig) D hfamily hscore
  have hCp1 : 1 < Cp := hComp.1
  have hK : Cp ≤ Kc := le_max_right _ _
  have hρc : 1 - Cp⁻¹ ≤ ρ := by
    dsimp [ρ]
    linarith [inv_anti₀ hCp hK]
  have hfree' : IsFreeTower (fun _ => ordinaryGrid φ L) κ Cfree := by rwa [← hgrid]
  have hrows' i m (him : i + m ≤ J) :
      ∀ x, ∑ y, |X.liftPred K.grid Cfree i m x y| ≤ U := by
    intro x
    have hr := (hrows φ L hφ (by omega) hLr hreg.1 κ Cfree hκ hfree' i m X
      (fun l hl => hX' l (hl.trans_le him))).1.1 x
    rw [hgrid]
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs, tsum_fintype] using hr.2
  intro k hk S a₀ hstart
  obtain ⟨hmem, hstep⟩ := hComp.2 k hk S a₀ hstart
  let ε := fun i => spinNoise (b i) * Real.log (b i)
  have hε i (hi : i < k.val) : 0 ≤ ε i := by
    have hb := hsc.large i (hi.le.trans hk)
    exact mul_nonneg (SpinPredictionBounds.noise_pos (hsc.pos i (by omega))).le
      (Real.log_nonneg (hTsum.le.trans hb))
  have hrow i j (hij : i ≤ j) (hj : j ≤ k.val) :
      ∀ x, ∑ y, |predBetween X R.grid Cfree i j x y| ≤ U := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [predBetween_add]
    exact hrows' i m (by omega)
  have hcov i (hi : i < k.val) : (R.lift i).covariance = Cfree i :=
    (hfamily i (hi.trans_le hk)).1.2.2.2.2.2
  have hdata := squareData_of_step R X k a₀ p Cp Kc ρ U ε A F κ Cfree hfree hκ hg
    (fun i hi => hX i (by omega)) hrow hcov hstart hmem hstep hK hρc hε
  have hgrowth' := hgrowth X (R.law X J) p hp k.val
    (fun i x q => liftAtSite (R.atLevel X k a₀ i q).1 x) ε
    (fun i => X.liftPred R.grid Cfree i 1) (predBetween X R.grid Cfree) hdata
  intro i hi
  have hi' : i.val ≤ k.val := hi
  have hsum := (noise_log_budget (fun l hl => hTsum.le.trans (hsc.large l (hl.trans hk)))
    (fun l hl => (hsc.Bpos l (hl.trans hk)).le)
    (fun l hl => hsc.log_le l (hl.trans hk)) i.val).trans
      (mul_le_mul_of_nonneg_left (hbudget le_rfl hm.le hsc k.val hk i.val hi') (by norm_num))
  refine (hgrowth' i hi').trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hsum' : Cg * (∑ l ∈ Finset.Ico (i : ℕ) k.val, ε l ^ 2) ≤
      Cfinal * (1 + Real.log (B i)) ^ 3 := by
    have hlog : 0 ≤ 1 + Real.log (B i) := by
      linarith [Real.log_nonneg (hsc.Bpos i (hi.trans hk)).le]
    calc
      _ ≤ Cg * (4 * (Dsum * (1 + Real.log (B i)) ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = (4 * Cg * Dsum) * (1 + Real.log (B i)) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlog 3)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hsum')
    (Real.exp_pos _).le hCfinal.le

end SigmaModel
