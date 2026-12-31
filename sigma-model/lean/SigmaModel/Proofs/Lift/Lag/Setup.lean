module

public import SigmaModel.Proofs.Lift.Lag.Scales
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Spin.Rough.Scales
public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Statements.Loc.Chain
import Mathlib.Tactic.Linarith

/-! Uniform admissible-history scale bounds for L4271 and L4276–L4281. -/

public section

open Filter

namespace SigmaModel.LiftLag

structure HistoryBounds (X : TorusChain) (b B : ℕ → ℝ) (m₀ : ℕ)
    (u C₁ c Cpre : ℝ) : Prop where
  strength : ∀ i ≤ m₀, u ≤ b i
  positive : ∀ i ≤ m₀, 0 < b i
  log : ∀ i ≤ m₀, 2 ≤ Real.log (b i)
  period : ∀ i ≤ m₀, (X.per i).Long (Real.log (b i)^30)
  ratio : ∀ i < m₀, b i/2 ≤ b (i+1) ∧ b (i+1) ≤ 2*b i
  close : ∀ i < m₀, ∀ j, i ≤ j → j ≤ min m₀ (i+2+locLag (2*C₁) (b i)) →
    b i/2 ≤ b j ∧ b j ≤ 2*b i
  short : ∀ i < m₀, ((2+locLag (2*C₁) (b i) : ℕ) : ℝ)*Real.log (b i)^4 ≤ b i
  rare : ∀ i < m₀, ∀ j, i ≤ j → j ≤ m₀ →
    Real.exp (-c*Real.log (b i)^5 + Cpre*(1+Real.log (B j))^3) ≤ 1

theorem history_bounds {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 3 ≤ L)
    (hdy : IsDyadic L) {φ : ℝ → ℝ} {K : StepRules}
    (hgrid : K.grid = fun _ => ordinaryGrid φ L)
    {H P Dlog C_L M₀ Pper u C₁ c Cpre : ℝ}
    (hM : 0 < M₀) (hPper : 4 ≤ Pper) (hC₁ : 0 < C₁) (hc : 0 < c) (hpre : 0 < Cpre) :
    ∃ B₀ : ℝ, 1 < B₀ ∧
      ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
        LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
        B₀ ≤ B m₀ → HistoryBounds (rectChain t w) b B m₀ u C₁ c Cpre := by
  let γ := stiffGamma n L
  have hγ : 0 < γ := SpinPredictionBounds.gamma_pos hn (by omega)
  let M := 2*γ+2*M₀
  have hMp : 0 < M := by dsimp [M]; positivity
  obtain ⟨v, hv, hlag⟩ := lag_scales hC₁.le hMp.le hc (Cpre := Cpre)
  obtain ⟨v', hv'⟩ := eventually_atTop.mp
    (LocNear.log_bounded_by_strength 30 (show 0 < (1:ℝ) by norm_num))
  let U := max u (max v (max v' (Real.exp 2 + M)))
  let B₀ := max (M₀+U) (max (2*M₀+4) (2*γ*Pper/Real.log L))
  have hLlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  refine ⟨B₀, (show (1:ℝ) < 2*M₀+4 by linarith).trans_le
    ((le_max_left ..).trans (le_max_right ..)), ?_⟩
  intro s β b B Y J m₀ t w _ _ history hB
  have hsc := history.1
  have had := history.2.1
  have hm : m₀ < J := history.2.2.2.2.1
  have hmN : m₀ ≤ s.N := hm.le.trans had.le
  have hBbig : 2*M₀+4 ≤ B m₀ := (le_max_left ..).trans ((le_max_right ..).trans hB)
  have hgap : 2*γ*Pper ≤ B m₀*Real.log L :=
    (div_le_iff₀ hLlog).mp ((le_max_right ..).trans ((le_max_right ..).trans hB))
  have hscale := SpinPredictionBounds.period_scales hn (by omega : 2 ≤ L)
    hM.le (by linarith : 0 ≤ Pper) b B
    (fun j hj => (hsc.2.2.2 j hj).2) hmN hBbig hgap
  have hlarge (i : ℕ) (hi : i ≤ m₀) : U ≤ b i :=
    LiftChordProof.strength_lower hn (by omega) hsc hmN hi ((le_max_left ..).trans hB)
  have hUexp : Real.exp 2 ≤ U := by
    have := le_max_right u (max v (max v' (Real.exp 2+M)))
    dsimp [U]
    linarith only [hMp, le_max_right v' (Real.exp 2+M),
      le_max_right v (max v' (Real.exp 2+M)), this]
  have hbexp (i : ℕ) (hi : i ≤ m₀) : Real.exp 2 ≤ b i := hUexp.trans (hlarge i hi)
  have hpos (i : ℕ) (hi : i ≤ m₀) : 0 < b i := (Real.exp_pos _).trans_le (hbexp i hi)
  have hlog (i : ℕ) (hi : i ≤ m₀) : 2 ≤ Real.log (b i) :=
    (Real.le_log_iff_exp_le (hpos i hi)).2 (hbexp i hi)
  have hvU : v ≤ U := (le_max_left ..).trans (le_max_right ..)
  have hv'U : v' ≤ U := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hLag (i : ℕ) (hi : i ≤ m₀) := hlag (b i) (hvU.trans (hlarge i hi))
  have hside := rectChain_sides φ L t w J (by rw [← hgrid]; exact had.compatible)
  have hmargin : LocMargin L s.N m₀ (t 0) (w 0) (B m₀) Pper := by
    obtain ⟨j,_,hj⟩ := history.2.2.2.2.2.1
    exact ⟨j,hj⟩
  refine ⟨fun i hi => (le_max_left ..).trans (hlarge i hi), hpos, hlog, ?_, ?_, ?_,
    fun i hi => (hLag i hi.le).2.1, ?_⟩
  · intro i hi
    have hNon : 0 ≤ stiffGamma n L * ((m₀-i : ℕ) : ℝ) :=
      mul_nonneg hγ.le (Nat.cast_nonneg _)
    have hB₂ : 2 ≤ B i := by linarith [(hscale.1 i hi).1]
    have hiMargin := hscale.2.2 (t 0) (w 0) hmargin i hi
    have hs := SpinRough.sides_of_margin (D := 0) hL hdy
      (fun j hj => hside j (by omega)) hB₂ (hpos i hi).le
      (by linarith [(hscale.1 i hi).2.2.2.2]) (by norm_num; exact hPper) hiMargin
    have hp : Real.log (b i)^30 ≤ b i^2 := by
      have he := hv' (b i) (hv'U.trans (hlarge i hi))
      have hbi := (hscale.1 i hi).2.1
      simp only [one_mul] at he
      exact he.trans (by nlinarith)
    exact Periods.long_square _ _ _ (hp.trans hs.2.2.1) (hp.trans hs.2.2.2)
  · intro i hi
    have hMbig : M ≤ U := by
      dsimp [U]
      linarith only [Real.exp_nonneg 2, le_max_right v' (Real.exp 2+M),
        le_max_right v (max v' (Real.exp 2+M)), le_max_right u (max v (max v' (Real.exp 2+M)))]
    have hdiff := abs_le.mp (hscale.2.1 i hi)
    have hbi := hMbig.trans (hlarge i hi.le)
    have hb' := hMbig.trans (hlarge (i+1) (by omega))
    change M ≤ b i at hbi
    change M ≤ b (i+1) at hb'
    dsimp [M,γ] at hbi hb'
    constructor <;> linarith
  · intro i hi j hij hj
    let l := min m₀ (i+2+locLag (2*C₁) (b i))
    have hle : l-i ≤ 2+locLag (2*C₁) (b i) := by dsimp [l]; omega
    have hle' : ((l-i : ℕ) : ℝ) ≤ ((2+locLag (2*C₁) (b i) : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hbudget := (mul_le_mul_of_nonneg_left hle' hMp.le).trans
      (hLag i hi.le).1
    exact strength_window hMp.le
      (fun r _ hr => hscale.2.1 r (lt_of_lt_of_le hr (min_le_left ..))) hbudget j hij hj
  · intro i hi j hij hj
    have hBj := (hscale.1 j hj).2.2.1
    have hanti := SpinPredictionBounds.remaining_anti hn (by omega : 2 ≤ L)
      (hsc.2.2.2 i (by omega)).2.1 (hsc.2.2.2 j (by omega)).2.1 hij
    have hBbi : B j ≤ 2*b i := by linarith [(hscale.1 i hi.le).2.2.2.1]
    have h := Real.log_le_log (by linarith : 0 < B j) hBbi
    rw [Real.log_mul (by norm_num) (hpos i hi.le).ne'] at h
    have hcmp : 1+Real.log (B j) ≤ 3*Real.log (b i) := by
      linarith [hlog i hi.le, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    refine (Real.exp_le_exp.mpr ?_).trans (hLag i hi.le).2.2
    have hbjlog := Real.log_nonneg hBj.le
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log (B j)) hcmp 3
    linarith [mul_le_mul_of_nonneg_left hp hpre.le]

end SigmaModel.LiftLag
