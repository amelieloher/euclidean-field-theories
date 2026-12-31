module

public import SigmaModel.Statements.Mass.Local
public import SigmaModel.Proofs.Mass.LocalCost.Estimate
public import SigmaModel.Proofs.Mass.LocalCost.Transfer
public import SigmaModel.Proofs.Mass.LocalPeriod.Period
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # MassLocalCost (l.mass.local, L6248, L6262, L6269). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace MassLocalCost

private theorem lower_exponent {n R : ℕ} [NeZero R] (hn : 3 ≤ n) (β : ℝ)
    {p : ℝ} (hp : 2 ≤ p) (F : Config (Site R R) n → ℝ) :
    eLpNorm F (ENNReal.ofReal p) (torusLaw β R R n) ≤
      eLpNorm F (ENNReal.ofReal (4 * p)) (torusLaw β R R n) := by
  have := isProbabilityMeasure_torusLaw (by omega : 0 < n) β R R
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))

private theorem trace_of_ratio {n R v : ℕ} [NeZero R] (hn : 3 ≤ n)
    (hv : 0 < v) {β p K : ℝ} (hβ : 0 < β) (o : Site R R)
    (h : eLpNorm (FormCalc.traceRatio (n := n) β v o v) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal K) :
    let F := fun q => traceCost (condLaw β (square o v) q) (β / (v : ℝ) ^ 2)
    AEMeasurable F (torusLaw β R R n) ∧
      eLpNorm F (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (((n : ℝ) - 1) * K) := by
  have hd : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hm := (FormCalc.TraceRatioBounds.proof n R R (by omega) β hβ o v hv).1 v hv'
  have he : (fun q : Config (Site R R) n =>
      traceCost (condLaw β (square o v) q) (β / (v : ℝ) ^ 2)) =
      ((n : ℝ) - 1) • FormCalc.traceRatio β v o v := by
    funext q
    change _ = ((n : ℝ) - 1) * (_ / ((n : ℝ) - 1))
    field_simp
  dsimp only
  rw [he]
  refine ⟨(hm.1.const_smul _).aemeasurable, ?_⟩
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hd.le, ENNReal.ofReal_mul hd.le]
  gcongr

end MassLocalCost

open MassLocalCost in
theorem MassLocalCost.proof_of (hcost : CostTraceRate.Stmt) : MassLocalCost.Stmt := by
  intro n hn
  obtain ⟨L₀, hL₀, hcost⟩ := hcost n hn
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL hdy
  have hL2 := hL₀.trans hL
  obtain ⟨H₀, hH₀, hcost⟩ := hcost L hL hdy
  refine ⟨max 2 H₀, le_max_left _ _, ?_⟩
  intro H hH mStar hm a C₀ ha hC₀ p hp
  have hH2 := (le_max_left 2 H₀).trans hH
  obtain ⟨A, Bc, hA, hBc, hb⟩ := hcost H ((le_max_right 2 H₀).trans hH)
    (4 * p) 1 (by linarith) le_rfl
  obtain ⟨Bp, hBp, hper⟩ := MassLocalPeriod.proof n L hn hL2 hdy H hH2 mStar hm a C₀ ha hC₀ 1
    le_rfl 1 zero_lt_one
  obtain ⟨D, hD, hside⟩ := MassSides.proof C₀ hC₀
  let d := max 1 D
  have hd : 1 ≤ d := le_max_left _ _
  let C := ((n : ℝ) - 1) * (d * (1 + A))
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  refine ⟨C, max Bc Bp, by dsimp [C]; positivity, hBc.trans (le_max_left _ _), ?_⟩
  intro β B j R _ hg hB hr i hi o
  have hβ : 0 < β := by linarith [hg.1]
  have hiN := hi.trans hg.2.1
  have hBi := SpinPredictionBounds.remaining_anti hn hL2
    (hg.2.2 i hiN) (hg.2.2 j hg.2.1) hi
  have hBc' := (le_max_left Bc Bp).trans (hB.trans hBi)
  have hBp' := (le_max_right Bc Bp).trans (hB.trans hBi)
  have hB1 : 1 ≤ B i := hBc.trans hBc'
  have hv : 0 < L ^ i := pow_pos (by omega) _
  let v := L ^ i
  let K := (1 + A) * (B i / β)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have direct (T : ℕ) [NeZero T] (hT : 3 ≤ T) (hdiv : L ^ i ∣ T) (x : Site T T) :
      eLpNorm (FormCalc.traceRatio (n := n) β v x v) (ENNReal.ofReal (4 * p))
        (torusLaw β T T n) ≤ ENNReal.ofReal K := by
    have ht := hb β hg.1 i hiN (B i) (hg.2.2 i hiN) hBc' T hT hdiv x
    have ht' : TraceBound (n := n) β (B i) x v ((v : ℝ) * B i ^ (-1 : ℝ)) (4 * p)
        (A * B i ^ (-(1 / 3 : ℝ))) := by simpa [v] using ht
    exact ratio_bound hn hv hβ hB1 (by linarith) hA x ht'
  have direct_small (hdiv : L ^ i ∣ R) :
      eLpNorm (FormCalc.traceRatio (n := n) β v o v) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal (d * K) := by
    refine (lower_exponent hn β hp _).trans ((direct R hr.1 hdiv o).trans ?_)
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hK hd)
  have hratio : eLpNorm (FormCalc.traceRatio (n := n) β v o v) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal (d * K) := by
    rcases hr.2.2 with hfull | ⟨pressure, hpressure, hwindow⟩
    · exact direct_small ((Nat.pow_dvd_pow L hiN).trans
        ((Nat.dvd_mul_left _ mStar).trans hfull.2.2))
    · obtain ⟨_, _, _, hfit, P, hP, hrel, hmargin⟩ :=
        hper β B i R ⟨hg.1, hiN, hg.2.2⟩ hBp' hr
      have hfit' : 4 * (v + 2) ≤ R := by
        dsimp [v]
        simp only [pow_one] at hfit
        have h : L ^ i ≤ 10 * L * L ^ i :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      obtain ⟨m, hm⟩ := hmargin i (by omega)
      have hdiv := (Nat.pow_dvd_pow L hm.1.le).trans hm.2.2.1
      rcases hrel with rfl | ⟨hPdy, hlo, hhi⟩
      · exact direct_small hdiv
      · have : NeZero P := ⟨by omega⟩
        have hs := hside n hn β pressure hβ hpressure R P hr.1 hP hPdy hlo hhi hwindow
        have ht := transfer_ratio (by omega : 2 ≤ n) hv hβ hlo (by linarith : 1 ≤ p) hfit'
          (fun b s hs' F hF q hq => (hs b s hs' F hF q hq).1) (direct P hP hdiv) o
        refine ht.trans ?_
        rw [ENNReal.ofReal_mul (by linarith : 0 ≤ d)]
        gcongr
        exact le_max_right 1 D
  have htrace := trace_of_ratio hn hv hβ o hratio
  refine ⟨htrace.1, htrace.2.trans_eq ?_⟩
  congr 1
  dsimp [C, K]
  ring

end SigmaModel
