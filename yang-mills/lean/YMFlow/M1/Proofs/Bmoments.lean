module

public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Proofs.Bmoments.Levels
public import YMFlow.M1.Proofs.Bmoments.Num
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Joint
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import YMFlow.Lib.Haar.PJ1
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc10

public section

namespace YMFlow.M1.Bmoments

open MeasureTheory YMFlow
open scoped ENNReal

/-- Statement 8.4 (Bmoments): the fields `B_{m'}` and their moments. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Tail.Stmt N ε K) →
      (_root_.YMFlow.TreeGauge.Stmt N) → _root_.YMFlow.Bmoments.Stmt N ε K := by
  intro N ε K _ hTail hTG c₁ hLR
  obtain ⟨ct, Ct, hct, hbody⟩ := hTail
  obtain ⟨L₀, hL₀a, hL₀b, hL₀c⟩ : ∃ L₀ : ℝ, 2 ≤ L₀ ∧ 32 * (38 + |Ct|) / ct ≤ L₀ ∧
      6 * (2 + c₁⁻¹) ≤ L₀ :=
    ⟨max (max 2 (32 * (38 + |Ct|) / ct)) (6 * (2 + c₁⁻¹)),
      le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _), le_max_right _ _⟩
  obtain ⟨A₀, hA₀a, hA₀b, hA₀c, hA₀d⟩ : ∃ A₀ : ℝ, 3 ≤ A₀ ∧ Real.exp L₀ ≤ A₀ ∧
      2 * Real.exp (Real.exp (2 + |Real.log K.c|)) ≤ A₀ ∧
      40321 * (K.b : ℝ) / (ε / (2 * kappa N)) ^ 7 + 1 ≤ A₀ :=
    ⟨max (max 3 (Real.exp L₀)) (max (2 * Real.exp (Real.exp (2 + |Real.log K.c|)))
        (40321 * (K.b : ℝ) / (ε / (2 * kappa N)) ^ 7 + 1)),
      le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  have hc : 0 < ct / 32 := by positivity
  refine ⟨ct / 32, A₀, 2, fun p => 2 ^ p + 3 ^ p * Real.exp (p * max 1 (p / (2 * (ct / 32))) / 2),
    hc, hA₀a, ?_⟩
  intro cstar hc0 hc1 βbar1 hLH X₀ hX β hβ L hL F hF m' hm1 hm2 hm hA
  have hb1 : (1 : ℝ) ≤ K.b := by exact_mod_cast K.b_pos
  obtain ⟨hα1, hα2, hα3⟩ := levels_beta hLH hβ hL hF hm1 hm2
  have hκ := kappa_pos_of_levels hLH hβ
  have hβ0 : 0 < F.βs (K.levelM β) := by linarith
  have hLlog : L₀ ≤ Real.log (F.βs (K.levelM β)) := by
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (hA₀b.trans hA)
  have hL1 : 1 ≤ Real.log (F.βs (K.levelM β)) := by linarith
  have hL2 : 2 ≤ Real.log (F.βs (K.levelM β)) := by linarith
  have hβM3 : 3 ≤ F.βs (K.levelM β) := hA₀a.trans hA
  have hαge1 : 1 ≤ F.βs m' := by linarith
  -- the side
  have hside : 4 * K.b * Backstep.radiusY F β < (F.side m' : ℕ) := by
    have h1 := levels_side hLH hβ hF hm2
    have ha : 0 < ε / (2 * kappa N) := div_pos K.ε_pos (by positivity)
    have h2 := radius_lt_exp ha hb1 (hA₀d.trans (hA.trans hα3)) hα3 (by linarith)
    have h3 : ε * β / (2 * kappa N) = ε / (2 * kappa N) * β := by ring
    rw [h3] at h1
    have : ((4 * K.b * Backstep.radiusY F β : ℕ) : ℝ) < ((F.side m' : ℕ) : ℝ) := by
      push_cast
      exact lt_of_lt_of_le h2 h1
    exact_mod_cast this
  have hu : 2 + |Real.log K.c| ≤ Real.log (Real.log (F.βs m')) := by
    have h1 : Real.exp (Real.exp (2 + |Real.log K.c|)) ≤ F.βs m' := by linarith
    have h2 : Real.exp (2 + |Real.log K.c|) ≤ Real.log (F.βs m') :=
      (Real.le_log_iff_exp_le (by linarith)).2 h1
    exact (Real.le_log_iff_exp_le (by linarith [Real.exp_pos (2 + |Real.log K.c|)])).2 h2
  have hnot := Lib.Haar.law_not_small F hm hct (hbody F m' hm) hβ0 hα1 hα2 hL1 hL2
    (hL₀b.trans hLlog) hu
  have hside4 : 4 * ⌈Real.log (F.βs (K.levelM β)) ^ 6⌉₊ < (F.side m' : ℕ) := by
    have hs' : 4 * K.b * ⌈Real.log (F.βs (K.levelM β)) ^ 6⌉₊ < (F.side m' : ℕ) := hside
    refine lt_of_le_of_lt ?_ hs'
    have : 1 ≤ K.b := K.b_pos
    nlinarith [Nat.zero_le ⌈Real.log (F.βs (K.levelM β)) ^ 6⌉₊]
  have hSsmall := fun U hU e => Lib.Haar.bfield_small hTG hLR (L := F.side m') hX hαge1 hα2 hL1
    (hL₀c.trans hLlog) hside4 U hU e
  haveI := Lib.Misc.isProbabilityMeasure_law F m' hm
  have hmeas := Lib.Haar.measurableSet_smallPlaqT (N := N) (L := F.side m') (Backstep.radiusY F β)
    (F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2)
  have hcompl : {U : Field (Torus (F.side m')) (SU N) | SmallPlaqT (Backstep.radiusY F β)
      (F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2) U}ᶜ =
      {U | ¬ SmallPlaqT (Backstep.radiusY F β)
        (F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2) U} := rfl
  have hB2 := fun U e => Lib.Haar.norm_Bfield_le (L := F.side m') hLR (β := F.βs m') hX
    (Backstep.radiusY F β) U e
  refine ⟨Lib.Haar.measurable_Bfield hLR _ _ _, hB2, hside, ?_, ?_, hmeas, ?_, hSsmall⟩
  · refine le_trans (measure_mono ?_) hnot
    intro U hU
    by_contra hS
    exact absurd (Lib.Misc.supNormE_le (hSsmall U (by simpa using hS))) (not_le.2 hU)
  · intro p hp
    refine (Lib.Haar.lintegral_pow_le (F.law m' hm) hmeas (a := Real.log (F.βs (K.levelM β)) ^ 9)
      (b := 2 * Real.sqrt (F.βs m')) (q := Real.exp (-(ct / 32 * Real.log (F.βs (K.levelM β)) ^ 4)))
      (p := p) (by positivity) (by positivity) (Real.exp_pos _).le (by linarith)
      (fun U hU => Lib.Misc.supNormE_le (hSsmall U hU))
      (fun U _ => Lib.Misc.supNormE_le (hB2 U)) (by rw [hcompl]; exact hnot)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine Lib.Haar.moment_numeric hc hp hL1 hαge1 ?_
    calc F.βs m' ≤ F.βs (K.levelM β) := hα2
      _ = Real.exp (Real.log (F.βs (K.levelM β))) := (Real.exp_log hβ0).symm
  · have hc2 : MeasurableSet {U : Field (Torus (F.side m')) (SU N) | SmallPlaqT (Backstep.radiusY F β)
        (F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2) U}ᶜ := hmeas.compl
    have h1 := prob_compl_eq_one_sub (μ := F.law m' hm) hc2
    rw [compl_compl] at h1
    rw [h1, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (by rw [hcompl]; exact hnot) 1

end YMFlow.M1.Bmoments
