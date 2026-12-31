module

public import SigmaModel.Proofs.Range.BondAverage.Estimate
public import SigmaModel.Proofs.Range.BondAverage.Interpolation
public import SigmaModel.Proofs.Range.BondMoments.Moments
public import SigmaModel.Proofs.Range.LatticeKernel.Kernel

/-!
# RelaxBondAverageTail (P2:L6391–6403)
Choose the chord length, the heat time, and finally the inverse-temperature
threshold. The spatial heat estimate uses Hilbert-space dissipation.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace BondAverage

private theorem choose_length {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ C * √(Real.log (2 + (m : ℝ))) / m ≤ δ / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (8 * C ^ 2 / δ ^ 2))
  have hm1 : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm.le
  have hmpos : (0 : ℝ) < m := by linarith
  have hmlog : Real.log (2 + (m : ℝ)) ≤ 2 * m := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 2 + (m : ℝ) by positivity)
    linarith
  have hlog0 : 0 ≤ Real.log (2 + (m : ℝ)) := Real.log_nonneg (by linarith)
  have hlarge := (div_lt_iff₀ (sq_pos_of_pos hδ)).1
    ((le_max_right _ _).trans_lt hm)
  refine ⟨m, by exact_mod_cast hm1, (div_le_iff₀ hmpos).2 ?_⟩
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hlog0, mul_pow]
  have h1 := mul_le_mul_of_nonneg_left hmlog (sq_nonneg C)
  have h2 := mul_le_mul_of_nonneg_right hlarge.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith

private theorem time_error {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (m : ℕ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, (m : ℝ) * (B / √T) ≤ δ / 2 := by
  refine ⟨max 1 ((2 * (m : ℝ) * B / δ) ^ 2), by positivity, ?_⟩
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT)
  have hs : 2 * (m : ℝ) * B / δ ≤ √T :=
    (Real.le_sqrt (by positivity) hTpos.le).2 ((le_max_right _ _).trans hT)
  have hh := (div_le_iff₀ hδ).1 hs
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hTpos)).2
  nlinarith

private theorem chord_bound {n R : ℕ} [NeZero R] {β C : ℝ} (hC : 0 ≤ C)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (x : Site R R)
    (h : eLpNorm (fun q : Config (Site R R) n => √β •
      ((q x : Amb n) - (q (x + m • step R R 1) : Amb n))) p
        (torusLaw β R R n) ≤ ENNReal.ofReal C) :
    ‖chordLp (n := n) p β m x‖ ≤ C := by
  rw [norm_chordLp]
  simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem heat_bound {n R : ℕ} [NeZero R] {β T C : ℝ}
    (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R) (hT : 0 ≤ T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : ‖heatRead T (chordLp (R := R) (n := n) p β 1) 0‖ ≤ C) :
    eLpNorm (relaxBondV (n := n) β (relaxBondHeat T (relaxBondF R))) p
      (torusLaw β R R n) ≤ ENNReal.ofReal C := by
  let F : C(Config (Site R R) n, Amb n) :=
    ⟨relaxBondV β (relaxBondHeat T (relaxBondF R)), by unfold relaxBondV; fun_prop⟩
  have hf := ContinuousMap.memLp (p := p) (torusLaw β R R n) ℝ F
  rw [heatRead_chord_enorm hk hR p hT] at h
  have hn : eLpNorm F p (torusLaw β R R n) ≠ ∞ := hf.eLpNorm_lt_top.ne
  change eLpNorm F p (torusLaw β R R n) ≤ _
  rw [← ENNReal.ofReal_toReal hn]
  exact ENNReal.ofReal_le_ofReal h

private theorem fourth_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ)
    {δ B ε : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hprod : δ * B ^ 3 ≤ ε ^ 4)
    (h2 : eLpNorm f 2 μ ≤ ENNReal.ofReal δ) (h6 : eLpNorm f 6 μ ≤ ENNReal.ofReal B) :
    eLpNorm f 4 μ ≤ ENNReal.ofReal ε := by
  have hh := (eLpNorm_four_pow_le hf).trans
    (mul_le_mul' h2 (pow_le_pow_left' h6 3))
  rw [← ENNReal.ofReal_pow hB, ← ENNReal.ofReal_mul hδ] at hh
  have hp := hh.trans (ENNReal.ofReal_le_ofReal hprod)
  rw [ENNReal.ofReal_pow hε] at hp
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 4)).1
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] using hp

end BondAverage

open BondAverage in
theorem RelaxBondAverageTail.proof : RelaxBondAverageTail.Stmt := by
  have hk := RelaxBondLatticeKernel.proof
  intro n hn a ha ε hε
  obtain ⟨C₂, hC₂, hmom₂⟩ := RelaxBondMoments.proof n hn a ha 2 le_rfl
  obtain ⟨C₆, hC₆, hmom₆⟩ := RelaxBondMoments.proof n hn a ha 6 (by decide)
  let B := C₂ * √(Real.log 3)
  let M := C₆ * √(Real.log 3)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := ε ^ 4 / M ^ 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨m, hm, hlength⟩ := choose_length hC₂ hδ
  obtain ⟨T₀, hT₀, htime⟩ := time_error hB hδ m
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT
  have hTpos := hT₀.trans_le hT
  obtain ⟨b₂, hb₂, hshort₂⟩ := hmom₂ 1 le_rfl
  obtain ⟨b₆, hb₆, hshort₆⟩ := hmom₆ 1 le_rfl
  obtain ⟨bₘ, hbₘ, hlong⟩ := hmom₂ m hm
  refine ⟨max b₂ (max b₆ bₘ), by positivity, ?_⟩
  intro β hβ R _ hR haR
  let : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hβ₂ : b₂ ≤ β := (le_max_left _ _).trans hβ
  have hβ₆ : b₆ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβₘ : bₘ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hshort (x : Site R R) : ‖chordLp (n := n) 2 β 1 x‖ ≤ B := by
    apply chord_bound hB.le
    simpa [B, show (2 : ℝ) + 1 = 3 by norm_num] using hshort₂ β hβ₂ R hR haR x 1
  have hsix (x : Site R R) : ‖chordLp (n := n) 6 β 1 x‖ ≤ M := by
    apply chord_bound hM.le
    simpa [M, show (2 : ℝ) + 1 = 3 by norm_num] using hshort₆ β hβ₆ R hR haR x 1
  have hlong' (x : Site R R) :
      ‖chordLp (n := n) 2 β m x‖ ≤ C₂ * √(Real.log (2 + (m : ℝ))) := by
    apply chord_bound (by positivity)
    exact hlong β hβₘ R hR haR x 1
  have h₂ := heatRead_average_le hk hR (by omega : 0 < n) hTpos hB.le m
    (by omega) hshort hlong'
  have h₂' := heat_bound (C := δ) hk hR hTpos.le 2
    (h₂.trans (by linarith [htime T hT]))
  have h₆ := heat_bound hk hR hTpos.le 6
    (norm_heatRead_le hk hR hTpos.le _ 0 hsix)
  refine fourth_bound ?_ hδ.le hM.le hε.le ?_ h₂' h₆
  · have hc : Continuous (relaxBondV (n := n) β (relaxBondHeat T (relaxBondF R))) := by
      unfold relaxBondV
      fun_prop
    exact hc.stronglyMeasurable.aestronglyMeasurable
  · dsimp [δ]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')]

end SigmaModel
