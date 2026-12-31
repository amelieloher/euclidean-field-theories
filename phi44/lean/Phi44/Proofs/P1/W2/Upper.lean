module

public import Phi44.Statements.P1.WassersteinFreeField
public import Phi44.Statements.P1.GaussianCouplingBound
public import Phi44.Statements.Foundations.P1.ContinuumGFF
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalFlow
import Phi44.Proofs.P1.W2.LatticeCost
import Phi44.Proofs.P1.W2.ContinuumCost
import Phi44.Proofs.P1.W2.LatticeLawUnique
import Phi44.Proofs.P1.W2.LawUnique
import Phi44.Proofs.P1.W2.GluedCost
import Phi44.Proofs.P1.W2.StiffnessRange

/-! The two couplings give the upper bound in paper line 3405. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.W2

local notation "X" => Fin 4 → ℝ

private theorem root_cost {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (x * y * z ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt x * Real.sqrt y * z) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (mul_nonneg hx hy), Real.sqrt_mul hx, Real.sqrt_sq hz]

private theorem inverse_positive_log {g R : ℝ} (hg : 0 < g) (hR : 1 ≤ R) :
    0 < (g⁻¹ + Real.log R)⁻¹ :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Real.log_nonneg hR))

private theorem sum_roots_le {V g R M N s : ℝ} (hV : 0 ≤ V) (hg : 0 < g) (hR : 1 ≤ R)
    (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ENNReal.ofReal (M * V * ((g⁻¹ + Real.log R)⁻¹) ^ 2) ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (N * V * R ^ (2 - 2 * s)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((Real.sqrt M + Real.sqrt N) * Real.sqrt V *
        ((g⁻¹ + Real.log R)⁻¹ + R ^ (1 - s))) := by
  have h := (inverse_positive_log hg hR).le
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hpow : R ^ (2 - 2 * s) = (R ^ (1 - s)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hR₀]
    congr 1
    push_cast
    ring
  rw [hpow, root_cost hM hV h, root_cost hN hV (Real.rpow_nonneg hR₀ _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.sqrt M + Real.sqrt N) * Real.sqrt V * (g⁻¹ + Real.log R)⁻¹ +
        (Real.sqrt M + Real.sqrt N) * Real.sqrt V * R ^ (1 - s) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) h)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) (Real.rpow_nonneg hR₀ _))
    _ = _ := by ring

/-- The upper bound of Corollary 1.2, with constants uniform over cubes and
scales as required by paper lines 186–188. -/
theorem wassersteinFreeField_upper_uniform (hCouple : GaussianCouplingBound.Stmt)
    (hRescale : RescaledFieldSobolevDual.Stmt) (hFlow : CriticalFlow.Stmt)
    (hStiff : FlowStiffnessEq.Stmt) (hExists : TunedFlowExists.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ s : ℝ, 1 < s → s < 2 → ∃ C > (0 : ℝ),
      ∀ g : ℝ, 0 < g → g ≤ g₀ → CriticalObjectsWellDefined g ∧
        ∀ (a : X) (L : ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ), 1 ≤ L →
          let Q := cube a L O
          ∀ P : Measure (SobolevDual s Q), IsContinuumGFFLaw (stiffness g) P →
            ∀ R : ℝ, 1 ≤ R →
              dualWasserstein2 ((criticalLaw g).map (rescaledDual s R Q)) P ≤
                ENNReal.ofReal (C * Real.sqrt (volume Q).toReal *
                  ((g⁻¹ + Real.log R)⁻¹ + R ^ (1 - s))) := by
  obtain ⟨g₁, hg₁, hlat⟩ := criticalLatticeCouplingCost_uniform hCouple hRescale
  obtain ⟨g₂, hg₂, hν⟩ := criticalStiffnessRange hFlow hStiff hExists
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun s hs hs' => ?_⟩
  obtain ⟨M, hM, hlat⟩ := hlat s hs
  obtain ⟨N, hN, hcont⟩ := latticeContinuumCouplingCost hRescale hs hs'
  refine ⟨Real.sqrt M + Real.sqrt (2 * N), by positivity, fun g hg hg' => ?_⟩
  obtain ⟨hd, P₁, hP₁, hfirst, hmid, hP₁cost⟩ := hlat g hg (hg'.trans (min_le_left _ _))
  have hνlo := (hν g hg (hg'.trans (min_le_right _ _))).1
  refine ⟨hd, fun a L O hL P hP R hR => ?_⟩
  obtain ⟨P₂, hP₂, hmid', hlast, hP₂cost⟩ := hcont (stiffness g) R hd.stiffness_pos hR
    hd.integrableOn_inv_latticeSymbol a L O hL
  let Q := cube a L O
  let u := rescaledDual s R Q
  obtain ⟨_, _, hm⟩ := hRescale s (zero_le_one.trans hs.le) R (zero_lt_one.trans_le hR) a L O
  let _ : IsProbabilityMeasure P₁ := hP₁
  let _ : IsProbabilityMeasure P₂ := hP₂
  have hmidEq : P₁.snd = P₂.fst := centeredGaussianField_unique hmid hmid'
  have hlastEq : P₂.snd = P := continuumGFFLaw_unique hlast hP
  have htrans := dualWasserstein2_le_gluedCosts P₁ P₂ hmidEq hm hm
  have hfirst' : P₁.fst = criticalLaw g := hfirst
  rw [hfirst', hlastEq] at htrans
  refine htrans.trans ?_
  have hInv : (stiffness g)⁻¹ ≤ 2 := by
    exact (inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) (by linarith only [hνlo])).trans_eq (by norm_num)
  have hc : ENNReal.ofReal (N * (stiffness g)⁻¹ * (volume Q).toReal * R ^ (2 - 2 * s)) ≤
      ENNReal.ofReal (2 * N * (volume Q).toReal * R ^ (2 - 2 * s)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (2 : ℝ) N]
    gcongr
  exact (add_le_add (ENNReal.rpow_le_rpow (hP₁cost a L R O hL hR) (by norm_num))
      (ENNReal.rpow_le_rpow (hP₂cost.trans hc) (by norm_num))).trans
    (sum_roots_le ENNReal.toReal_nonneg hg hR hM.le (by positivity))

end Phi44.Proofs.W2
