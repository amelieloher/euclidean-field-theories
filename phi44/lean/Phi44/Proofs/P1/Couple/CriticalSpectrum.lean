module

public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S9.CriticalPoint
import Phi44.Proofs.P1.Couple.SpectralCost

/-!
# The critical spectral multiplier bound

The stiffness identification and spectral estimates give the pointwise
bound for the covariance change in Step 5, paper lines 3356–3360.
-/

open Filter MeasureTheory Real
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem tunedEventually_and {A B : TunedSetup → Prop}
    (hA : TunedSetup.Eventually A) (hB : TunedSetup.Eventually B) :
    TunedSetup.Eventually (fun D => A D ∧ B D) := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hA, hB] with κ hA hB
  filter_upwards [hA, hB] with b hA hB
  intro hb hodd
  filter_upwards [hA hb hodd, hB hb hodd] with θ hA hB
  intro Q hQ hr
  filter_upwards [hA Q hQ hr, hB Q hQ hr] with Cbar hA hB
  exact (hA.and hB)

private theorem tunedEventually_exists {A : TunedSetup → Prop} (h : TunedSetup.Eventually A) :
    ∃ D : TunedSetup, 3 ≤ D.b ∧ A D := by
  unfold TunedSetup.Eventually at h
  obtain ⟨κ, hκ⟩ := h.exists
  obtain ⟨n, hn⟩ := eventually_atTop.1 hκ
  let b := 2 * n + 3
  have hb : n ≤ b := by dsimp [b]; omega
  have hb₀ : 0 < b := by dsimp [b]; omega
  have hbo : Odd b := ⟨n + 1, by dsimp [b]; omega⟩
  have hθ := (hn b hb) hb₀ hbo
  obtain ⟨θ, hθ, hθ₀⟩ := (hθ.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨q, hq⟩ := exists_nat_ge ((b : ℝ) ^ 2 / θ)
  let Q := 2 * (q + 1)
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hQq : (q : ℝ) ≤ Q := by exact_mod_cast (show q ≤ Q by dsimp [Q]; omega)
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hratio : IsDepthRatio b θ Q :=
    ⟨hθ₀.1, hQ, ⟨q + 1, by dsimp [Q]; omega⟩, hq.trans (hQq.trans (by nlinarith))⟩
  obtain ⟨Cbar, hCbar⟩ := (hθ Q hQ hratio).exists
  obtain ⟨K', hK'⟩ := hCbar.exists
  exact ⟨⟨κ, b, θ, Q, Cbar, K', hb₀, hQ⟩, by dsimp [b]; omega, hK'⟩

private theorem norm_pos_of_momentum_ne_zero {p : Fin 4 → ℝ} (hp : p ≠ 0) :
    0 < euclidNorm p := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  have hi₀ : p i ≠ 0 := hi
  exact sqrt_pos.2 ((sq_pos_of_ne_zero hi₀).trans_le
    (Finset.single_le_sum (f := fun j => p j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

private theorem symbol_pos_of_momentum_ne_zero {p : Fin 4 → ℝ} (hp : p ≠ 0)
    (hz : p ∈ brillouinZone) : 0 < latticeSymbol p := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  have hi₀ : p i ≠ 0 := hi
  have hcos : cos (p i) < 1 := by
    refine lt_of_le_of_ne (cos_le_one _) ?_
    have hlo : -(2 * π) < p i := by linarith [hz.1 i, pi_pos]
    have hhi : p i < 2 * π := by linarith [hz.2 i, pi_pos]
    exact fun h => hi₀ ((cos_eq_one_iff_of_lt_of_lt hlo hhi).mp h)
  have hsum : 0 < ∑ j, (1 - cos (p j)) :=
    (sub_pos.mpr hcos).trans_le
      (Finset.single_le_sum (f := fun j => 1 - cos (p j))
        (fun j _ => sub_nonneg.mpr (cos_le_one (p j))) (Finset.mem_univ i))
  exact mul_pos (by norm_num) hsum

/-- After fixing a common flow setup, the coefficient of the squared covariance
change is uniform in the small coupling. The conclusion also assembles the
domain conditions on the critical field and stiffness. -/
public theorem coupling_critical_spectral_cost
    (hPoint : CriticalPoint.Stmt) (hCov : CriticalCovariance.Stmt)
    (hFlow : CriticalFlow.Stmt) (hStiff : FlowStiffnessEq.Stmt)
    (hExists : TunedFlowExists.Stmt) :
    ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      CriticalObjectsWellDefined g ∧
      ∃ Ghat, IsCriticalSpectralDensity g Ghat ∧
        ∀ᵐ p ∂(volume.restrict brillouinZone),
          0 < latticeSymbol p ∧ 0 < Ghat p ∧
          (√(Ghat p) - √((stiffness g * latticeSymbol p)⁻¹)) ^ 2 ≤
            C / latticeSymbol p * ((g⁻¹ + log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹ := by
  obtain ⟨D, hb, ⟨Ccov, hCcov, hCovg⟩, ⟨c, hc, Cflow, hCflow, hFlowg⟩, hStiffg, hExistsg⟩ :=
    tunedEventually_exists
      (tunedEventually_and hCov (tunedEventually_and hFlow (tunedEventually_and hStiff hExists)))
  obtain ⟨g₀, hg₀, _, _, cIR, hcIR, hPoint⟩ := hPoint
  let A := ((Ccov + 2 * Cflow) * Cflow + 2 / (48 * π ^ 2)) * Cflow *
    (1 + log (2 + (D.b : ℝ)) + log D.b)
  have hb' : (1 : ℝ) ≤ D.b := by exact_mod_cast (show 1 ≤ D.b by omega)
  have hA : 0 ≤ A := by
    dsimp [A]
    have hlog := log_nonneg hb'
    have hlog' := log_nonneg (show (1 : ℝ) ≤ 2 + D.b by linarith)
    positivity
  refine ⟨5 / 4 * A ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [hCovg, hFlowg, hStiffg, hExistsg, Ioc_mem_nhdsGT hg₀,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hCov hFlow hStiff hExists hg hg₁
  obtain ⟨hSpec, hFree, hGreen, _, _, _, hSus, _, _, _, Ghat, hGhat, hIR⟩ :=
    hPoint g hg.1 hg.2
  obtain ⟨_, ⟨hStiffPos, hStiffLim⟩, hνLim⟩ := hStiff
  refine ⟨⟨hSpec, hFree, hSus, hStiffPos, hStiffLim, hGreen⟩, Ghat, hGhat, ?_⟩
  obtain ⟨T⟩ := hExists
  have hFourier := hCov.2 T |>.1 Ghat hGhat
  obtain ⟨_, _, hSize, _, _, _, _, νInf, hνInf, hCorrection, _⟩ := hFlow.2 T
  have hνEq : νInf = stiffness g := tendsto_nhds_unique hνInf (hνLim T)
  rw [hνEq] at hνInf hCorrection
  have hlo (m : ℕ) : 3 / 4 ≤ T.critNu m := by linarith [(abs_le.mp (hSize m).2.2).1]
  have hhi (m : ℕ) : T.critNu m ≤ 5 / 4 := by linarith [(abs_le.mp (hSize m).2.2).2]
  have hloInf : 3 / 4 ≤ stiffness g := ge_of_tendsto hνInf (.of_forall hlo)
  have hhiInf : stiffness g ≤ 5 / 4 := le_of_tendsto hνInf (.of_forall hhi)
  have hp₀ : ∀ᵐ p ∂(volume : Measure (Fin 4 → ℝ)), p ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := (volume : Measure (Fin 4 → ℝ))) (0 : Fin 4 → ℝ)
  filter_upwards [ae_restrict_of_ae hFourier, ae_restrict_of_ae hIR,
    ae_restrict_of_ae hp₀,
    self_mem_ae_restrict (show MeasurableSet brillouinZone from measurableSet_Icc)] with
    p hFourier hIR hp₀ hz
  have hω := symbol_pos_of_momentum_ne_zero hp₀ hz
  have hp := norm_pos_of_momentum_ne_zero hp₀
  have hG : 0 < Ghat p := (div_pos hcIR hω).trans_le hIR.1
  refine ⟨hω, hG, ?_⟩
  let m := momentumLevel D.b (euclidNorm p)
  let d := g⁻¹ + log (2 + (euclidNorm p)⁻¹)
  have hγ : 0 ≤ T.critG m := by
    refine le_trans ?_ (hSize m).1
    have := hg.1
    positivity
  have hgap : |latticeSymbol p * Ghat p - (stiffness g)⁻¹| ≤ A / d :=
    coupling_spectral_gap (show 2 ≤ D.b by omega) hg.1 hg₁.2 hp rfl hCcov.le hCflow.le
      (hlo m) hloInf hγ (hSize m).2.1 (hFourier hz) (hCorrection m)
  have hsq : (latticeSymbol p * Ghat p - (stiffness g)⁻¹) ^ 2 ≤ (A / d) ^ 2 := by
    rw [← sq_abs (latticeSymbol p * Ghat p - (stiffness g)⁻¹)]
    exact pow_le_pow_left₀ (abs_nonneg _) hgap 2
  calc
    _ ≤ (stiffness g / latticeSymbol p) *
        (latticeSymbol p * Ghat p - (stiffness g)⁻¹) ^ 2 :=
      coupling_multiplier_cost hω hG.le hStiffPos
    _ ≤ ((5 / 4 : ℝ) / latticeSymbol p) * (A / d) ^ 2 :=
      mul_le_mul (div_le_div_of_nonneg_right hhiInf hω.le) hsq (sq_nonneg _)
        (by positivity)
    _ = (5 / 4 * A ^ 2 / latticeSymbol p) * (d ^ 2)⁻¹ := by rw [div_pow]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hω.le) (by positivity)

end Phi44.Proofs
