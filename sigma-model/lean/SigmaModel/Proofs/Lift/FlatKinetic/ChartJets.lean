module

public import SigmaModel.Proofs.Lift.FlatKinetic.CommonChart
public import SigmaModel.Proofs.Lift.FlatKinetic.Jets
import SigmaModel.Proofs.Lift.Chart.Scales

/-!
# Common chart jets for `LiftFlatKinetic` and `LiftFlatRemainder`

Use the finite-dimensional formula from L3868 and L3890–L3892. Positive-order derivatives
of one site's readout gain one factor of the noise scale per differentiation.
-/

public section

open ContinuousLinearMap Filter Set
open scoped Matrix RealInnerProductSpace Topology

namespace SigmaModel.LiftFlatProof

open Bg

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private theorem eventually_small (n : ℕ) :
    ∀ᶠ b : ℝ in atTop, Real.exp 1 < b ∧
      1 ≤ Real.log b ∧ Real.sqrt n * Real.log b ^ 58 < Real.log b ^ 60 / 2 ∧
      2 * spinNoise b * Real.log b ^ 60 < 1 / 2 := by
  filter_upwards [eventually_gt_atTop (Real.exp 1), LiftChartBounds.eventually_clip_small,
    Real.tendsto_log_atTop.eventually_gt_atTop (2 * Real.sqrt n + 1)] with b hb hg hs
  have h1 : 1 ≤ Real.log b := by linarith [Real.sqrt_nonneg (n : ℝ)]
  have h2 : Real.log b ≤ Real.log b ^ 2 := by nlinarith
  have h3 : Real.sqrt n * Real.log b ^ 58 < Real.log b ^ 2 / 2 * Real.log b ^ 58 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  rw [div_mul_eq_mul_div, ← pow_add] at h3
  exact ⟨hb, h1, h3, hg⟩

theorem box_threshold (n : ℕ) :
    ∃ B : ℝ, Real.exp 1 < B ∧ ∀ b ≥ B,
      1 ≤ Real.log b ∧ Real.sqrt n * Real.log b ^ 58 < Real.log b ^ 60 / 2 ∧
      2 * spinNoise b * Real.log b ^ 60 < 1 / 2 := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_small n)
  exact ⟨B, (hB B le_rfl).1, fun b hb => (hB b hb).2⟩

@[expose] def _root_.SigmaModel.LiftStepData.readSite (e : Sph n)
    (x : (liftAux L D.strength).Grp 0) (p : D.CommonCoords) : Amb n :=
  (D.commonRead e p).1 x

section AmbientInputs

variable {X Y : Type} [Fintype X] [Fintype Y]

private abbrev PairCoords (X Y : Type) (n : ℕ) :=
  (LiftChart.Coord Y n → ℝ) × (LiftChart.Coord X n → ℝ)

private def ambientInputs (x : X) (Y₀ : Y) :
    PairCoords X Y n →L[ℝ] Amb n × (Amb n × Amb n) :=
  (0 : PairCoords X Y n →L[ℝ] Amb n).prod
    (((siteVector Y₀).comp (fst ℝ _ _)).prod ((siteVector x).comp (snd ℝ _ _)))

private theorem affine_apply (x : X) (Y₀ : Y) (p : PairCoords X Y n) (e : Amb n) (g : ℝ) :
    (e, (0 : Amb n), (0 : Amb n)) + (g • ambientInputs x Y₀) p =
      (e, g • siteVector Y₀ p.1, g • siteVector x p.2) := by
  simp only [ambientInputs, smul_apply, prod_apply, zero_apply, comp_apply,
    Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
  rfl

private theorem ambientInputs_norm (x : X) (Y₀ : Y) :
    ‖ambientInputs (n := n) x Y₀‖ ≤ Real.sqrt n := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _) fun p => ?_
  change max ‖(0 : Amb n)‖ (max ‖siteVector Y₀ p.1‖ ‖siteVector x p.2‖) ≤ _
  rw [norm_zero, max_eq_right (le_max_of_le_left (norm_nonneg _))]
  refine max_le ?_ ?_
  · exact ((siteVector Y₀).le_opNorm p.1).trans
      (mul_le_mul (siteVector_norm Y₀) (le_max_left _ _) (norm_nonneg _) (Real.sqrt_nonneg _))
  · exact ((siteVector x).le_opNorm p.2).trans
      (mul_le_mul (siteVector_norm x) (le_max_right _ _) (norm_nonneg _) (Real.sqrt_nonneg _))

private theorem read_germ (C : LiftChart X Y n) (e : Sph n) (x : X)
    {p : PairCoords X Y n} (hs : 0 < Real.log C.strength)
    (hu : ‖spinNoise C.strength • siteVector (C.parent x) p.1‖ < 1)
    (hv : ‖spinNoise C.strength • siteVector x p.2‖ < 1)
    (hc : ‖siteVector x p.2‖ < Real.log C.strength ^ 60) :
    (fun y : PairCoords X Y n => (C.read (C.outputAt e y.1)
      (C.commonFrame e (C.outputAt e y.1) *ᵥ y.2) x : Amb n)) =ᶠ[𝓝 p] fun y =>
      commonPoint (((e : Amb n), 0, 0) + (spinNoise C.strength • ambientInputs x (C.parent x)) y) :=
  by
    let W : PairCoords X Y n →L[ℝ] Amb n := (siteVector (C.parent x)).comp (fst ℝ _ _)
    let Z : PairCoords X Y n →L[ℝ] Amb n := (siteVector x).comp (snd ℝ _ _)
    have hcu : Continuous fun y => ‖(spinNoise C.strength • W) y‖ :=
      (spinNoise C.strength • W).continuous.norm
    have hcv : Continuous fun y => ‖(spinNoise C.strength • Z) y‖ :=
      (spinNoise C.strength • Z).continuous.norm
    have hcc : Continuous fun y => ‖Z y‖ := Z.continuous.norm
    change ‖(spinNoise C.strength • W) p‖ < 1 at hu
    change ‖(spinNoise C.strength • Z) p‖ < 1 at hv
    change ‖Z p‖ < _ at hc
    filter_upwards [hcu.continuousAt.eventually_lt continuousAt_const hu,
      hcv.continuousAt.eventually_lt continuousAt_const hv,
      hcc.continuousAt.eventually_lt continuousAt_const hc] with y hyu hyv hyc
    rw [affine_apply]
    exact read_eq_commonPoint C e y.1 y.2 x hs hyu hyv hyc.le

end AmbientInputs

theorem readSite_jets (n : ℕ) (r : ℕ) :
    ∃ A B : ℝ, 1 ≤ A ∧ Real.exp 1 < B ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), B ≤ D.strength →
      ∀ e x p, p ∈ D.commonBox 58 →
        ContDiffAt ℝ r (D.readSite e x) p ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (D.readSite e x) p‖ ≤ A * spinNoise D.strength ^ j := by
  let K := Metric.sphere (0 : Amb n) 1 ×ˢ
    (Metric.closedBall (0 : Amb n) (1 / 2) ×ˢ Metric.closedBall (0 : Amb n) (1 / 2))
  have hK : IsCompact K := (isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hF (q : Amb n × (Amb n × Amb n)) (hq : q ∈ K) :
      ContDiffAt ℝ r commonPoint q := by
    have hu : ‖q.2.1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.1
    have hv : ‖q.2.2‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.2
    exact (commonPoint_contDiffAt ⟨q.1, hq.1⟩ (hu.trans_lt (by norm_num))
      (hv.trans_lt (by norm_num))).of_le (by simp)
  obtain ⟨C, hC, hCD⟩ := compact_jets hK r hF
  obtain ⟨B, hB, hthreshold⟩ := box_threshold n
  let M := max 1 (Real.sqrt n)
  refine ⟨C * M ^ r, B, ?_, hB, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (le_max_left _ _))
  intro L _ D hb e x p hp
  obtain ⟨hs, hscale, hsmall⟩ := hthreshold _ hb
  have hbpos : 0 < D.strength := (Real.exp_pos _).trans (hB.trans_le hb)
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  obtain ⟨hw, hz⟩ := hp
  rw [show (58 : ℝ) = (58 : ℕ) by norm_num, Real.rpow_natCast] at hz
  have hw' := hw.trans (pow_le_pow_right₀ hs (show 45 ≤ 58 by omega))
  have hsite {I : Type} [Fintype I] (i : I) (q : I × Fin n → ℝ)
      (hq : ‖q‖ ≤ Real.log D.strength ^ 58) :
      ‖siteVector i q‖ < Real.log D.strength ^ 60 / 2 :=
    (((siteVector i).le_opNorm q).trans
      (mul_le_mul (siteVector_norm i) hq (norm_nonneg _) (Real.sqrt_nonneg _))).trans_lt hscale
  have hphys {I : Type} [Fintype I] (i : I) (q : I × Fin n → ℝ)
      (hq : ‖q‖ ≤ Real.log D.strength ^ 58) :
      ‖spinNoise D.strength • siteVector i q‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    have hh := mul_le_mul_of_nonneg_left (hsite i q hq).le hg
    linarith
  have hu := hphys (D.chart.parent x) p.1 hw'
  have hv := hphys x p.2 hz
  have hc := (hsite x p.2 hz).trans_le
    (half_le_self (pow_nonneg (zero_le_one.trans hs) _))
  let a : Amb n × (Amb n × Amb n) := (e, 0, 0)
  let ℓ : D.CommonCoords →L[ℝ] Amb n × (Amb n × Amb n) :=
    spinNoise D.strength • ambientInputs x (D.chart.parent x)
  have heq : D.readSite e x =ᶠ[𝓝 p] fun y => commonPoint (a + ℓ y) :=
    read_germ D.chart e x (zero_lt_one.trans_le hs)
      (hu.trans_lt (by norm_num)) (hv.trans_lt (by norm_num)) hc
  have hmem : a + ℓ p ∈ K := by
    dsimp only [a, ℓ]
    rw [affine_apply]
    exact ⟨e.property, by simpa only [Metric.mem_closedBall, dist_zero_right] using hu,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
  have hℓ : ‖ℓ‖ ≤ spinNoise D.strength * M := by
    rw [show ‖ℓ‖ = spinNoise D.strength * ‖ambientInputs (n := n) x (D.chart.parent x)‖ by
      simp [ℓ, norm_smul, Real.norm_of_nonneg hg]]
    exact mul_le_mul_of_nonneg_left ((ambientInputs_norm x _).trans (le_max_right _ _)) hg
  have hcd : ContDiffAt ℝ r commonPoint (a + ℓ p) := hF _ hmem
  have ha : ContDiffAt ℝ r (fun y => a + ℓ y) p :=
    contDiffAt_const.add ℓ.contDiff.contDiffAt
  have hcomp : ContDiffAt ℝ r (commonPoint ∘ fun y => a + ℓ y) p := hcd.comp p ha
  refine ⟨hcomp.congr_of_eventuallyEq heq, ?_⟩
  intro j hj
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  have hj' : (j : WithTop ENat) ≤ r := by exact_mod_cast hj
  refine (norm_jet_affine ℓ a p j (hcd.of_le hj')).trans ?_
  calc
    _ ≤ C * (spinNoise D.strength * M) ^ j :=
      mul_le_mul (hCD j hj _ hmem) (pow_le_pow_left₀ (norm_nonneg _) hℓ _) (by positivity)
        (zero_le_one.trans hC)
    _ = C * M ^ j * spinNoise D.strength ^ j := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) hj)
        (zero_le_one.trans hC)) (by positivity)

end
end SigmaModel.LiftFlatProof
