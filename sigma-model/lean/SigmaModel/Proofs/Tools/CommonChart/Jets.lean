module

public import SigmaModel.Proofs.Tools.CommonChart.Identities
public import SigmaModel.Proofs.Lift.FlatKinetic.ChartJets
public import SigmaModel.Proofs.Lift.FlatScore.RotationPullback

/-!
Use the common chart of L3868 and L3890–L3892 to differentiate a read or an output
in scaled coordinates, with one noise factor for each derivative. The input-box
estimate is `LiftFlatProof.readSite_jets`, and `LiftFlatScore.scaled_rotation_pullback`
converts rotation-word bounds along these charts to ordinary jets.
-/

public section

open ContinuousLinearMap Set Filter
open scoped Topology RealInnerProductSpace

namespace SigmaModel.Tools

open Bg LiftFlatProof

noncomputable section

/-- The fine-site readout has uniform scaled derivatives on the whole comparison box. -/
theorem commonPoint_jets (n r : ℕ) :
    ∃ A B : ℝ, 1 ≤ A ∧ Real.exp 1 < B ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), B ≤ D.strength →
      ∀ e x p, p ∈ D.commonBox 58 →
        ContDiffAt ℝ r (D.readSite e x) p ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (D.readSite e x) p‖ ≤ A * spinNoise D.strength ^ j :=
  LiftFlatProof.readSite_jets n r

/-- Uniform jets of the common point after arbitrary linear coordinate extraction. -/
theorem commonPoint_affine_jets (n r : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (e : Sph n) (g : ℝ) (U : E →L[ℝ] Amb n × Amb n) (p : E),
        ‖g • (U p).1‖ ≤ 1 / 2 → ‖g • (U p).2‖ ≤ 1 / 2 →
        ContDiffAt ℝ r (fun q => commonPoint (e, g • (U q).1, g • (U q).2)) p ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j
          (fun q => commonPoint (e, g • (U q).1, g • (U q).2)) p‖ ≤
            A * (|g| * ‖U‖) ^ j := by
  let K := Metric.sphere (0 : Amb n) 1 ×ˢ
    (Metric.closedBall (0 : Amb n) (1 / 2) ×ˢ Metric.closedBall (0 : Amb n) (1 / 2))
  have hK : IsCompact K := (isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hF (q : Amb n × (Amb n × Amb n)) (hq : q ∈ K) :
      ContDiffAt ℝ r commonPoint q := by
    have hu : ‖q.2.1‖ ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.1
    have hv : ‖q.2.2‖ ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.2
    exact (commonPoint_contDiffAt ⟨q.1, hq.1⟩ (hu.trans_lt (by norm_num))
      (hv.trans_lt (by norm_num))).of_le (by simp)
  obtain ⟨A, hA, hAD⟩ := compact_jets hK r hF
  refine ⟨A, hA, ?_⟩
  intro E _ _ e g U p hu hv
  let a : Amb n × (Amb n × Amb n) := (e, 0, 0)
  let T : E →L[ℝ] Amb n × (Amb n × Amb n) := (0 : E →L[ℝ] Amb n).prod (g • U)
  have hT (q : E) : a + T q = ((e : Amb n), g • (U q).1, g • (U q).2) := by
    simp only [a, T, prod_apply, zero_apply, smul_apply, Prod.mk_add_mk, add_zero]
    change ((e : Amb n), (0 : Amb n × Amb n) + g • U q) = _
    rw [zero_add]
    rfl
  have hmem : a + T p ∈ K := by
    rw [hT]
    exact ⟨e.property, by simpa only [Metric.mem_closedBall, dist_zero_right] using hu,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
  have hn : ‖T‖ ≤ |g| * ‖U‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro q
    change max ‖(0 : Amb n)‖ ‖g • U q‖ ≤ _
    rw [norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (U.le_opNorm q) (abs_nonneg _)
  have hcd := hF _ hmem
  simp_rw [← hT]
  have hcomp : ContDiffAt ℝ r (commonPoint ∘ fun q => a + T q) p :=
    hcd.comp p (contDiffAt_const.add T.contDiff.contDiffAt)
  refine ⟨hcomp, ?_⟩
  intro j hj
  refine (norm_jet_affine T a p j (hcd.of_le (by exact_mod_cast hj))).trans ?_
  exact mul_le_mul (hAD j hj _ hmem) (pow_le_pow_left₀ (norm_nonneg _) hn _)
    (by positivity) (zero_le_one.trans hA)

/-- On the coherent output radius, output-site derivatives gain one noise factor each. -/
theorem output_commonPoint_jets (n r : ℕ) :
    ∃ A B : ℝ, 1 ≤ A ∧ Real.exp 1 < B ∧
      ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L), B ≤ D.strength →
      ∀ (e : Sph n) (y : (liftAux L D.strength).Grp 1) (p : D.CommonCoords),
        ‖p.1‖ ≤ Real.log D.strength ^ 45 →
        ContDiffAt ℝ r (fun q : D.CommonCoords => (D.chart.outputAt e q.1 y : Amb n)) p ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j
          (fun q : D.CommonCoords => (D.chart.outputAt e q.1 y : Amb n)) p‖ ≤
            A * spinNoise D.strength ^ j := by
  obtain ⟨C, hC, hjet⟩ := commonPoint_affine_jets n r
  obtain ⟨B, hB, hthreshold⟩ := box_threshold (n ^ 2)
  let M := max 1 (n : ℝ)
  refine ⟨C * M ^ r, B, one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (le_max_left _ _)), hB, ?_⟩
  intro L _ D hb e y p hp
  let g := spinNoise D.strength
  have hg : 0 ≤ g := by
    have hbpos : 0 < D.strength := (Real.exp_pos _).trans (hB.trans_le hb)
    dsimp [g, spinNoise]
    positivity
  obtain ⟨hs, hscale, hsmall⟩ := hthreshold _ hb
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)] at hscale
  let W : D.CommonCoords →L[ℝ] Amb n := (LiftFlatScore.siteVector y).comp (fst ℝ _ _)
  let U : D.CommonCoords →L[ℝ] Amb n × Amb n := W.prod 0
  have hW (q : D.CommonCoords) : W q = LiftFlatScore.siteVector y q.1 := rfl
  have hU : ‖U‖ ≤ M := by
    apply opNorm_le_bound _ (zero_le_one.trans (le_max_left _ _))
    intro q
    change max ‖LiftFlatScore.siteVector y q.1‖ ‖(0 : Amb n)‖ ≤ _
    rw [norm_zero, max_eq_left (norm_nonneg _)]
    exact ((LiftFlatScore.siteVector y).le_opNorm q.1).trans
      (mul_le_mul ((LiftFlatScore.siteVector_norm y).trans (le_max_right _ _)) (le_max_left _ _)
        (norm_nonneg _) (zero_le_one.trans (le_max_left _ _)))
  have hsite : ‖LiftFlatScore.siteVector y p.1‖ < Real.log D.strength ^ 60 / 2 := by
    have hw : ‖p.1‖ ≤ Real.log D.strength ^ 58 :=
      hp.trans (pow_le_pow_right₀ hs (by omega : 45 ≤ 58))
    exact (((LiftFlatScore.siteVector y).le_opNorm p.1).trans
      (mul_le_mul (LiftFlatScore.siteVector_norm y) hw (norm_nonneg _)
        (Nat.cast_nonneg _))).trans_lt hscale
  have hphys : ‖g • W p‖ ≤ 1 / 2 := by
    rw [hW, norm_smul, Real.norm_of_nonneg hg]
    have hh := mul_le_mul_of_nonneg_left hsite.le hg
    change 2 * g * Real.log D.strength ^ 60 < 1 / 2 at hsmall
    linarith
  have hzero : ∀ q : D.CommonCoords, (U q).2 = 0 := fun _ => rfl
  obtain ⟨hcd, hD⟩ := hjet e g U p hphys (by rw [hzero, smul_zero, norm_zero]; norm_num)
  have heq : (fun q : D.CommonCoords => (D.chart.outputAt e q.1 y : Amb n)) =ᶠ[𝓝 p]
      fun q => commonPoint (e, g • (U q).1, g • (U q).2) := by
    have hc : Continuous (fun q => ‖g • W q‖) := (W.continuous.const_smul g).norm
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const
      (hphys.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))] with q hq
    rw [hzero, smul_zero]
    have hcoord : W q = LiftFlat.coordinatesAt q.1 y := by
      rw [hW]
      ext i
      rw [LiftFlatScore.siteVector_apply]
      rfl
    change (D.chart.outputAt e q.1 y : Amb n) = commonPoint (e, g • W q, 0)
    rw [hcoord]
    apply outputAt_eq_commonPoint
    have hq' : |g| * ‖W q‖ < 1 := by simpa only [norm_smul, Real.norm_eq_abs] using hq
    change |g| * ‖spinProj e (LiftFlat.coordinatesAt q.1 y)‖ ≤ 1
    rw [← hcoord]
    exact (mul_le_mul_of_nonneg_left (projection_norm e _) (abs_nonneg g)).trans hq'.le
  refine ⟨hcd.congr_of_eventuallyEq heq, fun j hj => ?_⟩
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  calc
    _ ≤ C * (|g| * ‖U‖) ^ j := hD j hj
    _ ≤ C * (g * M) ^ j := by
      rw [abs_of_nonneg hg]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hU hg) _)
        (zero_le_one.trans hC)
    _ = C * M ^ j * g ^ j := by rw [mul_pow]; ring
    _ ≤ C * M ^ r * g ^ j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) hj)
        (zero_le_one.trans hC)) (by positivity)

end
end SigmaModel.Tools
