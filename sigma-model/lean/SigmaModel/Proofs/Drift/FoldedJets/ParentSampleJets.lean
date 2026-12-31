module

public import SigmaModel.Proofs.Drift.FoldedJets.ParentNumerator
public import SigmaModel.Proofs.Drift.FoldedJets.ChartCap
public import SigmaModel.Proofs.Drift.FoldedJets.SampleTangent

/-!
# The Taylor coefficients of the parent Gaussian perturbation,
L1926 and L2231–2236.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput Filter Asymptotics
open scoped Matrix Topology

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y] [DecidableEq Y]
    (I : SigmaModel.FormalInput (Site s s) Y) (v : Y → Amb d)
    {κ : Lattice → ℝ} {F : FormClass} (hκ : IsForm F κ) (D : ExactInputData I κ)
    (hP : I.fine = Periods.square s s) (hSym : I.sym = Finset.univ)
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound I.poly σ K)
    (Z : Site s s × Fin (d+1) → ℝ)

local notation "Zf" => (fun x => WithLp.toLp 2 fun i => Z (x,i))
local notation "φ" => legValue (pole d) (fun y => liftTail (v y)) Zf

def parentSample (g : ℝ) : Site s s → Amb (d+1) :=
  parentLin I v g Z + scaledMean I v g

omit [DecidableEq Y] in
theorem parent_sample_smooth {r : ℕ∞} : ContDiff ℝ r (parentSample I v Z) := by
  have h₁ : ContDiff ℝ r (fun g => parentLin I v g Z) :=
    (ContinuousLinearMap.apply ℝ _ Z).contDiff.comp (parent_lin_smooth I v)
  have h₂ : ContDiff ℝ r (scaledMean I v) :=
    contDiff_pi.mpr fun x => scaled_mean_smooth I v x
  exact h₁.add h₂

include D in
theorem parent_sample_tangent :
    ∀ᶠ g in 𝓝 0, ∀ x, inner ℝ (scaledRef I v g x) (parentSample I v Z g x) = 0 := by
  have hp : ((Matrix.of I.full)ᵀ * Matrix.of I.full).PosDef := by
    rw [full_gram I,D.precision]
    exact D.covariance.inv
  filter_upwards [parent_ref_near I v] with g hg x
  rw [parentSample, ← parent_affine_sample I v g hg.1, ← parent_spin_val I v g hg.1]
  exact scaled_sample_tangent (parentSpin I v g) (Matrix.of I.full) (Matrix.of I.ops.cov)
    (scaledOffset I v g) D.covariance hp Z x

include D in
theorem parent_mean_tangent :
    ∀ᶠ g in 𝓝 0, ∀ x, inner ℝ (scaledRef I v g x) (scaledMean I v g x) = 0 := by
  filter_upwards [parent_ref_near I v] with g hg x
  rw [← parent_spin_val I v g hg.1, ← parent_mean_eq I v g hg.1]
  exact ((TangentGaussian.proof (Site s s) (RowOf (Site s s) ⊕ Y) (d+1)
    (parentSpin I v g) (Matrix.of I.full) (Matrix.of I.ops.cov) D.covariance).2.2.2
      (scaledOffset I v g) 0).1 x

private theorem pole_unit : inner ℝ (pole d) (pole d) = 1 := by
  rw [real_inner_self_eq_norm_sq]
  simp [pole]

private theorem pole_tangent (v : Amb d) : inner ℝ (pole d) (liftTail v) = 0 := by
  rw [pole_inner]
  rfl

private def sampleRead (g : ℝ) := parentRead I v g (parentSample I v Z g)

omit [DecidableEq Y] in
private theorem sample_read_continuous : Continuous (sampleRead I v Z) := by
  let R : ℝ → ℝ × (Site s s → Amb (d+1)) := fun g => (g,parentSample I v Z g)
  let A : ℝ × (Site s s → Amb (d+1)) → Site s s → Amb d :=
    fun p => parentRead I v p.1 p.2
  have hR : Continuous R := continuous_id.prodMk (parent_sample_smooth I v Z (r := 0)).continuous
  have hA : Continuous A := (parent_read_smooth I v (r := 0)).continuous
  change Continuous (A ∘ R)
  exact hA.comp hR

include D in
private theorem sample_block_mean_near :
    ∀ᶠ g in 𝓝 (0:ℝ), ∀ y, 3/4 ≤
      ‖∑ x, I.ops.avg y x • driftChart (g • sampleRead I v Z g x)‖^2 := by
  let u := sampleRead I v Z
  have hu : Continuous u := sample_read_continuous I v Z
  apply Filter.eventually_all.mpr
  intro y
  have h (x : Site s s) : Continuous (fun g : ℝ => driftChart (g • u g x)) :=
    DriftMeanCoordinates.continuous_chart.comp
      (continuous_id.smul ((continuous_apply x).comp hu))
  have hc : Continuous (fun g : ℝ => ‖∑ x, I.ops.avg y x • driftChart (g • u g x)‖^2) :=
    (continuous_finsetSum _ (fun x _ => (h x).const_smul (I.ops.avg y x))).norm.pow 2
  have h0 : ‖∑ x, I.ops.avg y x • driftChart ((0:ℝ) • u 0 x)‖^2 = 1 := by
    simp only [zero_smul, show driftChart (0:Amb d) = pole d by
      ext i; cases i using Fin.cases <;> simp [driftChart,pole], ← Finset.sum_smul]
    rw [show (∑ x, I.ops.avg y x) = 1 by simpa [tsum_fintype] using (D.mass.avg y).tsum_eq]
    simp [pole]
  exact (continuousAt_const.eventually_lt hc.continuousAt (by rw [h0]; norm_num)).mono
    fun _ h => h.le

omit [DecidableEq Y] in
private theorem sample_graph_read (g : ℝ)
    (hg : ∀ y, g^2*‖v y‖^2 ≤ 1/4)
    (hT : ∀ x, ‖scaledRef I v g x‖ = 1)
    (hcloseT : ∀ x, ‖scaledRef I v g x - pole d‖ < 1/4)
    (hw : ∀ x, g^2*‖parentSample I v Z g x‖^2 ≤ 1/4)
    (hclose : ∀ x, ‖g • parentBase (v (I.parent x)) g (parentSample I v Z g x)‖ < 1/4)
    (ht : ∀ x, inner ℝ (scaledRef I v g x) (parentSample I v Z g x) = 0) :
    ∀ x, pathFineSpin I φ x g = driftChart (g • sampleRead I v Z g x) := by
  let w := parentSample I v Z g
  have hchart (x : Site s s) : pathChart I φ x g = g • w x :=
    parent_sample_scaled I v Z g hg x
  let q := graphAmbient (parentSpin I v g) (g • w)
  have hqunit (x : Site s s) : ‖q x‖ = 1 := by
    apply graph_norm_unit (parentSpin I v g x)
    · rw [Pi.smul_apply, parent_spin_val I v g hg,real_inner_smul_right,ht x,mul_zero]
    · have hn : ‖g • w x‖^2 = g^2*‖w x‖^2 := by
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      change ‖g • w x‖ ≤ 1
      nlinarith [hw x,norm_nonneg (g • w x)]
  have hclose' (x : Site s s) : ‖q x - pole d‖ < 1/4 := by
    rw [show q x = _ from parent_graph_base I v g hg w hw x,add_sub_cancel_left]
    exact hclose x
  have hcap := cap_of_close I v g q hqunit hT hclose' hcloseT
  intro x
  have h : pathFineSpin I φ x g = q x := by
    unfold pathFineSpin q graphAmbient
    rw [hchart x, real_inner_self_eq_norm_sq, Pi.smul_apply, parent_spin_val I v g hg]
    unfold pathRef scaledRef
    rw [path_out_chart v Zf g _, ← out_base_chart _ g (hg _)]
  rw [h, chart_eq_of_unit _ (hqunit x) ((pole_inner (q x)) ▸ (hcap.2.1 x).le),
    show q x = pole d + g • parentBase (v (I.parent x)) g (w x) from
      parent_graph_base I v g hg w hw x, tail_shift]
  rfl

omit [DecidableEq Y] in
private theorem sample_read_small (g : ℝ)
    (hclose : ∀ x, ‖g • parentBase (v (I.parent x)) g (parentSample I v Z g x)‖ < 1/4) :
    ∀ x, g^2*‖sampleRead I v Z g x‖^2 ≤ 1/4 := by
  intro x
  let B := parentBase (v (I.parent x)) g (parentSample I v Z g x)
  have hB : ‖g • B‖ < 1/4 := hclose x
  have htail := read_tail_norm_le (g • B)
  rw [tail_scale] at htail
  have hn : ‖g • readTail B‖^2 = g^2*‖readTail B‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  change g^2*‖readTail B‖^2 ≤ 1/4
  nlinarith [htail.trans_lt hB, norm_nonneg (g • readTail B)]

include hκ D hP hSym ha in
theorem parent_numerator_germ :
    (fun g => ∑ y, numeratorPath I φ y g) =ᶠ[𝓝 0]
      fun g => g^2 * truncatedParentPhase I v κ g (parentSample I v Z g) := by
  let w := parentSample I v Z
  have hw : Continuous w := (parent_sample_smooth I v Z (r := 0)).continuous
  let R := ‖w 0‖ + 1
  have hwnear : ∀ᶠ g in 𝓝 0, ‖w g‖ ≤ R :=
    (hw.continuousAt.norm.eventually_lt_const (by unfold R; linarith)).mono fun _ h => h.le
  filter_upwards [parent_ref_near I v, hwnear, uniform_chart_small I v R,
    parent_sample_tangent I v D Z, sample_block_mean_near I v D Z]
    with g hg hw' hsmall ht hmean'
  obtain ⟨h₁,_,h₃,_⟩ := hsmall (w g) hw'
  have hchart (x : Site s s) : pathChart I φ x g = g • w g x :=
    parent_sample_scaled I v Z g hg.1 x
  have hq := sample_graph_read I v Z g hg.1 hg.2.1 hg.2.2 h₁ h₃ ht
  have hu := sample_read_small I v Z g h₃
  have hcost := physical_cost_read I hκ D hP hSym ha v Zf g (sampleRead I v Z g)
    hg.1 hu hq hmean'
  exact parent_numerator_read I v κ Zf g hg.1 (w g) hchart h₁ hcost

include D in
theorem parent_phase_sample_smooth {r : ℕ∞} :
    ContDiffAt ℝ r (fun g => parentPhase I v κ g (parentSample I v Z g)) 0 := by
  have hN := (normal_det_near I v D.covariance D.precision).self_of_nhds
  have hd : (1 + Matrix.of I.ops.cov * radialMatrix I v 0).det ≠ 0 := by
    rw [radial_scale,zero_pow (by decide : 2 ≠ 0),zero_smul,mul_zero,add_zero,Matrix.det_one]
    exact one_ne_zero
  have h := parent_phase_smooth_at I v κ (0,parentSample I v Z 0) hN hd (r := r)
  exact h.comp 0 (contDiffAt_id.prodMk (parent_sample_smooth I v Z).contDiffAt)

include D in
theorem parent_phase_truncation_order :
    (fun g => parentPhase I v κ g (parentSample I v Z g) -
      truncatedParentPhase I v κ g (parentSample I v Z g)) =O[𝓝 0] fun g => g^6 := by
  have hw (x : Site s s) : ContinuousAt (fun g => parentSample I v Z g x) 0 :=
    (continuous_apply x).continuousAt.comp
      (parent_sample_smooth I v Z (r := 0)).continuous.continuousAt
  have hm (x : Site s s) : ContinuousAt (fun g => scaledMean I v g x) 0 :=
    (scaled_mean_smooth I v x (r := 0)).continuous.continuousAt
  have hN := normal_remainder_order I v D.covariance D.precision (parentSample I v Z) hw
    (parent_sample_tangent I v D Z)
  have hM := normal_remainder_order I v D.covariance D.precision (scaledMean I v) hm
    (parent_mean_tangent I v D)
  have hL := parent_logdet_order I v
  have h := ((hL.sub (hN.sub hM)).const_mul_left (1/2 : ℝ))
  apply h.congr_left
  intro g
  unfold parentPhase truncatedParentPhase
  dsimp only
  ring

include hκ D hP hSym ha in
theorem parent_phase_coefficients (j : ℕ) (hj : j ≤ 4) :
    (j.factorial : ℝ)⁻¹ *
      iteratedDeriv j (fun g => parentPhase I v κ g (parentSample I v Z g)) 0 =
        ∑ y, (I.term j y).eval φ := by
  let W (g : ℝ) := parentPhase I v κ g (parentSample I v Z g)
  have hw := parent_phase_sample_smooth I v D Z (κ := κ) (r := 6)
  have h := (isBigO_refl (fun g : ℝ => g^2) (𝓝 0)).mul
    (parent_phase_truncation_order I v D Z)
  have h' : (fun g => g^2*W g - ∑ y, numeratorPath I φ y g) =O[𝓝 0] fun g => g^8 := by
    refine h.congr' ?_ (Filter.Eventually.of_forall fun g => by ring)
    filter_upwards [parent_numerator_germ I v hκ D hP hSym ha Z] with g hg
    rw [hg]
    dsimp only [W]
    ring
  exact numerator_scaled_coefficients I φ D.mass (pole_unit (d := d))
    (fun y => pole_tangent (v y)) ha W hw
    (h'.trans (isLittleO_pow_pow (by decide : 7 < 8)).isBigO) j hj

end

end SigmaModel.DriftFoldedJets

