module

public import SigmaModel.Proofs.Pin.Patch.UncutExtension
public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets
public import SigmaModel.Proofs.Pin.Patch.SourceSmooth

/-! PinPatchTensor, L4409–L4411: bounded clipped arguments for the vector inverse.
The dependence on the parent spins is retained as an independent parameter. -/

public section

namespace SigmaModel.PinPatch

open Bg LiftFlatScore LiftUncutSmoothProof
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev ModelArgs := (Coarse D → Amb n) × (Fine D → Amb n)

@[expose] def modelQ (p : ModelArgs D) (x : Fine D) : Amb n :=
  Real.sqrt (1 - spinNoise D.strength ^ 2 * ‖p.2 x‖ ^ 2) • p.1 (D.chart.parent x) +
    spinNoise D.strength • p.2 x

@[expose] def modelTangent (v : Coarse D → Amb n) : Matrix D.InputCoord D.InputCoord ℝ :=
  open Classical in
  Matrix.of fun i j => if i.1 = j.1 then
    spinProj (v (D.chart.parent i.1)) (EuclideanSpace.single j.2 1) i.2 else 0

@[expose] def modelPrecision (v : Coarse D → Amb n) : Matrix D.InputCoord D.InputCoord ℝ :=
  open Classical in
  let P := modelTangent D v
  P * Matrix.of (spinCovCoords n (D.chart.kinetic + D.chart.avgᵀ * D.chart.avg)) * P + (1 - P)

@[expose] def modelDrift (v : Coarse D → Amb n) : D.InputCoord → ℝ :=
  (spinNoise D.strength)⁻¹ • (modelTangent D v *ᵥ
    (Matrix.of (spinCovCoords n D.chart.kinetic) *ᵥ fun i => v (D.chart.parent i.1) i.2))

theorem modelTangent_trace (V : Config (Coarse D) n) :
    modelTangent D (ambientConfig V) = D.chart.tangent V := by
  classical
  ext i j
  simp [modelTangent, LiftChart.tangent, ambientConfig]

theorem modelPrecision_trace (V : Config (Coarse D) n) :
    modelPrecision D (ambientConfig V) = D.chart.precision V := by
  unfold modelPrecision LiftChart.precision
  rw [modelTangent_trace]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem modelDrift_trace (V : Config (Coarse D) n) :
    modelDrift D (ambientConfig V) = D.chart.drift V := by
  unfold modelDrift LiftChart.drift
  rw [modelTangent_trace]
  rfl

theorem modelTangent_smooth : ContDiff ℝ (⊤ : ENat) (modelTangent D) := by
  classical
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  unfold modelTangent
  simp only [Matrix.of_apply]
  by_cases h : i.1 = j.1
  · simp only [h, ite_true]
    have hs : ContDiff ℝ (⊤ : ENat) (fun v : Coarse D → Amb n =>
        spinProj (v (D.chart.parent i.1)) (EuclideanSpace.single j.2 1)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro v
      exact LiftUncutSmoothProof.spinProj_smooth (contDiff_apply ℝ _ _).contDiffAt contDiffAt_const
    rw [← h]
    exact (EuclideanSpace.proj i.2).contDiff.comp hs
  · simp only [h, ite_false]
    exact contDiff_const

theorem modelPrecision_smooth : ContDiff ℝ (⊤ : ENat) (modelPrecision D) := by
  unfold modelPrecision
  have h := modelTangent_smooth D
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
  have he a b := contDiff_pi.mp (contDiff_pi.mp h a) b
  exact (ContDiff.sum fun k _ => (ContDiff.sum fun l _ =>
    (he i l).mul contDiff_const).mul (he k j)).add (contDiff_const.sub (he i j))

theorem modelDrift_smooth : ContDiff ℝ (⊤ : ENat) (modelDrift D) := by
  have h := modelTangent_smooth D
  have hv (i : D.InputCoord) : ContDiff ℝ (⊤ : ENat)
      (fun v : Coarse D → Amb n => v (D.chart.parent i.1) i.2) :=
    (EuclideanSpace.proj i.2).contDiff.comp (contDiff_apply ℝ _ _)
  apply contDiff_pi.mpr
  intro i
  unfold modelDrift
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have ht j := contDiff_pi.mp (contDiff_pi.mp h i) j
  fun_prop

theorem modelQ_smooth (p : ModelArgs D)
    (h : ∀ x, spinNoise D.strength * ‖p.2 x‖ < 1)
    (hg : 0 ≤ spinNoise D.strength) :
    ContDiffAt ℝ (⊤ : ENat) (modelQ D) p := by
  apply contDiffAt_pi.mpr
  intro x
  have hu : ContDiffAt ℝ (⊤ : ENat) (fun p : ModelArgs D => p.2 x) p :=
    (contDiff_apply ℝ _ _).contDiffAt.comp _ contDiffAt_snd
  have hv : ContDiffAt ℝ (⊤ : ENat) (fun p : ModelArgs D => p.1 (D.chart.parent x)) p :=
    (contDiff_apply ℝ _ _).contDiffAt.comp _ contDiffAt_fst
  have hpos : 0 < 1 - spinNoise D.strength ^ 2 * ‖p.2 x‖ ^ 2 := by
    have hh := (sq_lt_sq₀ (mul_nonneg hg (norm_nonneg _)) zero_le_one).mpr (h x)
    rw [mul_pow, one_pow] at hh
    linarith
  exact (((contDiffAt_const.sub (contDiffAt_const.mul (hu.norm_sq ℝ))).sqrt
    hpos.ne').smul hv).add (hu.const_smul _)

@[expose] def modelW (F : ((Fine D → Amb n) × (Coarse D → Amb n)) → ℝ)
    (p : ModelArgs D) : ℝ :=
  F (modelQ D p, p.1) + (∑ x, Real.log (1 - spinNoise D.strength ^ 2 * ‖p.2 x‖ ^ 2) / 2) -
    spinChartQuadratic (modelPrecision D p.1) (-modelDrift D p.1)
      (fun a => p.2 a.1 a.2)

theorem modelW_smooth (F : ((Fine D → Amb n) × (Coarse D → Amb n)) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F) (p : ModelArgs D)
    (h : ∀ x, spinNoise D.strength * ‖p.2 x‖ < 1)
    (hg : 0 ≤ spinNoise D.strength) :
    ContDiffAt ℝ (⊤ : ENat) (modelW D F) p := by
  have hq := modelQ_smooth D p h hg
  have harea (x : Fine D) : ContDiffAt ℝ (⊤ : ENat)
      (fun p : ModelArgs D => Real.log (1 - spinNoise D.strength ^ 2 * ‖p.2 x‖ ^ 2) / 2) p := by
    have hu : ContDiffAt ℝ (⊤ : ENat) (fun p : ModelArgs D => p.2 x) p :=
      (contDiff_apply ℝ _ _).contDiffAt.comp _ contDiffAt_snd
    have hpos : 0 < 1 - spinNoise D.strength ^ 2 * ‖p.2 x‖ ^ 2 := by
      have hh := (sq_lt_sq₀ (mul_nonneg hg (norm_nonneg _)) zero_le_one).mpr (h x)
      rw [mul_pow, one_pow] at hh
      linarith
    exact ((contDiffAt_const.sub (contDiffAt_const.mul (hu.norm_sq ℝ))).log hpos.ne').div_const _
  have hquad : ContDiff ℝ (⊤ : ENat) (fun p : ModelArgs D =>
      spinChartQuadratic (modelPrecision D p.1) (-modelDrift D p.1)
        (fun a => p.2 a.1 a.2)) := by
    have hp : ContDiff ℝ (⊤ : ENat) (fun p : ModelArgs D => modelPrecision D p.1) :=
      (modelPrecision_smooth D).comp contDiff_fst
    have hd : ContDiff ℝ (⊤ : ENat) (fun p : ModelArgs D => modelDrift D p.1) :=
      (modelDrift_smooth D).comp contDiff_fst
    have hpe i j := contDiff_pi.mp (contDiff_pi.mp hp i) j
    have hde i := contDiff_pi.mp hd i
    have hc (i : D.InputCoord) : ContDiff ℝ (⊤ : ENat)
        (fun p : ModelArgs D => p.2 i.1 i.2) :=
      (EuclideanSpace.proj i.2).contDiff.comp ((contDiff_apply ℝ _ _).comp contDiff_snd)
    unfold spinChartQuadratic
    simp only [Pi.neg_apply]
    fun_prop
  exact ((hF.contDiffAt.comp p (hq.prodMk contDiffAt_fst)).add
    (ContDiffAt.sum fun x _ => harea x)).sub hquad.contDiffAt

@[expose] def modelSource
    (G : ((Fine D → Amb n) × (Coarse D → Amb n)) → LiftLabel (Fine D) n → ℝ)
    (p : ModelArgs D) : D.InputCoord → ℝ :=
  fun a => ((spinNoise D.strength)⁻¹ • spinProj (p.1 (D.chart.parent a.1))
    (liftGenerator (G (modelQ D p, p.1)) a.1 (modelQ D p a.1)) : Amb n) a.2

theorem modelSource_smooth
    (G : ((Fine D → Amb n) × (Coarse D → Amb n)) → LiftLabel (Fine D) n → ℝ)
    (hG : ContDiff ℝ (⊤ : ENat) G) (p : ModelArgs D)
    (h : ∀ x, spinNoise D.strength * ‖p.2 x‖ < 1)
    (hg : 0 ≤ spinNoise D.strength) :
    ContDiffAt ℝ (⊤ : ENat) (modelSource D G) p := by
  have hq := modelQ_smooth D p h hg
  have hG' : ContDiffAt ℝ (⊤ : ENat) (fun p => G (modelQ D p, p.1)) p :=
    hG.contDiffAt.comp p (hq.prodMk contDiffAt_fst)
  apply contDiffAt_pi.mpr
  intro a
  have hgen : ContDiffAt ℝ (⊤ : ENat)
      (fun p => liftGenerator (G (modelQ D p, p.1)) a.1) p := by
    unfold liftGenerator
    exact ContDiffAt.sum fun τ _ => (contDiffAt_pi.mp hG' (a.1,τ)).smul contDiffAt_const
  have hu := hgen.clm_apply (contDiffAt_pi.mp hq a.1)
  have hv : ContDiffAt ℝ (⊤ : ENat)
      (fun p : ModelArgs D => p.1 (D.chart.parent a.1)) p :=
    (contDiff_apply ℝ _ _).contDiffAt.comp _ contDiffAt_fst
  exact (EuclideanSpace.proj a.2).contDiff.contDiffAt.comp _
    ((LiftUncutSmoothProof.spinProj_smooth hv hu).const_smul (spinNoise D.strength)⁻¹)

end

end SigmaModel.PinPatch
