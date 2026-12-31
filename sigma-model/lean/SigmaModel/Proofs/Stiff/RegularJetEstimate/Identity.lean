module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Represent
public import SigmaModel.Defs.Stiff.Expansion
import SigmaModel.Proofs.Compact.GridFacts.Weights

/-!
# `RegularJetEstimate`: the Gaussian identity

P2:L2709–2713. The Gaussian terms of the regular integral are the coefficients of the finite map
of the incoming jets, on grids of side at least ten.

The statement compares the frame which follows the prediction with the fixed pole chart. Both
are tangent coordinates for one integral over the fine spins, cut near the constant field. The
second order Laplace expansion of that integral has unique coefficients, so the two Gaussian
expectations agree.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology Matrix

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The second component of the Gaussian terms, in the form given by the expansion. -/
theorem integral_second_term {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (e2 e4 : α → ℝ) (h2 : Integrable e2 μ) (h4 : Integrable e4 μ)
    (hs : Integrable (fun y => e2 y^2) μ) :
    (∫ y, e4 y ∂μ) - (∫ y, (e2 y - ∫ z, e2 z ∂μ)^2 ∂μ) / 2 =
      (∫ y, (e4 y - e2 y^2/2) ∂μ) + (∫ z, e2 z ∂μ)^2/2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ z, e2 z ∂μ := ⟨_, rfl⟩
  have h1 : (∫ y, (e2 y - a)^2 ∂μ) = (∫ y, e2 y^2 ∂μ) - a^2 := by
    have h3 : (fun y => (e2 y - a)^2) = fun y => e2 y^2 - (2*a) * e2 y + a^2 := by
      funext y
      ring
    have i1 : Integrable (fun y => e2 y^2 - (2*a) * e2 y) μ := hs.sub (h2.const_mul _)
    rw [h3, integral_add i1 (integrable_const _), integral_sub hs (h2.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← ha]
    ring
  rw [← ha, h1, integral_sub h4 (hs.div_const 2), integral_div]
  ring

variable {D : ConditionalData g d} (h : StepData D)
include h

/-- Near zero the pole chart potential is the energy of the chart fields. -/
theorem chartPot_eq_sphEnergy :
    ∀ᶠ p in 𝓝 (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)),
      chartPot D p = sphEnergy D (spinV p.1)
        (rotField (fun _ => LinearIsometryEquiv.refl ℝ (Amb (d+1))) p.2) := by
  filter_upwards [eventually_good h] with p hp
  obtain ⟨hv, hz, _⟩ := hp
  set q : Config g.X (d+1) :=
    rotField (fun _ => LinearIsometryEquiv.refl ℝ (Amb (d+1))) p.2 with hq
  have hV (Y : g.Y) : (spinV (g := g) p.1 Y : Amb (d+1)) = driftChart (p.1 Y) :=
    spinV_coe (hv Y).le
  have hqc (x : g.X) : (q x : Amb (d+1)) = driftChart (fieldEquiv g.X d p.2 x) :=
    rotField_coe _ p.2 x (hz x).1.le
  have hc : chartField (fieldEquiv g.X d p.2) = fun x => (q x : Amb (d+1)) := by
    funext x
    exact (hqc x).symm
  unfold chartPot poleEnergyAt sphEnergy
  rw [hc, normalizedExtension_spin]
  refine congrArg (D.incoming.U q + ·) ?_
  unfold Grid.Wzero driftChartDiscrepancy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Grid.noiseChord Grid.mean
  simp only [hqc, hV]
  rfl

/-- Near zero the potential of the moving frame is the energy of the rotated chart fields. -/
theorem framePot_eq_sphEnergy :
    ∀ᶠ p in 𝓝 (0 : (g.Y → Amb d) × (g.X × Fin d → ℝ)),
      framePot D p = sphEnergy D (spinV p.1)
        (rotField (fun x => poleRot d (frameT D p.1 x)) p.2) := by
  have h1 : Tendsto (frameMap D) (𝓝 0) (𝓝 0) := by
    have := (contDiffAt_frameMap D h.psum).continuousAt.tendsto
    rwa [frameMap_zero D h.psum] at this
  filter_upwards [framePot_eventuallyEq h, h1.eventually (chartPot_eq_sphEnergy h),
    eventually_good h] with p hp hc hg
  obtain ⟨_, hz, hm⟩ := hg
  rw [hp, hc]
  refine congrArg (sphEnergy D (spinV p.1)) (funext fun x => Subtype.ext ?_)
  have hTn : ‖frameT D p.1 x‖ = 1 := by
    have h2 := (hm x).1
    unfold frameT hat
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h2)]
  have hr : (rotField (fun x => poleRot d (frameT D p.1 x)) p.2 x : Amb (d+1)) =
      mSpin D p x := by
    rw [rotField_coe _ p.2 x (hz x).1.le]
    exact poleRot_driftChart hTn (hm x).2.1 _
  have hmn : ‖mSpin D p x‖ = 1 := by
    rw [← hr]
    simp
  have hf : fieldEquiv g.X d (frameMap D p).2 x = polePart d (mSpin D p x) :=
    congrFun ((fieldEquiv g.X d).apply_symm_apply fun x => polePart d (mSpin D p x)) x
  have hd : driftChart (fieldEquiv g.X d (frameMap D p).2 x) = mSpin D p x := by
    rw [hf]
    exact driftChart_polePart hmn (hm x).2.2
  have hn : ‖fieldEquiv g.X d (frameMap D p).2 x‖ ≤ 1 := by
    have h2 := le_norm_driftChart_sub (fieldEquiv g.X d (frameMap D p).2 x)
    rw [hd] at h2
    have h3 : ‖polePart d (mSpin D p x)‖^2 ≤ 1 := by
      have h4 : ‖mSpin D p x‖^2 = 1 := by rw [hmn, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h4
      rw [EuclideanSpace.norm_sq_eq]
      simp only [polePart_apply]
      have h5 := sq_nonneg ‖mSpin D p x 0‖
      linarith only [h4, h5]
    rw [hf]
    nlinarith only [h3, norm_nonneg (polePart d (mSpin D p x))]
  rw [rotField_coe _ (frameMap D p).2 x hn, hd, hr]
  rfl

theorem tendsto_frameRot (x : g.X) :
    Tendsto (fun v : g.Y → Amb d => poleRot d (frameT D v x) (pole d)) (𝓝 0) (𝓝 (pole d)) := by
  have h1 : Tendsto (fun v : g.Y → Amb d => ((v, 0) : (g.Y → Amb d) × (g.X × Fin d → ℝ)))
      (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto (0 : g.Y → Amb d)
  have h2 := (contDiffAt_frameT D h.psum x).continuousAt.tendsto.comp h1
  rw [Prod.fst_zero, frameT_zero D h.psum] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually (eventually_good h)] with v hv
  have h3 := (hv.2.2 x).1
  have hTn : ‖frameT D v x‖ = 1 := by
    unfold frameT hat
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h3)]
  exact (poleRot_pole hTn (hv.2.2 x).2.1).symm

/-- The coefficients of the two charts are equal. -/
theorem coefficients_eq (v : g.Y → Amb d) :
    let μ := Bg.gaussianCoords 0 D.covariance
    let a2 := act2 (framePot D) v 0
    let a4 := act4 (framePot D) v 0
    let b2 := act2 (chartPot D) v (shiftW D v)
    let b4 := act4 (chartPot D) v (shiftW D v)
    (Integrable a2 μ ∧ Integrable a4 μ ∧ Integrable (fun y => a2 y^2) μ) ∧
    (Integrable b2 μ ∧ Integrable b4 μ ∧ Integrable (fun y => b2 y^2) μ) ∧
    (∫ y, a2 y ∂μ) = (∫ y, b2 y ∂μ) ∧
    (∫ y, (a4 y - a2 y^2/2) ∂μ) = ∫ y, (b4 y - b2 y^2/2) ∂μ := by
  intro μ a2 a4 b2 b4
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = taylorTerm (chartPot D) 2 (v, shiftW D v) := ⟨_, rfl⟩
  obtain ⟨i1, i2, i3, r1, hr1, H1⟩ := sphInt_expansion D h.pos h.inv (framePot D)
    (contDiffAt_framePot h) (framePot_neg h) (fun v x => poleRot d (frameT D v x))
    (tendsto_frameRot h) (framePot_eq_sphEnergy h) v 0 σ (fun y => by
      rw [zero_add, taylorTerm_two_framePot h, hσ]
      exact taylorTerm_two_shift h v y)
  obtain ⟨j1, j2, j3, r2, hr2, H2⟩ := sphInt_expansion D h.pos h.inv (chartPot D)
    (contDiffAt_chartPot D h.τpos h.smooth h.qsum) (chartPot_neg D h.τpos h.rot)
    (fun _ _ => LinearIsometryEquiv.refl ℝ (Amb (d+1))) (fun _ => tendsto_const_nhds)
    (chartPot_eq_sphEnergy h) v (shiftW D v) σ (fun y => by
      rw [hσ]
      exact taylorTerm_two_shift h v y)
  obtain ⟨I, hI, hIe⟩ := H1 (min r1 r2) (lt_min hr1 hr2) (min_le_left _ _)
  obtain ⟨J, hJ, hJe⟩ := H2 (min r1 r2) (lt_min hr1 hr2) (min_le_right _ _)
  have hIJ : ∀ᶠ s in 𝓝[>] (0:ℝ), I s = J s := by
    filter_upwards [hIe, hJe, self_mem_nhdsWithin] with s h1 h2 hs
    have h3 : 0 < s ^ Fintype.card (g.X × Fin d) * Real.exp (-σ) * (gaussConst D)⁻¹ :=
      mul_pos (mul_pos (pow_pos hs _) (Real.exp_pos _))
        (inv_pos.mpr (gaussConst_pos D h.pos h.inv))
    rw [framePot_zero h] at h1
    exact mul_left_cancel₀ h3.ne' (h1.symm.trans h2)
  obtain ⟨e1, e2⟩ := expansion_unique I J hI hJ hIJ
  exact ⟨⟨i1, i2, i3⟩, ⟨j1, j2, j3⟩, e1, e2⟩

/-- The homogeneous terms of the regular integral are those of the moving frame potential. -/
theorem coreTerm_eq_taylorTerm (j : ℕ) (hj : j ≤ 7) (v : g.Y → Amb d)
    (z : EuclidCoords g.X d) : D.coreTerm j v z = taylorTerm (framePot D) j (v, z) :=
  iteratedDeriv_line_zero (contDiffAt_framePot h) hj (v, z)

/-- The Gaussian identity. -/
theorem gaussianTerms_actionTerms (v : g.Y → Amb d) :
    gaussianTerms D.covariance (D.actionTerms v) =
      driftGaussianTerms (g.Q D.φ) D.tensors (g.C D.φ D.incoming.K) v := by
  have : IsGaussian (Bg.gaussianCoords 0 D.covariance) := by
    unfold Bg.gaussianCoords
    exact isGaussian_map_of_measurable
      (L := (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : g.X × Fin d => ℝ)).toContinuousLinearMap)
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : g.X × Fin d => ℝ)).continuous.measurable
  have hE := coefficients_eq h v
  dsimp only at hE
  obtain ⟨⟨i1, i2, i3⟩, ⟨j1, j2, j3⟩, e1, e2⟩ := hE
  have hA : D.actionTerms v =
      fun z => (act2 (framePot D) v 0 z, act4 (framePot D) v 0 z) := by
    funext z
    unfold ConditionalData.actionTerms act2 act4
    rw [coreTerm_eq_taylorTerm h 4 (by norm_num), coreTerm_eq_taylorTerm h 6 (by norm_num),
      zero_add]
    rfl
  have hB : driftGaussianTerms (g.Q D.φ) D.tensors (g.C D.φ D.incoming.K) v =
      gaussianTerms D.covariance (fun z => (act2 (chartPot D) v (shiftW D v) z,
        act4 (chartPot D) v (shiftW D v) z)) := by
    have hR (z : g.X × Fin d → ℝ) :
        driftActionTerms (g.Q D.φ) D.tensors (fun x =>
          (∑ y, (g.C D.φ D.incoming.K * (g.Q D.φ)ᵀ) x y • v y) +
            (WithLp.toLp 2 fun a => z (x, a))) v =
        (act2 (chartPot D) v (shiftW D v) z, act4 (chartPot D) v (shiftW D v) z) := by
      have hu : (fun x => (∑ y, (g.C D.φ D.incoming.K * (g.Q D.φ)ᵀ) x y • v y) +
          (WithLp.toLp 2 fun a => z (x, a))) = fieldEquiv g.X d (shiftW D v + z) := by
        rw [map_add]
        unfold shiftW
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rfl
      rw [hu]
      unfold driftActionTerms act2 act4
      rw [taylorTerm_chartPot D h.τpos h.smooth h.qsum 4 (by norm_num),
        taylorTerm_chartPot D h.τpos h.smooth h.qsum 6 (by norm_num)]
      norm_num [Nat.factorial]
      exact ⟨rfl, rfl⟩
    unfold driftGaussianTerms gaussianTerms
    simp only [hR]
    rfl
  rw [hA, hB]
  unfold gaussianTerms
  dsimp only
  rw [integral_second_term _ _ _ i1 i2 i3, integral_second_term _ _ _ j1 j2 j3, e1, e2]

omit h in
/-- The data of a step satisfying the input conditions, on grids of side at least ten. -/
theorem stepData_of_input (h10 : 10 ≤ g.L) {c B a csp M' p Cc ac Ch ch vh : ℝ}
    {M Ader : ℕ → ℝ} {j : ℕ} (hin : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hpos : D.stiffness.PosDef) (hinv : D.stiffness⁻¹ = D.covariance) : StepData D where
  τpos := hin.2.2.1.2.2.2.2.1
  smooth := hin.2.2.2.2.2.1.1
  rot := hin.2.2.2.2.2.1.2.1
  hess := hin.2.2.2.2.2.1.2.2.1
  qsum := fun y => CompactGridFacts.Q_sum hin.2.1 hin.1 h10 y
  precision := ⟨c, B, a, hin.2.2.2.1⟩
  pos := hpos
  inv := hinv

end SigmaModel.RegularJetEstimate
