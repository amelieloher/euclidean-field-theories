module

public import SigmaModel.Proofs.Drift.FiniteCoarse.Precision
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments

/-! # DriftFiniteCoarseLaplace, L2188–2193, L2217 and L2458–2467. -/

public section

open MeasureTheory Finset
open scoped Matrix Kronecker

namespace SigmaModel

open DriftFiniteCoarseAux DriftFinite DriftTorus

noncomputable section

private theorem energyAction_smooth {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (P : Periods X) (u : X → Amb d) (n : ℕ) :
    ContDiffAt ℝ n (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) 0 := by
  unfold driftFiniteEnergyAction driftFiniteQuadratic DriftTensor.diag
  simp_rw [Matrix.of_apply, scalar_fold_eval hh hT, quartic_fold_eval hh hT]
  change ContDiffAt ℝ n (fun t => _ + t * _ / 24 +
    t^2 * (∑ I : Fin 6 → X, driftFoldTensor P T.G I (fun i => u (I i))) / 720) 0
  fun_prop

private theorem action_coeff_add {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    {T : DriftSeries d Lattice} {h : ℝ} (hh : 0 < h) (hT : IsDriftJetLocal h T)
    (P : Periods X) (u : X → Amb d) (n : ℕ) :
    driftFiniteCoeff n (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u +
      driftFiniteAreaAction t u) =
      driftFiniteCoeff n (fun t => driftFiniteEnergyAction ((T.eval t).fold P) t u) +
        driftFiniteCoeff n (fun t => driftFiniteAreaAction t u) := by
  unfold driftFiniteCoeff
  rw [iteratedDeriv_fun_add (energyAction_smooth hh hT P u n)
    (show ContDiffAt ℝ n (fun t => driftFiniteAreaAction t u) 0 by
      unfold driftFiniteAreaAction; fun_prop), add_div]

private theorem phase_integrable {d s : ℕ} [NeZero s] (F : FormClass)
    {κ : Lattice → ℝ} (hκ : IsForm F κ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (ha : CoefBound a σ C) (e : Sph (d+1))
    (P : Matrix (DriftFinitePin s d) (DriftFinitePin s d) ℝ) :
    let X (z : DriftFinitePin s d → ℝ) := phaseFirst κ a (frameEquiv e z)
    let Y (z : DriftFinitePin s d → ℝ) := phaseSecond κ a (frameEquiv e z)
    Integrable X (Bg.gaussianCoords 0 P) ∧ Integrable Y (Bg.gaussianCoords 0 P) ∧
      Integrable (fun z => X z ^ 2) (Bg.gaussianCoords 0 P) := by
  intro X Y
  have hC : 0 ≤ C := by simpa using (ha (1,2) (by simp [polyOrders])).2 ∅
  obtain ⟨B, hB, hb⟩ := phase_growth (d+1) F C hC
  obtain ⟨hc₁, hc₂⟩ := phase_coefficients_continuous (s := s) e κ a
  let M := B * (s : ℝ)^2 * (1 + Real.sqrt (d : ℝ))^6
  have hg (z : DriftFinitePin s d → ℝ) :
      |X z| ≤ M * (1+‖z‖)^6 ∧ |Y z| ≤ M * (1+‖z‖)^6 := by
    have h := hb s κ hκ a σ ha e (frameEquiv e z)
    have hnorm := frame_norm e z
    have h' : 1 + ‖frameEquiv e z‖ ≤ (1 + Real.sqrt (d : ℝ)) * (1 + ‖z‖) := by
      change ‖frameEquiv e z‖ ≤ Real.sqrt (d : ℝ) * ‖z‖ at hnorm
      nlinarith only [hnorm, norm_nonneg z, Real.sqrt_nonneg (d : ℝ)]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖frameEquiv e z‖) h' 6
    have h'' := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ B * (s:ℝ)^2)
    rw [mul_pow, ← mul_assoc] at h''
    exact ⟨h.1.trans h'', h.2.trans h''⟩
  have hX : Measurable X := hc₁.measurable.comp (frameEquiv e).measurable
  have hY : Measurable Y := hc₂.measurable.comp (frameEquiv e).measurable
  have hi := (Bg.Homotopy.gaussian_power_integrable 0 P 6).const_mul M
  refine ⟨hi.mono' hX.aestronglyMeasurable (ae_of_all _ fun z => (hg z).1),
    hi.mono' hY.aestronglyMeasurable (ae_of_all _ fun z => (hg z).2), ?_⟩
  apply ((Bg.Homotopy.gaussian_power_integrable 0 P 12).const_mul (M^2)).mono'
    (hX.aestronglyMeasurable.pow 2)
  apply ae_of_all _
  intro z
  change ‖X z ^ 2‖ ≤ M ^ 2 * (1+‖z‖)^12
  rw [norm_pow, Real.norm_eq_abs]
  have he := pow_le_pow_left₀ (abs_nonneg _) (hg z).1 2
  rwa [mul_pow, ← pow_mul] at he

theorem DriftFiniteCoarseLaplace.proof : DriftFiniteCoarseLaplace.Stmt := by
  intro d hd F κ a σ C hκ ha h hh T hT hjet s _ hs
  let P := Periods.square s s
  let V := fun t => (T.eval t).fold P
  let U := driftFormalEnergy (n := d+1) P univ κ a
  let μ := driftFinitePinnedGaussian d (Matrix.of (V 0).K)
  let A := fun j z => driftFiniteCoeff j (fun t =>
    driftFiniteEnergyAction (V t) t (driftFiniteUnpin z) +
      driftFiniteAreaAction t (driftFiniteUnpin z))
  let B := driftFiniteLogCoeffs μ (A 1) (A 2)
  change (∀ x y, ContDiffAt ℝ 2 (fun t => (V t).K x y) 0) ∧
    (∀ I w, ContDiffAt ℝ 2 (fun t => (V t).F I w) 0) ∧
    (∀ I w, ContDiffAt ℝ 2 (fun t => (V t).G I w) 0) ∧
    (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, (V t).F I w = A w) ∧
    (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, (V t).G I w = A w) ∧
    ∀ χ, IsDriftCutoff U χ → ∃ c, DriftExpansion
      (fun t => Real.log (driftPartition U χ t)) ((d:ℝ)*((s:ℝ)^2-1)/2) c B.1 B.2
  refine ⟨scalar_fold_smooth hh hT P, quartic_fold_smooth hh hT P,
    sextic_fold_smooth T P, quartic_fold_multilinear hh hT P,
    sextic_fold_multilinear hh hT P, ?_⟩
  intro χ hχ
  let e : Sph (d+1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  let H₀ := Bg.pinnedMatrix (kinetic s κ) 0
  let N := H₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hH := pinned_leading (by omega : 0 < d) hs e hκ ha hh hT hjet
  have hμ : μ = Bg.gaussianCoords 0 N⁻¹ := by
    unfold μ driftFinitePinnedGaussian driftFiniteGaussian
    change Bg.gaussianCoords 0 ((Bg.pinnedMatrix (Matrix.of (V 0).K) 0)⁻¹ ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℝ)) = _
    rw [hH]
    simp [N, H₀, Matrix.inv_kronecker]
  let X (z : DriftFinitePin s d → ℝ) := phaseFirst κ a (frameEquiv e z)
  let Y (z : DriftFinitePin s d → ℝ) := phaseSecond κ a (frameEquiv e z)
  have hA (z : DriftFinitePin s d → ℝ) : X z = -A 1 z ∧ Y z = -A 2 z := by
    have he₁ := phase_matches_action e hκ ha hh hT hjet hs z 1
    have he₂ := phase_matches_action e hκ ha hh hT hjet hs z 2
    have hphase := phaseRay_coeff e κ a z
    change phaseFirst κ a (frameEquiv e z) = -A 1 z ∧
      phaseSecond κ a (frameEquiv e z) = -A 2 z
    rw [← hphase.1, ← hphase.2]
    exact ⟨he₁.trans (congrArg Neg.neg (action_coeff_add hh hT P _ 1).symm),
      he₂.trans (congrArg Neg.neg (action_coeff_add hh hT P _ 2).symm)⟩
  obtain ⟨c, hE⟩ := cutoff_gaussian_expansion (by omega : 2 ≤ d+1) hs hκ a ha e hχ
  change DriftExpansion (fun t => Real.log (driftPartition U χ t))
    ((((d+1 : ℕ) : ℝ)-1)*((s:ℝ)^2-1)/2) c
    (∫ z, X z ∂Bg.gaussianCoords 0 N⁻¹)
    ((∫ z, Y z + X z ^ 2 / 2 ∂Bg.gaussianCoords 0 N⁻¹) -
      (∫ z, X z ∂Bg.gaussianCoords 0 N⁻¹)^2/2) at hE
  obtain ⟨hXi, hYi, hXXi⟩ := phase_integrable F hκ ha e N⁻¹
  rw [← hμ] at hE hXi hYi hXXi
  have hInt : (∫ z, Y z + X z ^ 2 / 2 ∂μ) =
      (∫ z, Y z ∂μ) + (∫ z, X z ^ 2 ∂μ) / 2 := by
    rw [integral_add hYi (hXXi.div_const 2), integral_div]
  rw [hInt] at hE
  simp_rw [(fun z => (hA z).1), (fun z => (hA z).2), integral_neg, neg_sq] at hE
  have hl : ((((d+1 : ℕ) : ℝ)-1)*((s:ℝ)^2-1)/2) =
      (d:ℝ)*((s:ℝ)^2-1)/2 := by push_cast; ring
  rw [hl] at hE
  refine ⟨c, ?_⟩
  convert hE using 1
  · rfl
  · change _ = -(∫ z, A 2 z ∂μ) + (∫ z, A 1 z ^ 2 ∂μ)/2 -
      (∫ z, A 1 z ∂μ)^2/2
    unfold B driftFiniteLogCoeffs
    ring

end

end SigmaModel
