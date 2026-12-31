module

public import SigmaModel.Statements.Bg.Lattice.Poisson
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier coefficient estimates on the momentum square

Coordinate integration by parts for `FourierAnnulus.Stmt` and
`PoissonOrderTwo.Stmt` at L2578 and L3136.
-/

public section

namespace SigmaModel.Bg.PoissonBounds

open Filter MeasureTheory Set
open scoped Pointwise Topology

abbrev Momentum := Fin 2 → ℝ

def cube (r : ℝ) : Set Momentum :=
  Icc (fun _ => -r) (fun _ => r)

theorem mem_cube {p : Momentum} {r : ℝ} : p ∈ cube r ↔ ∀ i, |p i| ≤ r := by
  simp only [cube, mem_Icc, Pi.le_def, abs_le]
  exact forall_and.symm

theorem norm_le_of_mem_cube {p : Momentum} {r : ℝ} (hr : 0 ≤ r)
    (hp : p ∈ cube r) : ‖p‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 (mem_cube.mp hp)

theorem mem_cube_of_norm_le {p : Momentum} {r : ℝ} (hp : ‖p‖ ≤ r) : p ∈ cube r :=
  mem_cube.mpr fun i => (norm_le_pi_norm p i).trans hp

theorem isCompact_cube (r : ℝ) : IsCompact (cube r) := isCompact_Icc

theorem volume_cube {r : ℝ} (hr : 0 ≤ r) :
    volume.real (cube r) = (2 * r) ^ 2 := by
  rw [measureReal_def, cube, Real.volume_Icc_pi_toReal (fun _ => by linarith)]
  simp only [show r - -r = 2 * r by ring, Fin.prod_univ_two, pow_two]

@[expose] def FacePeriodic (f : Momentum → ℂ) : Prop :=
  ∀ i p, p ∈ cube Real.pi → p i = -Real.pi →
    (fun q => f (q + Pi.single i (2 * Real.pi))) =ᶠ[𝓝 p] f

theorem facePeriodic_of_update {f : Momentum → ℂ}
    (hf : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) : FacePeriodic f := by
  intro i p _ _
  apply Eventually.of_forall
  intro q
  convert hf i q using 2
  ext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

private noncomputable def phaseLinear (z : Lattice) : Momentum →L[ℝ] ℝ :=
  ∑ i, (z i : ℝ) • ContinuousLinearMap.proj (R := ℝ) i

private noncomputable def phase (z : Lattice) (p : Momentum) : ℂ :=
  Complex.exp (-(phaseLinear z p : ℂ) * Complex.I)

private theorem phaseLinear_apply (z : Lattice) (p : Momentum) :
    phaseLinear z p = ∑ i, (z i : ℝ) * p i := by
  simp [phaseLinear, smul_eq_mul]

private theorem phaseLinear_single (z : Lattice) (i : Fin 2) (r : ℝ) :
    phaseLinear z (Pi.single i r) = (z i : ℝ) * r := by
  rw [phaseLinear_apply]
  classical
  simp [Pi.single_apply, mul_ite]

private theorem phase_eq_wave (z : Lattice) (p : Momentum) :
    phase z p = latticeWave (fun i => -(p i : ℂ)) z := by
  rw [phase, phaseLinear_apply, latticeWave]
  congr 1
  push_cast
  simp only [Fin.sum_univ_two]
  ring

private theorem phase_norm (z : Lattice) (p : Momentum) : ‖phase z p‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_shift (z : Lattice) (i : Fin 2) (p : Momentum) :
    phase z (p + Pi.single i (2 * Real.pi)) = phase z p := by
  rw [phase, map_add, phaseLinear_single]
  push_cast
  rw [show -((phaseLinear z p : ℂ) + (z i : ℂ) * (2 * Real.pi)) * Complex.I =
    -(phaseLinear z p : ℂ) * Complex.I + ((-z i : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

private noncomputable def phaseDerivative (z : Lattice) (p : Momentum) : Momentum →L[ℝ] ℂ :=
  (phase z p * (-Complex.I)) • (Complex.ofRealCLM.comp (phaseLinear z))

private theorem phase_hasFDerivAt (z : Lattice) (p : Momentum) :
    HasFDerivAt (phase z) (phaseDerivative z p) p := by
  have h := (Complex.ofRealCLM.comp (phaseLinear z)).hasFDerivAt (x := p)
  have h' := (h.neg.mul_const Complex.I).cexp
  have he : phaseDerivative z p =
      phase z p • (Complex.I • -(Complex.ofRealCLM.comp (phaseLinear z))) := by
    ext v
    simp [phaseDerivative, smul_eq_mul]
    ring
  rw [he]
  exact h'

private theorem phaseDerivative_single (z : Lattice) (i : Fin 2) (p : Momentum) :
    phaseDerivative z p (Pi.single i 1) = -(z i : ℂ) * Complex.I * phase z p := by
  simp [phaseDerivative, phaseLinear_single]
  ring

noncomputable def rawCoeff (f : Momentum → ℂ) (z : Lattice) : ℂ :=
  ∫ p in cube Real.pi, f p * phase z p

theorem planeCoeff_eq_raw (f : Momentum → ℂ) (z : Lattice) :
    planeCoeff f z = ((2 * Real.pi) ^ 2)⁻¹ • rawCoeff f z := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs : (2 * Real.pi) • unitMomentumCube = cube Real.pi := by
    ext p
    rw [mem_smul_set_iff_inv_smul_mem₀ hπ.ne', mem_cube, unitMomentumCube, mem_Icc]
    simp only [Pi.le_def, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, abs_le,
      le_div_iff₀ hπ, div_le_iff₀ hπ]
    simp only [show (-1 / 2 : ℝ) * (2 * Real.pi) = -Real.pi by ring,
      show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring, forall_and]
  unfold planeCoeff
  simp only [← phase_eq_wave]
  change (∫ u in unitMomentumCube, (fun p => f p * phase z p) ((2 * Real.pi) • u)) = _
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure Momentum)
    (fun p => f p * phase z p) unitMomentumCube hπ
  rw [hs] at h
  simpa only [Module.finrank_pi, Fintype.card_fin, rawCoeff] using h

theorem rawCoeff_norm_le (f : Momentum → ℂ) (z : Lattice) :
    ‖rawCoeff f z‖ ≤ ∫ p in cube Real.pi, ‖f p‖ := by
  unfold rawCoeff
  simpa only [norm_mul, phase_norm, mul_one] using
    norm_integral_le_integral_norm (μ := volume.restrict (cube Real.pi)) (fun p => f p * phase z p)

theorem rawCoeff_add {f g : Momentum → ℂ} (hf : ContinuousOn f (cube Real.pi))
    (hg : ContinuousOn g (cube Real.pi)) (z : Lattice) :
    rawCoeff (fun p => f p + g p) z = rawCoeff f z + rawCoeff g z := by
  have hp : Continuous (phase z) := continuous_iff_continuousAt.mpr fun p =>
    (phase_hasFDerivAt z p).continuousAt
  simp only [rawCoeff, add_mul]
  exact integral_add ((hf.mul hp.continuousOn).integrableOn_compact (isCompact_cube _))
    ((hg.mul hp.continuousOn).integrableOn_compact (isCompact_cube _))


private noncomputable def coordinateDerivative (f : Momentum → ℂ) (i : Fin 2)
    (j : ℕ) (p : Momentum) : ℂ :=
  iteratedFDeriv ℝ j f p (fun _ => Pi.single i 1)

private theorem coordinateDerivative_norm (f : Momentum → ℂ) (i : Fin 2)
    (j : ℕ) (p : Momentum) : ‖coordinateDerivative f i j p‖ ≤ ‖iteratedFDeriv ℝ j f p‖ := by
  have he : ‖(Pi.single i (1 : ℝ) : Momentum)‖ = 1 := by rw [Pi.norm_single, norm_one]
  simpa only [coordinateDerivative, he, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ j f p).le_opNorm (fun _ => Pi.single i 1)

private theorem coordinateDerivative_continuousOn {N j : ℕ} {f : Momentum → ℂ}
    (hf : ∀ p ∈ cube Real.pi, ContDiffAt ℝ N f p) (hj : j ≤ N) (i : Fin 2) :
    ContinuousOn (coordinateDerivative f i j) (cube Real.pi) := by
  intro p hp
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Momentum) ℂ
    (fun _ => Pi.single i 1)).continuous.continuousAt.comp
    ((hf p hp).continuousAt_iteratedFDeriv (by exact_mod_cast hj))).continuousWithinAt

private noncomputable def coordinateFDeriv (f : Momentum → ℂ) (i : Fin 2)
    (j : ℕ) (p : Momentum) : Momentum →L[ℝ] ℂ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Momentum) ℂ
    (fun _ => Pi.single i 1)).comp (fderiv ℝ (iteratedFDeriv ℝ j f) p)

private theorem coordinateFDeriv_hasFDerivAt {N j : ℕ} {f : Momentum → ℂ} {p : Momentum}
    (hf : ContDiffAt ℝ N f p) (hj : j < N) (i : Fin 2) :
    HasFDerivAt (coordinateDerivative f i j) (coordinateFDeriv f i j p) p :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Momentum) ℂ
    (fun _ => Pi.single i 1)).hasFDerivAt.comp p
    (hf.differentiableAt_iteratedFDeriv (by exact_mod_cast hj)).hasFDerivAt

private theorem coordinateFDeriv_single (f : Momentum → ℂ) (i : Fin 2)
    (j : ℕ) (p : Momentum) :
    coordinateFDeriv f i j p (Pi.single i 1) = coordinateDerivative f i (j + 1) p := by
  rw [coordinateDerivative, iteratedFDeriv_succ_apply_left]
  rfl

private theorem coordinateDerivative_shift {f : Momentum → ℂ} (hf : FacePeriodic f)
    (i l : Fin 2) (j : ℕ) {p : Momentum} (hp : p ∈ cube Real.pi)
    (hi : p l = -Real.pi) :
    coordinateDerivative f i j (p + Pi.single l (2 * Real.pi)) =
      coordinateDerivative f i j p := by
  have he := ((hf l p hp hi).iteratedFDeriv ℝ j).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right] at he
  exact congrArg (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin j => Momentum) ℂ =>
    m (fun _ => Pi.single i 1)) he

private theorem integral_coordinate_zero (i : Fin 2) {g : Momentum → ℂ}
    (g' : Momentum → Momentum →L[ℝ] ℂ)
    (hc : ContinuousOn g (cube Real.pi))
    (hd : ∀ p ∈ cube Real.pi, HasFDerivAt g (g' p) p)
    (hi : IntegrableOn (fun p => g' p (Pi.single i 1)) (cube Real.pi))
    (hs : ∀ p ∈ cube Real.pi, p i = -Real.pi →
      g (p + Pi.single i (2 * Real.pi)) = g p) :
    (∫ p in cube Real.pi, g' p (Pi.single i 1)) = 0 := by
  classical
  let F (j : Fin 2) := if j = i then g else fun _ => 0
  let D (j : Fin 2) := if j = i then g' else fun _ => 0
  have hcF (j : Fin 2) : ContinuousOn (F j) (cube Real.pi) := by
    by_cases hj : j = i
    · simpa [F, hj] using hc
    · simp [F, hj, continuousOn_const]
  have hdF (p : Momentum) (hp : p ∈ cube Real.pi) (j : Fin 2) :
      HasFDerivAt (F j) (D j p) p := by
    by_cases hj : j = i
    · simpa [F, D, hj] using hd p hp
    · simpa [F, D, hj] using (hasFDerivAt_const (c := (0 : ℂ)) (x := p))
  have hterm (p : Momentum) : (∑ j : Fin 2, D j p (Pi.single j 1)) =
      g' p (Pi.single i 1) := by
    have ha (j : Fin 2) : D j p (Pi.single j 1) =
        if j = i then g' p (Pi.single i 1) else 0 := by
      by_cases hj : j = i <;> simp [D, hj]
    simp [ha]
  obtain h := integral_divergence_of_hasFDerivAt_off_countable'
    (fun _ : Fin 2 => -Real.pi) (fun _ => Real.pi) (fun _ => by linarith [Real.pi_pos])
    F D ∅ countable_empty hcF
    (fun p hp => hdF p (mem_cube.mpr fun j => by
      have hj := mem_pi.mp hp.1 j (mem_univ j)
      exact abs_le.mpr ⟨hj.1.le, hj.2.le⟩))
    (by simpa only [hterm, cube] using hi)
  simp_rw [hterm] at h
  unfold cube
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i
  · subst j
    simp only [F, ite_eq_left rfl]
    apply sub_eq_zero.mpr
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    have hb : i.insertNth (-Real.pi) x ∈ cube Real.pi := by
      exact Fin.insertNth_mem_Icc.mpr ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, hx⟩
    have he : (i.insertNth Real.pi x : Momentum) =
        i.insertNth (-Real.pi) x + Pi.single i (2 * Real.pi) := by
      ext k
      by_cases hk : k = i
      · subst k
        simp only [Fin.insertNth_apply_same, Pi.add_apply, Pi.single_eq_same]
        ring
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [Fin.succAbove_ne]
    rw [he]
    exact hs _ hb (Fin.insertNth_apply_same ..)
  · simp [F, hj]

private theorem rawCoeff_coordinate_succ {N j : ℕ} {f : Momentum → ℂ}
    (hf : ∀ p ∈ cube Real.pi, ContDiffAt ℝ N f p) (hp : FacePeriodic f)
    (hj : j < N) (z : Lattice) (i : Fin 2) :
    rawCoeff (coordinateDerivative f i (j + 1)) z =
      ((z i : ℂ) * Complex.I) * rawCoeff (coordinateDerivative f i j) z := by
  let g (p : Momentum) := coordinateDerivative f i j p * phase z p
  let D (p : Momentum) :=
    coordinateDerivative f i j p • phaseDerivative z p +
      phase z p • coordinateFDeriv f i j p
  have hD (p : Momentum) : D p (Pi.single i 1) =
      coordinateDerivative f i (j + 1) p * phase z p -
        ((z i : ℂ) * Complex.I) * (coordinateDerivative f i j p * phase z p) := by
    simp only [D, add_apply, smul_apply,
      smul_eq_mul, coordinateFDeriv_single, phaseDerivative_single]
    ring
  have hphase : Continuous (phase z) := continuous_iff_continuousAt.mpr fun p =>
    (phase_hasFDerivAt z p).continuousAt
  have hg : ContinuousOn g (cube Real.pi) :=
    (coordinateDerivative_continuousOn hf hj.le i).mul hphase.continuousOn
  have hg' : ContinuousOn (fun p => coordinateDerivative f i (j + 1) p * phase z p)
      (cube Real.pi) :=
    (coordinateDerivative_continuousOn hf hj i).mul hphase.continuousOn
  have hconst : ContinuousOn
      (fun p => ((z i : ℂ) * Complex.I) * g p) (cube Real.pi) :=
    continuousOn_const.mul hg
  have hcont : ContinuousOn (fun p => D p (Pi.single i 1)) (cube Real.pi) := by
    simp only [hD]
    exact hg'.sub hconst
  have hzero := integral_coordinate_zero i D hg
    (fun p hp => (coordinateFDeriv_hasFDerivAt (hf p hp) hj i).mul (phase_hasFDerivAt z p))
    (hcont.integrableOn_compact (isCompact_cube _))
    (fun p hmem hi => by
      dsimp only [g]
      rw [coordinateDerivative_shift hp i i j hmem hi, phase_shift])
  simp_rw [hD] at hzero
  rw [integral_sub (hg'.integrableOn_compact (isCompact_cube _))
    (hconst.integrableOn_compact (isCompact_cube _)), integral_const_mul] at hzero
  exact sub_eq_zero.mp hzero

theorem rawCoeff_moment_bound {N : ℕ} {f : Momentum → ℂ}
    (hf : ∀ p ∈ cube Real.pi, ContDiffAt ℝ N f p) (hp : FacePeriodic f)
    (z : Lattice) (i : Fin 2) :
    |(z i : ℝ)| ^ N * ‖rawCoeff f z‖ ≤
      ∫ p in cube Real.pi, ‖iteratedFDeriv ℝ N f p‖ := by
  have he (j : ℕ) (hj : j ≤ N) :
      rawCoeff (coordinateDerivative f i j) z = ((z i : ℂ) * Complex.I) ^ j * rawCoeff f z := by
    induction j with
    | zero =>
      have heq : coordinateDerivative f i 0 = f := by
        funext x
        exact iteratedFDeriv_zero_apply _
      rw [heq, pow_zero, one_mul]
    | succ j ih =>
      rw [rawCoeff_coordinate_succ hf hp hj, ih (Nat.le_of_succ_le hj), pow_succ']
      exact (mul_assoc _ _ _).symm
  have hm := congrArg norm (he N le_rfl)
  simp only [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_I, mul_one] at hm
  rw [← hm]
  refine (rawCoeff_norm_le _ _).trans ?_
  have hcd := coordinateDerivative_continuousOn hf (j := N) le_rfl i
  have hc : ContinuousOn (iteratedFDeriv ℝ N f) (cube Real.pi) := fun p hp =>
    ((hf p hp).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  exact integral_mono_ae (hcd.norm.integrableOn_compact (isCompact_cube _))
    (hc.norm.integrableOn_compact (isCompact_cube _))
    (Eventually.of_forall (coordinateDerivative_norm f i N))

end SigmaModel.Bg.PoissonBounds
