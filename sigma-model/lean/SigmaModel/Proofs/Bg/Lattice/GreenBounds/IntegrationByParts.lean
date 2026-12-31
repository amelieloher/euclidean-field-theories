module

public import SigmaModel.Statements.Bg.Lattice.Poisson
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier integration by parts for the Green difference bounds

The estimate on an annulus at L2578 gains a factor of the inverse lattice
frequency for each integration by parts.
-/

public section

open Complex MeasureTheory Set

namespace SigmaModel.Bg.GreenBounds

private theorem iteratedDeriv_periodic {g : ℝ → ℂ} (hg : Function.Periodic g 1) (j : ℕ) :
    Function.Periodic (iteratedDeriv j g) 1 := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ j ih =>
    intro x
    rw [iteratedDeriv_succ, ← deriv_comp_add_const]
    exact congrFun (congrArg deriv (funext ih)) x

private theorem fourier_interval_iterated {g : ℝ → ℂ} {N : ℕ} (hg : ContDiff ℝ N g)
    (hp : Function.Periodic g 1) (m : ℤ) (hm : m ≠ 0) :
    fourierCoeffOn (show (-1 / 2 : ℝ) < 1 / 2 by norm_num) g m =
      (1 / (2 * (Real.pi : ℂ) * I * m)) ^ N *
        fourierCoeffOn (show (-1 / 2 : ℝ) < 1 / 2 by norm_num) (iteratedDeriv N g) m := by
  let a : ℝ := -1 / 2
  let b : ℝ := 1 / 2
  have hab : a < b := by norm_num [a, b]
  have hd : b - a = 1 := by norm_num [a, b]
  have hstep (j : ℕ) (hj : j < N) :
      fourierCoeffOn hab (iteratedDeriv j g) m =
        (1 / (2 * (Real.pi : ℂ) * I * m)) *
          fourierCoeffOn hab (iteratedDeriv (j + 1) g) m := by
    have hG : ContDiff ℝ 1 (iteratedDeriv j g) :=
      contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
        (hg.of_le (by exact_mod_cast (show j + 1 ≤ N by omega))) |>.2
    have hG' : Continuous (iteratedDeriv (j + 1) g) :=
      hg.continuous_iteratedDeriv (j + 1) (by exact_mod_cast (show j + 1 ≤ N by omega))
    have hp' : iteratedDeriv j g b = iteratedDeriv j g a := by
      convert iteratedDeriv_periodic hp j a using 2
      norm_num [a, b]
    have hh (x : ℝ) (_ : x ∈ Set.uIcc a b) :
        HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x := by
      rw [iteratedDeriv_succ]
      exact (hG.differentiable one_ne_zero x).hasDerivAt
    rw [fourierCoeffOn_of_hasDerivAt hab hm hh (hG'.intervalIntegrable a b), hp', sub_self]
    rw [hd]
    have hd' : (b : ℂ) - (a : ℂ) = 1 := by exact_mod_cast hd
    simp only [mul_zero, zero_sub, hd', one_mul]
    ring
  have hj (j : ℕ) (hj : j ≤ N) :
      fourierCoeffOn hab g m =
        (1 / (2 * (Real.pi : ℂ) * I * m)) ^ j *
          fourierCoeffOn hab (iteratedDeriv j g) m := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = _ ^ j * fourierCoeffOn hab (iteratedDeriv j g) m := ih (by omega)
        _ = _ := by rw [hstep j (by omega), pow_succ, ← mul_assoc]
  exact hj N le_rfl

private theorem integral_cube_prod (F : (Fin 2 → ℝ) → ℂ) :
    (∫ u in unitMomentumCube, F u) =
      ∫ p in (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)),
        F ![p.1, p.2] := by
  let J : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hpre : e ⁻¹' (J ×ˢ J) = unitMomentumCube := by
    ext u
    change (u 0 ∈ J ∧ u 1 ∈ J) ↔ _
    simp only [unitMomentumCube, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, J]
    tauto
  have hm : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hJ : MeasurableSet J := measurableSet_Icc
  have h := (hm.restrict_preimage (hJ.prod hJ)).integral_comp
    e.measurableEmbedding (F ∘ e.symm)
  have hsym (p : ℝ × ℝ) : e.symm p = ![p.1, p.2] := rfl
  simp only [hpre, Function.comp_apply, e.symm_apply_apply, hsym] at h
  exact h

private theorem integral_cube_iterated (F : (Fin 2 → ℝ) → ℂ) (hF : Continuous F) :
    let J : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
    ((∫ u in unitMomentumCube, F u) = ∫ y in J, ∫ x in J, F ![x, y]) ∧
      ((∫ u in unitMomentumCube, F u) = ∫ x in J, ∫ y in J, F ![x, y]) := by
  intro J
  let F' (p : ℝ × ℝ) := F ![p.1, p.2]
  have hFc : Continuous F' := by
    apply hF.comp
    exact continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
  have hFi : IntegrableOn F' (J ×ˢ J) :=
    hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hEq : (∫ u in unitMomentumCube, F u) =
      ∫ p, F' p ∂((volume : Measure ℝ).restrict J).prod (volume.restrict J) := by
    rw [integral_cube_prod, Measure.prod_restrict]
    rfl
  change Integrable F' (((volume : Measure ℝ).prod volume).restrict (J ×ˢ J)) at hFi
  rw [← Measure.prod_restrict] at hFi
  exact ⟨hEq.trans (integral_prod_symm F' hFi), hEq.trans (integral_prod F' hFi)⟩

private noncomputable def circlePhase (m : ℤ) (t : ℝ) : ℂ :=
  fourier (T := 1) (-m) (t : UnitAddCircle)

private theorem continuous_circlePhase (m : ℤ) : Continuous (circlePhase m) :=
  (map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' 1)

private theorem circlePhase_norm (m : ℤ) (t : ℝ) : ‖circlePhase m t‖ = 1 := by
  simp [circlePhase, fourier_apply, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem coeff_interval (g : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn (show (-1 / 2 : ℝ) < 1 / 2 by norm_num) g m =
      ∫ x in Icc (-1 / 2 : ℝ) (1 / 2), circlePhase m x * g x := by
  let a : ℝ := -1 / 2
  let b : ℝ := 1 / 2
  have hab : a < b := by norm_num [a, b]
  have hd : b - a = 1 := by norm_num [a, b]
  rw [fourierCoeffOn_eq_integral _ _ hab, hd]
  simp only [div_self one_ne_zero, one_smul, smul_eq_mul, circlePhase]
  rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]

private noncomputable def coordinateJet (j : ℕ) (i : Fin 2)
    (F : (Fin 2 → ℝ) → ℂ) (p : Fin 2 → ℝ) : ℂ :=
  iteratedFDeriv ℝ j F p (fun _ => Pi.single i 1)

private theorem iteratedDeriv_coordinate (j : ℕ) (i : Fin 2)
    (F : (Fin 2 → ℝ) → ℂ) (hF : ContDiff ℝ j F) (p : Fin 2 → ℝ) (t : ℝ) :
    iteratedDeriv j (fun x => F (Function.update p i x)) t =
      coordinateJet j i F (Function.update p i t) := by
  let a := Function.update p i 0
  let L : ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.single ℝ (fun _ => ℝ) i
  have hu (x : ℝ) : Function.update p i x = a + L x := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [a, L]
    · simp [a, L, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  have hF' : ContDiff ℝ j (fun x => F (a + x)) :=
    hF.comp (contDiff_const.add contDiff_id)
  simp_rw [hu, iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun x => F (a + L x)) = (fun x => F (a + x)) ∘ L from rfl,
    L.iteratedFDeriv_comp_right hF' t le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
    coordinateJet, L, ContinuousLinearMap.single_apply]

private noncomputable def normalizedCoeff (F : (Fin 2 → ℝ) → ℂ) (z : Lattice) : ℂ :=
  ∫ p in unitMomentumCube, circlePhase (z 0) (p 0) * circlePhase (z 1) (p 1) * F p

private theorem coeff_slices (F : (Fin 2 → ℝ) → ℂ) (hF : Continuous F) (z : Lattice) :
    let J : Set ℝ := Icc (-1 / 2 : ℝ) (1 / 2)
    let hab : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
    (normalizedCoeff F z =
      ∫ y in J, circlePhase (z 1) y * fourierCoeffOn hab (fun x => F ![x, y]) (z 0)) ∧
    (normalizedCoeff F z =
      ∫ x in J, circlePhase (z 0) x * fourierCoeffOn hab (fun y => F ![x, y]) (z 1)) := by
  intro J hab
  let G (p : Fin 2 → ℝ) := circlePhase (z 0) (p 0) * circlePhase (z 1) (p 1) * F p
  have hG : Continuous G :=
    (((continuous_circlePhase _).comp (continuous_apply _)).mul
      ((continuous_circlePhase _).comp (continuous_apply _))).mul hF
  have h := integral_cube_iterated G hG
  constructor
  · refine h.1.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    dsimp only
    rw [coeff_interval, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change circlePhase (z 0) x * circlePhase (z 1) y * F ![x, y] =
        circlePhase (z 1) y * (circlePhase (z 0) x * F ![x, y])
      ring
  · refine h.2.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    dsimp only
    rw [coeff_interval, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change circlePhase (z 0) x * circlePhase (z 1) y * F ![x, y] =
        circlePhase (z 0) x * (circlePhase (z 1) y * F ![x, y])
      exact mul_assoc _ _ _

private theorem coordinate_interval (N : ℕ) (F : (Fin 2 → ℝ) → ℂ)
    (hF : ContDiff ℝ N F)
    (hper : ∀ i p, F (Function.update p i (p i + 1)) = F p)
    (p : Fin 2 → ℝ) (i : Fin 2) (m : ℤ) (hm : m ≠ 0) :
    let hab : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
    fourierCoeffOn hab (fun x => F (Function.update p i x)) m =
      (1 / (2 * (Real.pi : ℂ) * I * m)) ^ N *
        fourierCoeffOn hab (fun x => coordinateJet N i F (Function.update p i x)) m := by
  intro hab
  let g (x : ℝ) := F (Function.update p i x)
  have hg : ContDiff ℝ N g := by
    apply hF.comp
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact contDiff_id
    · simpa only [Function.update_of_ne hj] using
        (contDiff_const : ContDiff ℝ N (fun _ : ℝ => p j))
  have hpg : Function.Periodic g 1 := by
    intro x
    simpa only [g, Function.update_self, Function.update_idem] using
      hper i (Function.update p i x)
  rw [fourier_interval_iterated hg hpg m hm]
  congr 2
  exact funext (iteratedDeriv_coordinate N i F hF p)

private theorem coord_continuous (N : ℕ) (F : (Fin 2 → ℝ) → ℂ)
    (hF : ContDiff ℝ N F) (i : Fin 2) : Continuous (coordinateJet N i F) := by
  unfold coordinateJet
  let v : Fin N → Fin 2 → ℝ := fun _ => Pi.single i 1
  exact (ContinuousMultilinearMap.apply ℝ _ ℂ v).continuous.comp
    (hF.continuous_iteratedFDeriv (by rfl))

private theorem normalizedCoeff_by_parts (N : ℕ) (F : (Fin 2 → ℝ) → ℂ)
    (hF : ContDiff ℝ N F)
    (hper : ∀ i p, F (Function.update p i (p i + 1)) = F p)
    (z : Lattice) (i : Fin 2) (hz : z i ≠ 0) :
    normalizedCoeff F z =
      (1 / (2 * (Real.pi : ℂ) * I * z i)) ^ N *
        normalizedCoeff (coordinateJet N i F) z := by
  fin_cases i
  · change z 0 ≠ 0 at hz
    change normalizedCoeff F z =
      (1 / (2 * (Real.pi : ℂ) * I * z 0)) ^ N * normalizedCoeff (coordinateJet N 0 F) z
    rw [(coeff_slices F hF.continuous z).1,
      (coeff_slices _ (coord_continuous N F hF 0) z).1, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only
    have hu (x : ℝ) : Function.update (![0, y] : Fin 2 → ℝ) 0 x = ![x, y] := by
      ext j
      fin_cases j <;> simp
    have h := coordinate_interval N F hF hper ![0, y] 0 (z 0) hz
    simp only [hu] at h
    rw [h, mul_left_comm]
  · change z 1 ≠ 0 at hz
    change normalizedCoeff F z =
      (1 / (2 * (Real.pi : ℂ) * I * z 1)) ^ N * normalizedCoeff (coordinateJet N 1 F) z
    rw [(coeff_slices F hF.continuous z).2,
      (coeff_slices _ (coord_continuous N F hF 1) z).2, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    have hu (y : ℝ) : Function.update (![x, 0] : Fin 2 → ℝ) 1 y = ![x, y] := by
      ext j
      fin_cases j <;> simp
    have h := coordinate_interval N F hF hper ![x, 0] 1 (z 1) hz
    simp only [hu] at h
    rw [h, mul_left_comm]

private theorem normalizedCoeff_eq_planeCoeff (f : (Fin 2 → ℝ) → ℂ) (z : Lattice) :
    normalizedCoeff (fun u => f (fun i => 2 * Real.pi * u i)) z = planeCoeff f z := by
  unfold normalizedCoeff planeCoeff
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  simp only [circlePhase, fourier_coe_apply, ofReal_one, div_one, Int.cast_neg,
    ← Complex.exp_add, latticeWave, Fin.sum_univ_two, ofReal_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private theorem coordinateJet_rescale (N : ℕ) (f : (Fin 2 → ℝ) → ℂ)
    (hf : ContDiff ℝ N f) (u : Fin 2 → ℝ) (i : Fin 2) :
    coordinateJet N i (fun v => f (fun j => 2 * Real.pi * v j)) u =
      (2 * Real.pi) ^ N • coordinateJet N i f (fun j => 2 * Real.pi * u j) := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (2 * Real.pi) • ContinuousLinearMap.id ℝ _
  change coordinateJet N i (f ∘ L) u = _
  unfold coordinateJet
  rw [L.iteratedFDeriv_comp_right hf u le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ N f (L u) (fun _ => (2 * Real.pi) • Pi.single i 1) = _
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

private theorem coordinateJet_norm_le (N : ℕ) (f : (Fin 2 → ℝ) → ℂ)
    (u : Fin 2 → ℝ) (i : Fin 2) :
    ‖coordinateJet N i f u‖ ≤ ‖iteratedFDeriv ℝ N f u‖ := by
  have he : ‖Pi.single (M := fun _ => ℝ) i 1‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  have h := (iteratedFDeriv ℝ N f u).le_opNorm (fun _ => Pi.single i 1)
  refine h.trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) he

private theorem normalizedCoeff_norm_le (F : (Fin 2 → ℝ) → ℂ) (z : Lattice) :
    ‖normalizedCoeff F z‖ ≤ ∫ u in unitMomentumCube, ‖F u‖ := by
  unfold normalizedCoeff
  simpa only [norm_mul, circlePhase_norm, one_mul] using
    norm_integral_le_integral_norm
      (μ := volume.restrict unitMomentumCube)
      (fun u => circlePhase (z 0) (u 0) * circlePhase (z 1) (u 1) * F u)

/-- A normalized Fourier coefficient is bounded by the integral of the symbol's norm. -/
theorem planeCoeff_norm_le (f : (Fin 2 → ℝ) → ℂ) (z : Lattice) :
    ‖planeCoeff f z‖ ≤ ∫ u in unitMomentumCube, ‖f (fun i => 2 * Real.pi * u i)‖ := by
  rw [← normalizedCoeff_eq_planeCoeff]
  exact normalizedCoeff_norm_le _ z

/-- The integration-by-parts estimate in one frequency coordinate. -/
theorem planeCoeff_mul_coord_pow_le (N : ℕ) (f : (Fin 2 → ℝ) → ℂ)
    (hf : ContDiff ℝ N f)
    (hper : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (z : Lattice) (i : Fin 2) (hz : z i ≠ 0) :
    |(z i : ℝ)| ^ N * ‖planeCoeff f z‖ ≤
      ∫ u in unitMomentumCube, ‖iteratedFDeriv ℝ N f (fun j => 2 * Real.pi * u j)‖ := by
  let F (u : Fin 2 → ℝ) := f (fun j => 2 * Real.pi * u j)
  have hF : ContDiff ℝ N F := hf.comp (contDiff_pi.mpr fun j =>
    contDiff_const.mul (contDiff_apply ℝ ℝ j))
  have hFp (i : Fin 2) (u : Fin 2 → ℝ) : F (Function.update u i (u i + 1)) = F u := by
    unfold F
    rw [show (fun j => 2 * Real.pi * Function.update u i (u i + 1) j) =
      Function.update (fun j => 2 * Real.pi * u j) i (2 * Real.pi * u i + 2 * Real.pi) by
      ext j
      by_cases hji : j = i
      · subst j
        simp [mul_add]
      · simp [Function.update_of_ne hji]]
    exact hper i _
  have hzR : (z i : ℝ) ≠ 0 := by exact_mod_cast hz
  have hcancel : ((|(z i : ℝ)|) ^ N) *
      ‖(1 / (2 * (Real.pi : ℂ) * I * z i)) ^ N‖ * (2 * Real.pi) ^ N = 1 := by
    simp only [norm_pow, norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one, norm_intCast]
    rw [← mul_pow, ← mul_pow]
    rw [show |(z i : ℝ)| * (1 / (2 * Real.pi * |(z i : ℝ)|)) * (2 * Real.pi) = 1 by
      field_simp [abs_ne_zero.mpr hzR, Real.pi_ne_zero], one_pow]
  have hJ : Continuous (coordinateJet N i f) := coord_continuous N f hf i
  have hD : Continuous (iteratedFDeriv ℝ N f) :=
    hf.continuous_iteratedFDeriv (by rfl)
  rw [← normalizedCoeff_eq_planeCoeff,
    normalizedCoeff_by_parts N F hF hFp z i hz, norm_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (normalizedCoeff_norm_le (coordinateJet N i F) z)
    (by positivity)).trans
  have hscale (u : Fin 2 → ℝ) : coordinateJet N i F u =
      (2 * Real.pi) ^ N • coordinateJet N i f (fun j => 2 * Real.pi * u j) :=
    coordinateJet_rescale N f hf u i
  simp_rw [hscale, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ 2 * Real.pi) N), integral_const_mul,
    ← mul_assoc, hcancel, one_mul]
  apply integral_mono
  · exact (hJ.norm.comp (continuous_pi fun _ => continuous_const.mul (continuous_apply _)))
      |>.continuousOn.integrableOn_compact isCompact_Icc
  · exact (hD.norm.comp (continuous_pi fun _ => continuous_const.mul (continuous_apply _)))
      |>.continuousOn.integrableOn_compact isCompact_Icc
  · intro u
    exact coordinateJet_norm_le N f _ i

end SigmaModel.Bg.GreenBounds
