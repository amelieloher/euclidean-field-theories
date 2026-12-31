module

public import Phi44.Proofs.S12.Exist.Wave
public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Exist.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Translation covariance of the unnormalized wave resolvent; see paper line 4105. -/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs.S12Exist

variable {L : ℕ} [NeZero L]

private abbrev permutation {ι : Type*} (e : Equiv.Perm ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) e

private theorem permutation_apply {ι : Type*} (e : Equiv.Perm ι) (φ : ι → ℝ) (i : ι) :
    permutation e φ i = φ (e.symm i) := by
  simpa only [e.apply_symm_apply] using MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) φ (e.symm i)

private theorem partialAt_permutation_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι)
    (ψ : (ι → ℝ) → ℝ) (hd : Differentiable ℝ ψ) (x : ι) (φ : ι → ℝ) :
    partialAt (ψ ∘ (permutation e).symm) (e x) (permutation e φ) = partialAt ψ x φ := by
  let E := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e
  have he : ⇑E = permutation e := rfl
  have hes : ⇑E.symm = (permutation e).symm := rfl
  rw [← he, ← hes]
  unfold partialAt
  have h := (hd (E.symm (E φ))).hasFDerivAt.comp (E φ) E.symm.hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, E.symm_apply_apply]
  congr 1
  ext i
  change Pi.single (M := fun _ : ι => ℝ) (e x) 1 (e i) = Pi.single (M := fun _ : ι => ℝ) x 1 i
  simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]

/-- Pullback under a coordinate permutation preserving the underlying measure. -/
private theorem isWeakGrad_comp_permutation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) {μ : Measure (ι → ℝ)}
    (hμ : MeasurePreserving (fun (φ : ι → ℝ) i => φ (e.symm i)) μ μ)
    {F : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} (h : IsWeakGrad μ F G) :
    IsWeakGrad μ (fun φ => F (fun i => φ (e.symm i)))
      (fun φ i => G (fun j => φ (e.symm j)) (e i)) := by
  let E := permutation e
  let EL := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e
  have hv : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ _
  refine ⟨h.1.comp_measurePreserving hμ, fun i => (h.2.1 (e i)).comp_measurePreserving hμ, ?_⟩
  intro ψ hs hc i
  let ψ' := ψ ∘ E.symm
  have hs' : ContDiff ℝ ∞ ψ' := hs.comp EL.symm.contDiff
  have hc' : HasCompactSupport ψ' := hc.comp_homeomorph EL.symm.toHomeomorph
  obtain ⟨hF, hG, he⟩ := h.2.2 ψ' hs' hc' (e i)
  have heF : (fun φ => F φ * ((partialAt ψ' (e i) φ : ℝ) : ℂ)) ∘ E =
      fun φ => F (E φ) * ((partialAt ψ i φ : ℝ) : ℂ) := by
    funext φ
    rw [Function.comp_apply, partialAt_permutation_symm e ψ (hs.differentiable (by simp))]
  have heG : (fun φ => G φ (e i) * (ψ' φ : ℂ)) ∘ E =
      fun φ => G (E φ) (e i) * (ψ φ : ℂ) := by
    funext φ
    simp only [Function.comp_apply, ψ', MeasurableEquiv.symm_apply_apply]
  simp only [← permutation_apply e]
  change Integrable _ volume ∧ Integrable _ volume ∧
    ∫ φ, F (E φ) * ((partialAt ψ i φ : ℝ) : ℂ) =
      -∫ φ, G (E φ) (e i) * (ψ φ : ℂ)
  rw [← heF, ← heG]
  refine ⟨(hv.integrable_comp_emb E.measurableEmbedding).mpr hF,
    (hv.integrable_comp_emb E.measurableEmbedding).mpr hG, ?_⟩
  calc
    _ = ∫ φ, F φ * ((partialAt ψ' (e i) φ : ℝ) : ℂ) ∂volume :=
      hv.integral_comp E.measurableEmbedding _
    _ = -∫ φ, G φ (e i) * (ψ' φ : ℂ) ∂volume := he
    _ = _ := congrArg Neg.neg (hv.integral_comp E.measurableEmbedding _).symm

private theorem energy_shift (mass g : ℝ) (y : TorusSite L) (φ : TorusField L) :
    gibbsEnergy L mass g (fun x => φ (x + y)) = gibbsEnergy L mass g φ := by
  simp only [gibbsEnergy, torusGrad]
  simpa only [add_right_comm] using
    Fintype.sum_equiv (Equiv.addRight y) _ (fun x =>
      1 / 2 * ∑ k, (φ (x + unitSite k) - φ x) ^ 2 + mass / 2 * φ x ^ 2 + g / 4 * φ x ^ 4)
      (fun x => by dsimp)

/-- Field translation preserves the torus Gibbs measure. -/
private theorem measurePreserving_torusGibbs_shift (mass g : ℝ) (y : TorusSite L) :
    MeasurePreserving (fun (φ : TorusField L) x => φ (x + y))
      (torusGibbs L mass g) (torusGibbs L mass g) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite L => ℝ) (Equiv.addRight y).symm
  have he (φ : TorusField L) : e φ = fun x => φ (x + y) := by
    ext x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  rw [← funext he]
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  refine ⟨e.measurable, Measure.ext_of_lintegral _ fun F _ => ?_⟩
  rw [e.measurableEmbedding.lintegral_map]
  simp only [torusGibbs, lintegral_tilted]
  simpa only [he, energy_shift] using
    hpres.lintegral_comp_emb e.measurableEmbedding
      (fun φ => ENNReal.ofReal (Real.exp (-gibbsEnergy L mass g φ) /
        ∫ ψ, Real.exp (-gibbsEnergy L mass g ψ)) * F φ)

private abbrev fieldShift (a : TorusSite L) (φ : TorusField L) : TorusField L := fun x => φ (x + a)

private abbrev shiftGrad (a : TorusSite L) (v : TorusField L → TorusSite L → ℂ)
    (φ : TorusField L) (x : TorusSite L) : ℂ := v (fieldShift a φ) (x - a)

private theorem weakGrad_shift (mass g : ℝ) (a : TorusSite L)
    {f : TorusField L → ℂ} {v : TorusField L → TorusSite L → ℂ}
    (h : IsWeakGrad (torusGibbs L mass g) f v) :
    IsWeakGrad (torusGibbs L mass g) (f ∘ fieldShift a) (shiftGrad a v) := by
  let e := (Equiv.addRight a).symm
  have hh := isWeakGrad_comp_permutation e (measurePreserving_torusGibbs_shift mass g a) h
  have he : (fun φ i => v (fun j => φ (e.symm j)) (e i)) = shiftGrad a v := by
    funext φ i
    change v (fun j => φ (j + a)) ((Equiv.addRight a).symm i) =
      v (fun j => φ (j + a)) (i - a)
    simp [sub_eq_add_neg]
  rwa [he] at hh

omit [NeZero L] in
private theorem shift_inverse (a : TorusSite L) (φ : TorusField L) :
    fieldShift a (fieldShift (-a) φ) = φ := by
  funext x
  simp [fieldShift]

private theorem integral_shift (mass g : ℝ) (a : TorusSite L) (f : TorusField L → ℂ) :
    (∫ φ, f (fieldShift a φ) ∂torusGibbs L mass g) = ∫ φ, f φ ∂torusGibbs L mass g := by
  let e := permutation (Equiv.addRight a).symm
  have he : ⇑e = fieldShift a := by
    funext φ i
    rw [permutation_apply]
    rfl
  have hp : MeasurePreserving e (torusGibbs L mass g) (torusGibbs L mass g) := by
    rw [he]
    exact measurePreserving_torusGibbs_shift mass g a
  simpa only [he, Function.comp_apply] using hp.integral_comp e.measurableEmbedding f


private theorem shift_pairing (mass g : ℝ) (a : TorusSite L) (f z : TorusField L → ℂ) :
    l2Inner (torusGibbs L mass g) f (z ∘ fieldShift a) =
      l2Inner (torusGibbs L mass g) (f ∘ fieldShift (-a)) z := by
  unfold l2Inner
  rw [← integral_shift mass g (-a) (fun φ => conj (f φ) * (z ∘ fieldShift a) φ)]
  simp only [Function.comp_apply, shift_inverse]

private theorem shift_gradient_pairing (mass g : ℝ) (a : TorusSite L)
    (v w : TorusField L → TorusSite L → ℂ) :
    l2InnerField (torusGibbs L mass g) v (shiftGrad a w) =
      l2InnerField (torusGibbs L mass g) (shiftGrad (-a) v) w := by
  unfold l2InnerField
  rw [← integral_shift mass g (-a) (fun φ => ∑ x, conj (v φ x) * shiftGrad a w φ x)]
  apply integral_congr_ae
  refine ae_of_all _ fun φ => ?_
  simp only [shiftGrad, shift_inverse, sub_neg_eq_add]
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun x => by
    simp [sub_add_cancel])

theorem weakGrad_const_mul {μ : Measure (TorusField L)}
    {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ} (h : IsWeakGrad μ Z G) (c : ℂ) :
    IsWeakGrad μ (fun φ => c * Z φ) (fun φ x => c * G φ x) := by
  refine ⟨h.1.const_mul _, fun x => (h.2.1 x).const_mul _, ?_⟩
  intro ψ hψ hSupport x
  obtain ⟨hZ, hG, he⟩ := h.2.2 ψ hψ hSupport x
  simp only [mul_assoc, integral_const_mul, he, mul_neg]
  exact ⟨hZ.const_mul _, hG.const_mul _, trivial⟩

omit [NeZero L] in
theorem pairing_const_mul {μ : Measure (TorusField L)}
    (f z : TorusField L → ℂ) (c : ℂ) :
    l2Inner μ f (fun φ => c * z φ) = c * l2Inner μ f z := by
  unfold l2Inner
  simp only [mul_left_comm (conj (f _)), integral_const_mul]

theorem gradient_pairing_const_mul {μ : Measure (TorusField L)}
    (v w : TorusField L → TorusSite L → ℂ) (c : ℂ) :
    l2InnerField μ v (fun φ x => c * w φ x) = c * l2InnerField μ v w := by
  unfold l2InnerField
  simp only [mul_left_comm (conj (v _ _)), ← Finset.mul_sum, integral_const_mul]


omit [NeZero L] in
theorem meanField_const_mul {μ : Measure (TorusField L)}
    (G : TorusField L → TorusSite L → ℂ) (c : ℂ) :
    meanField μ (fun φ i => c * G φ i) = fun i => c * meanField μ G i := by
  funext i
  exact integral_const_mul c _

omit [NeZero L] in
theorem meanField_congr {μ : Measure (TorusField L)} {G K : TorusField L → TorusSite L → ℂ}
    (h : ∀ i, (fun φ => G φ i) =ᵐ[μ] fun φ => K φ i) : meanField μ G = meanField μ K :=
  funext fun i => integral_congr_ae (h i)

theorem meanField_wave_resolvent (mass g : ℝ) (k : TorusSite L)
    {s : ℝ} {U : TorusField L → ℂ} {V : TorusField L → TorusSite L → ℂ}
    (hU : IsFormResolvent (torusGibbs L mass g) Set.univ s (wave k) U V)
    (hu : ∀ f G, IsFormResolvent (torusGibbs L mass g) Set.univ s (wave k) f G →
      U =ᵐ[torusGibbs L mass g] f ∧
        ∀ i, (fun φ => V φ i) =ᵐ[torusGibbs L mass g] fun φ => G φ i) :
    ∃ b : ℂ, meanField (torusGibbs L mass g) V = fun i => b * waveCoeff k i := by
  let μ := torusGibbs L mass g
  let b := meanField μ V 0 / waveCoeff k 0
  refine ⟨b, funext fun a => ?_⟩
  let χ := Complex.exp (wavePhase k a * Complex.I)
  let U' (φ : TorusField L) := χ * U (fieldShift a φ)
  let V' (φ : TorusField L) (i : TorusSite L) := χ * shiftGrad a V φ i
  have hU' : IsFormResolvent μ Set.univ s (wave k) U' V' := by
    refine ⟨hU.1, Set.mem_univ _, weakGrad_const_mul (weakGrad_shift mass g a hU.2.2.1) χ,
      fun f G _ hf => ?_⟩
    have hh := hU.2.2.2 (f ∘ fieldShift (-a)) (shiftGrad (-a) G) (Set.mem_univ _)
      (weakGrad_shift mass g (-a) hf)
    rw [← shift_pairing mass g a f U, ← shift_gradient_pairing mass g a G V,
      ← shift_pairing mass g a f (wave k)] at hh
    change l2InnerField μ G V' + (s : ℂ) * l2Inner μ f U' = l2Inner μ f (wave k)
    rw [gradient_pairing_const_mul, pairing_const_mul]
    have hw : wave k ∘ fieldShift a = fun φ => χ⁻¹ * wave k φ := by
      funext φ
      simpa only [Function.comp_apply, fieldShift, χ, Complex.exp_neg] using wave_translate k a φ
    rw [hw, pairing_const_mul] at hh
    have hχ : χ ≠ 0 := Complex.exp_ne_zero _
    calc
      _ = χ * (l2InnerField μ G (shiftGrad a V) +
          (s : ℂ) * l2Inner μ f (U ∘ fieldShift a)) := by
            simp only [Function.comp_def]
            ring
      _ = _ := by rw [hh, ← mul_assoc, mul_inv_cancel₀ hχ, one_mul]
  have he := congrFun (meanField_congr (hu U' V' hU').2) a
  change meanField μ V a = ∫ φ, χ * shiftGrad a V φ a ∂μ at he
  rw [integral_const_mul] at he
  simp only [shiftGrad, sub_self] at he
  have hi : (∫ φ, V (fieldShift a φ) 0 ∂μ) = meanField μ V 0 :=
    integral_shift mass g a (fun φ => V φ 0)
  rw [hi] at he
  have hca : waveCoeff k a = χ * waveCoeff k 0 := by
    simpa only [add_zero] using waveCoeff_add k a 0
  rw [he, hca]
  change χ * meanField μ V 0 = (meanField μ V 0 / waveCoeff k 0) * (χ * waveCoeff k 0)
  rw [mul_left_comm _ χ, div_mul_cancel₀ _ (waveCoeff_ne_zero k 0)]


private theorem score_shift_zero (mass g : ℝ) (a : TorusSite L) (φ : TorusField L) :
    sitePartial a (gibbsEnergy L mass g) (fieldShift (-a) φ) =
      sitePartial 0 (gibbsEnergy L mass g) φ := by
  let e := Equiv.addRight a
  let E := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : TorusSite L => ℝ) e
  have he : ⇑E = fieldShift (-a) := by
    funext φ i
    change permutation e φ i = _
    rw [permutation_apply]
    rfl
  have hv : E (Pi.single 0 1 : TorusField L) = Pi.single a 1 := by
    funext i
    change permutation e (Pi.single 0 1) i = _
    rw [permutation_apply]
    simp only [Pi.single_apply, ← e.apply_eq_iff_eq (y := 0), e.apply_symm_apply]
    simp [e]
  have hD := ((smoothEnergy mass g).differentiable (by simp) (E φ)).hasFDerivAt.comp φ E.hasFDerivAt
  have hE : gibbsEnergy L mass g ∘ E = gibbsEnergy L mass g := by
    rw [he]
    exact funext (energy_shift mass g (-a))
  rw [hE] at hD
  have hh := DFunLike.congr_fun hD.fderiv (Pi.single 0 1 : TorusField L)
  change fderiv ℝ (gibbsEnergy L mass g) φ (Pi.single 0 1) =
    fderiv ℝ (gibbsEnergy L mass g) (E φ) (E (Pi.single 0 1)) at hh
  rw [hv, he] at hh
  exact hh.symm

private theorem meanGradient_inSector (mass g : ℝ) (hg : 0 < g)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) (j : TorusSite L)
    {f : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (hf : IsWeakGrad (torusGibbs L mass g) f G) (hsector : InSector (torusGibbs L mass g) j f) :
    ∃ b : ℂ, meanField (torusGibbs L mass g) G = fun i => b * waveCoeff j i := by
  let μ := torusGibbs L mass g
  let S (i : TorusSite L) (φ : TorusField L) : ℂ := sitePartial i (gibbsEnergy L mass g) φ
  have hm (i : TorusSite L) : meanField μ G i = ∫ φ, S i φ * f φ ∂μ := by
    have hi := meanGradient_eq_score (smoothEnergy mass g) hd hf i (score_memLp mass g hg hd i)
    change meanField μ G i = l2Inner μ (S i) f at hi
    rw [hi]
    simp only [l2Inner, S, Complex.conj_ofReal]
  refine ⟨meanField μ G 0 / waveCoeff j 0, funext fun a => ?_⟩
  let χ := Complex.exp (wavePhase j a * Complex.I)
  have he : meanField μ G a = χ * meanField μ G 0 := by
    rw [hm a, hm 0, ← integral_const_mul]
    have hi := integral_shift mass g (-a) (fun φ => S a φ * f φ)
    rw [← hi]
    apply integral_congr_ae
    filter_upwards [hsector a] with φ hφ
    change S a (fieldShift (-a) φ) * f (fieldShift (-a) φ) = χ * (S 0 φ * f φ)
    have hscore : S a (fieldShift (-a) φ) = S 0 φ :=
      congrArg Complex.ofReal (score_shift_zero mass g a φ)
    change f (torusShiftField a φ) = χ * f φ at hφ
    have hshift : fieldShift (-a) φ = torusShiftField a φ := by
      funext i
      simp only [fieldShift, torusShiftField, sub_eq_add_neg]
    rw [hscore, hshift, hφ, mul_left_comm]
  have hca : waveCoeff j a = χ * waveCoeff j 0 := by
    simpa only [add_zero] using waveCoeff_add j a 0
  rw [he, hca, mul_left_comm _ χ, div_mul_cancel₀ _ (waveCoeff_ne_zero j 0)]

private theorem minus_generator_wave (H : TorusField L → ℝ) (j : TorusSite L) (φ : TorusField L) :
    -generator H (wave j) φ = ∑ i, (sitePartial i H φ : ℂ) * waveCoeff j i := by
  have hp (i : TorusSite L) : partialAt (wave j) i = fun _ => waveCoeff j i :=
    funext (wavePartial j i)
  simp only [generator, hp]
  simp only [partialAt, fderiv_const_apply, zero_apply, zero_sub, Finset.sum_neg_distrib, neg_neg]

/-- The wave force of line 4105 belongs to (L²). Its pairing gives the
mean-gradient multiplier for sector functions orthogonal to the spins. -/
theorem wave_force_meanGradient (mass g : ℝ) (hg : 0 < g)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) (j : TorusSite L)
    (hX : MemLp (wave j) 2 (torusGibbs L mass g))
    {f : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (hf : IsWeakGrad (torusGibbs L mass g) f G) (hsector : InSector (torusGibbs L mass g) j f)
    (hperp : OrthogonalToSpins (torusGibbs L mass g) f) :
    let μ := torusGibbs L mass g
    let F (φ : TorusField L) := -generator (gibbsEnergy L mass g) (wave j) φ -
      ((sqNorm μ (wave j)).toReal⁻¹ : ℝ) * wave j φ
    MemLp F 2 μ ∧ meanField μ G = fun i => l2Inner μ F f * waveCoeff j i := by
  dsimp only
  let μ := torusGibbs L mass g
  let S (i : TorusSite L) (φ : TorusField L) : ℂ := sitePartial i (gibbsEnergy L mass g) φ
  let P (φ : TorusField L) := ∑ i, S i φ * waveCoeff j i
  let t : ℝ := (sqNorm μ (wave j)).toReal⁻¹
  have hS (i : TorusSite L) : MemLp (S i) 2 μ :=
    Complex.ofRealCLM.comp_memLp' (score_memLp mass g hg hd i)
  have hP : MemLp P 2 μ := memLp_finsetSum _ fun i _ => (hS i).mul_const _
  simp_rw [minus_generator_wave]
  change MemLp (fun φ => P φ - (t : ℂ) * wave j φ) 2 μ ∧
    meanField μ G = fun i => l2Inner μ (fun φ => P φ - (t : ℂ) * wave j φ) f * waveCoeff j i
  refine ⟨hP.sub (hX.const_mul _), ?_⟩
  obtain ⟨b, hb⟩ := meanGradient_inSector mass g hg hd j hf hsector
  have hX0 : l2Inner μ (wave j) f = 0 := by
    have hm (i : TorusSite L) : MemLp (fun φ : TorusField L => (φ i : ℂ)) 2 μ :=
      Complex.ofRealCLM.comp_memLp' (by simpa only [pow_one] using torusPower_memLp mass g hg hd i 1)
    unfold l2Inner wave
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
      exact Finset.sum_eq_zero fun i _ => by
        change conj (waveCoeff j i) * l2Inner μ (fun φ => (φ i : ℂ)) f = 0
        rw [hperp i, mul_zero]
    · exact fun i _ => (integrableL2Inner (hm i) hf.1).const_mul _
  have hPval : l2Inner μ P f = b := by
    unfold l2Inner P
    simp only [map_sum, map_mul, Finset.sum_mul]
    have hpoint (i : TorusSite L) (φ : TorusField L) :
        (conj (S i φ) * conj (waveCoeff j i)) * f φ =
          conj (waveCoeff j i) * (conj (S i φ) * f φ) := by ring
    simp_rw [hpoint]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
      have he (i : TorusSite L) : (∫ φ, conj (S i φ) * f φ ∂μ) = b * waveCoeff j i := by
        change l2Inner μ (S i) f = _
        have hi := meanGradient_eq_score (smoothEnergy mass g) hd hf i (score_memLp mass g hg hd i)
        change meanField μ G i = l2Inner μ (S i) f at hi
        rw [← hi, show meanField μ G = _ from hb]
      simp_rw [he, mul_left_comm _ b, ← Finset.mul_sum, waveGrad_sum, mul_one]
    · exact fun i _ => (integrableL2Inner (hS i) hf.1).const_mul _
  have hpair : l2Inner μ (fun φ => P φ - (t : ℂ) * wave j φ) f = b := by
    unfold l2Inner
    simp only [map_sub, map_mul, Complex.conj_ofReal, sub_mul, mul_assoc]
    rw [integral_sub (integrableL2Inner hP hf.1)
      ((integrableL2Inner hX hf.1).const_mul _), integral_const_mul]
    change l2Inner μ P f - (t : ℂ) * l2Inner μ (wave j) f = b
    rw [hPval, hX0, mul_zero, sub_zero]
  rw [hpair, hb]

end Phi44.Proofs.S12Exist
