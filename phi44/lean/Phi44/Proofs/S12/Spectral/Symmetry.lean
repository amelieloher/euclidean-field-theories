module

public import Phi44.Proofs.S12.Exist.Wave
public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.S12.Exist.GibbsData
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Exist.Symmetry
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Translation covariance and the spin projection of the response, paper lines 4103–4109. -/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs.S12Spectral

open S12Exist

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

/-- Translation covariance follows by uniqueness at the prescribed mean gradient. -/
theorem responseSector (hex : ResponseFamily.ExistsUnique.Stmt) (mass g : ℝ) (hg : 0 < g)
    (k : TorusSite L) {A Z G} (h : IsResponseFamily (torusGibbs L mass g) (wave k)
      (waveCoeff k) A Z G) {R : ℝ} (hR : 0 < R) :
    InSector (torusGibbs L mass g) k (Z R) := by
  intro a
  let μ := torusGibbs L mass g
  let χ := Complex.exp (wavePhase k a * Complex.I)
  have hc : χ ≠ 0 := Complex.exp_ne_zero _
  let Z' (r : ℝ) (φ : TorusField L) := χ * Z r (fieldShift a φ)
  let G' (r : ℝ) := fun φ x => χ * shiftGrad a (G r) φ x
  have hh : IsResponseFamily μ (wave k) (waveCoeff k) A Z' G' := by
    intro r hr
    obtain ⟨hpos, hG, hm, he⟩ := h r hr
    refine ⟨hpos, weakGrad_const_mul (weakGrad_shift mass g a hG) χ, ?_, ?_⟩
    · ext i
      change ∫ φ, χ * G r (fieldShift a φ) (i - a) ∂μ = _
      rw [integral_const_mul, integral_shift mass g a (fun φ => G r φ (i - a))]
      change χ * meanField μ (G r) (i - a) = _
      rw [hm]
      simpa only [add_comm a (i - a), sub_add_cancel] using (waveCoeff_add k a (i - a)).symm
    · intro f K hf
      have ht := he (f ∘ fieldShift (-a)) (shiftGrad (-a) K) (weakGrad_shift mass g (-a) hf)
      rw [← shift_pairing mass g a f (Z r), ← shift_gradient_pairing mass g a K (G r),
        ← shift_pairing mass g a f (wave k)] at ht
      have hw : wave k ∘ fieldShift a = fun φ => χ⁻¹ * wave k φ := by
        funext φ
        simpa only [Function.comp_apply, fieldShift, χ, Complex.exp_neg] using wave_translate k a φ
      rw [hw, pairing_const_mul] at ht
      dsimp only [Z', G']
      rw [gradient_pairing_const_mul, pairing_const_mul]
      change _ + ((r ^ 2)⁻¹ : ℝ) * (χ * _) = _
      calc
        _ = χ * (l2InnerField μ K (shiftGrad a (G r)) +
            ((r ^ 2)⁻¹ : ℝ) * l2Inner μ f (Z r ∘ fieldShift a)) := by
              simp only [Function.comp_def]
              ring
        _ = _ := by rw [ht, mul_left_comm χ, ← mul_assoc χ, mul_inv_cancel₀ hc, one_mul]
  have hae := ((hex L mass g hg k).2.2.2 A A Z Z' G G' h hh R hR).2.1
  have hm := measurePreserving_torusGibbs_shift mass g (-a)
  filter_upwards [hm.quasiMeasurePreserving.ae hae] with φ hφ
  change Z R (fieldShift (-a) φ) = χ * Z R (fieldShift a (fieldShift (-a) φ)) at hφ
  rw [shift_inverse] at hφ
  have he : fieldShift (-a) φ = torusShiftField a φ := by
    funext x
    change φ (x + -a) = φ (x - a)
    rw [sub_eq_add_neg]
  rw [← he]
  exact hφ

/-- Within a momentum sector, the pairings against spins are a single Fourier mode. -/
theorem sectorSpinPair (mass g : ℝ) (k : TorusSite L)
    {f : TorusField L → ℂ} (hf : InSector (torusGibbs L mass g) k f) (i : TorusSite L) :
    l2Inner (torusGibbs L mass g) (fun φ => (φ i : ℂ)) f =
      Complex.exp (wavePhase k i * Complex.I) *
        l2Inner (torusGibbs L mass g) (fun φ => (φ 0 : ℂ)) f := by
  unfold l2Inner
  rw [← integral_shift mass g (-i), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf i] with φ hφ
  change conj (φ (i + -i) : ℂ) * f (fieldShift (-i) φ) =
    Complex.exp (wavePhase k i * Complex.I) * (conj (φ 0 : ℂ) * f φ)
  have he : fieldShift (-i) φ = torusShiftField i φ := by
    funext x
    change φ (x + -i) = φ (x - i)
    rw [sub_eq_add_neg]
  rw [add_neg_cancel, he, hφ, mul_left_comm]

/-- Orthogonality to the wave implies orthogonality to every spin in its sector. -/
theorem sectorOrthogonalSpins (mass g : ℝ) (k : TorusSite L)
    {f : TorusField L → ℂ} (hf : MemLp f 2 (torusGibbs L mass g))
    (hspin : ∀ i, MemLp (fun φ : TorusField L => (φ i : ℂ)) 2 (torusGibbs L mass g))
    (hsector : InSector (torusGibbs L mass g) k f)
    (hperp : l2Inner (torusGibbs L mass g) (wave k) f = 0) :
    OrthogonalToSpins (torusGibbs L mass g) f := by
  let μ := torusGibbs L mass g
  let c := l2Inner μ (fun φ => (φ 0 : ℂ)) f
  have hc (i : TorusSite L) :
      l2Inner μ (fun φ => (φ i : ℂ)) f = (c / waveCoeff k 0) * waveCoeff k i := by
    rw [sectorSpinPair mass g k hsector, ← show c = _ from rfl]
    have hi := waveCoeff_add k i 0
    rw [add_zero] at hi
    rw [hi, ← mul_left_comm, div_mul_cancel₀ _ (waveCoeff_ne_zero k 0)]
  have he : l2Inner μ (wave k) f = c / waveCoeff k 0 := by
    unfold l2Inner wave
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
      change (∑ i, conj (waveCoeff k i) * l2Inner μ (fun φ => (φ i : ℂ)) f) = _
      simp_rw [hc, mul_left_comm _ (c / waveCoeff k 0), ← Finset.mul_sum, waveGrad_sum, mul_one]
    · exact fun i _ => (integrableL2Inner (hspin i) hf).const_mul _
  intro i
  rw [hc, ← he, hperp, zero_mul]

end Phi44.Proofs.S12Spectral
