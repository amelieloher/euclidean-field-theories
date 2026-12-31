module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.P1.OU.MomentumCharacter
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.P1.DynExist.TorusInvariance
import Phi44.Proofs.S8b.Exports.Wave

/-!
# Translation sector of the scalar response

The translated weak response, multiplied by the character of the wave,
solves the same normalized weak problem. Uniqueness gives the momentum
sector used for orthogonality in paper lines 4954–4958.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private abbrev ou_shift (a : TorusSite L) (φ : TorusField L) : TorusField L := fun x => φ (x + a)

private abbrev ou_shiftGrad (a : TorusSite L) (v : TorusField L → TorusSite L → ℂ)
    (φ : TorusField L) (x : TorusSite L) : ℂ := v (ou_shift a φ) (x - a)

private theorem ou_weakGrad_shift (mass g : ℝ) (a : TorusSite L)
    {f : TorusField L → ℂ} {v : TorusField L → TorusSite L → ℂ}
    (h : IsWeakGrad (torusGibbs L mass g) f v) :
    IsWeakGrad (torusGibbs L mass g) (f ∘ ou_shift a) (ou_shiftGrad a v) := by
  let e := (Equiv.addRight a).symm
  have hh := isWeakGrad_comp_fieldPerm e (measurePreserving_torusGibbs_shift mass g a) h
  have he : (fun φ i => v (fun j => φ (e.symm j)) (e i)) = ou_shiftGrad a v := by
    funext φ i
    change v (fun j => φ (j + a)) ((Equiv.addRight a).symm i) =
      v (fun j => φ (j + a)) (i - a)
    simp [sub_eq_add_neg]
  rwa [he] at hh

omit [NeZero L] in
private theorem ou_field_shift_inverse (a : TorusSite L) (φ : TorusField L) :
    ou_shift a (ou_shift (-a) φ) = φ := by
  funext x
  simp [ou_shift]

private theorem ou_integral_shift (mass g : ℝ) (a : TorusSite L) (f : TorusField L → ℂ) :
    (∫ φ, f (ou_shift a φ) ∂torusGibbs L mass g) = ∫ φ, f φ ∂torusGibbs L mass g := by
  let e := DynExist.torusShift L a
  have he : ⇑e = ou_shift a := by
    funext φ i
    exact DynExist.torusShift_apply L a φ i
  have hp : MeasurePreserving e (torusGibbs L mass g) (torusGibbs L mass g) := by
    rw [he]
    exact measurePreserving_torusGibbs_shift mass g a
  have hh := hp.integral_comp e.measurableEmbedding f
  change (∫ φ, f (e φ) ∂torusGibbs L mass g) = _ at hh
  rwa [he] at hh

private theorem ou_shift_pairing (mass g : ℝ) (a : TorusSite L) (f z : TorusField L → ℂ) :
    l2Inner (torusGibbs L mass g) f (z ∘ ou_shift a) =
      l2Inner (torusGibbs L mass g) (f ∘ ou_shift (-a)) z := by
  unfold l2Inner
  rw [← ou_integral_shift mass g (-a) (fun φ => conj (f φ) * (z ∘ ou_shift a) φ)]
  simp only [Function.comp_apply, ou_field_shift_inverse]

private theorem ou_shift_gradient_pairing (mass g : ℝ) (a : TorusSite L)
    (v w : TorusField L → TorusSite L → ℂ) :
    l2InnerField (torusGibbs L mass g) v (ou_shiftGrad a w) =
      l2InnerField (torusGibbs L mass g) (ou_shiftGrad (-a) v) w := by
  unfold l2InnerField
  rw [← ou_integral_shift mass g (-a) (fun φ => ∑ x, conj (v φ x) * ou_shiftGrad a w φ x)]
  apply integral_congr_ae
  refine ae_of_all _ fun φ => ?_
  simp only [ou_shiftGrad, ou_field_shift_inverse, sub_neg_eq_add]
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun x => by
    simp [sub_add_cancel])

private theorem ou_weakGrad_const_mul {μ : Measure (TorusField L)}
    {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ} (h : IsWeakGrad μ Z G) (c : ℂ) :
    IsWeakGrad μ (fun φ => c * Z φ) (fun φ x => c * G φ x) := by
  refine ⟨h.1.const_mul _, fun x => (h.2.1 x).const_mul _, ?_⟩
  intro ψ hψ hSupport x
  obtain ⟨hZ, hG, he⟩ := h.2.2 ψ hψ hSupport x
  simp only [mul_assoc, integral_const_mul, he, mul_neg]
  exact ⟨hZ.const_mul _, hG.const_mul _, trivial⟩

omit [NeZero L] in
private theorem ou_pairing_const_mul {μ : Measure (TorusField L)}
    (f z : TorusField L → ℂ) (c : ℂ) :
    l2Inner μ f (fun φ => c * z φ) = c * l2Inner μ f z := by
  unfold l2Inner
  simp only [mul_left_comm (conj (f _)), integral_const_mul]

private theorem ou_gradient_pairing_const_mul {μ : Measure (TorusField L)}
    (v w : TorusField L → TorusSite L → ℂ) (c : ℂ) :
    l2InnerField μ v (fun φ x => c * w φ x) = c * l2InnerField μ v w := by
  unfold l2InnerField
  simp only [mul_left_comm (conj (v _ _)), ← Finset.mul_sum, integral_const_mul]

private theorem ou_wave_character_inv (j a : TorusSite L) :
    Complex.exp (wavePhase j a * Complex.I) * Complex.exp (wavePhase j (-a) * Complex.I) = 1 := by
  rw [← ou_phase_add, add_neg_cancel]
  simp [wavePhase]

/-- Every wave belongs to its translation sector. -/
public theorem ou_wave_in_sector (μ : Measure (TorusField L)) (j : TorusSite L) :
    InSector μ j (wave j) := by
  intro a
  refine Eventually.of_forall fun φ => ?_
  have h := exports_wave_translate j (-a) φ
  have he : Complex.exp (-(wavePhase j (-a) * Complex.I)) =
      Complex.exp (wavePhase j a * Complex.I) := by
    have hh := ou_wave_character_inv j a
    rw [Complex.exp_neg]
    exact (eq_inv_of_mul_eq_one_left hh).symm
  change wave j (fun x => φ (x - a)) = _
  simpa only [sub_eq_add_neg, he] using h

private theorem ou_response_shift_character (mass g : ℝ) (j a : TorusSite L) {r A : ℝ}
    {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (h : IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) r A Z G) :
    let χ := Complex.exp (wavePhase j a * Complex.I)
    IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) r A
      (fun φ => χ * Z (ou_shift a φ)) (fun φ x => χ * ou_shiftGrad a G φ x) := by
  intro χ
  let μ := torusGibbs L mass g
  refine ⟨h.1, ou_weakGrad_const_mul (ou_weakGrad_shift mass g a h.2.1) χ, ?_, ?_⟩
  · funext x
    have hmean := congrFun h.2.2.1 (x - a)
    unfold meanField at hmean
    change (∫ φ, χ * G (ou_shift a φ) (x - a) ∂μ) = _
    rw [integral_const_mul, ou_integral_shift mass g a (fun φ => G φ (x - a)), hmean, waveCoeff, waveCoeff]
    have hχ := ou_phase_add j (x - a) a
    rw [sub_add_cancel] at hχ
    dsimp only [χ]
    rw [hχ]
    ring
  · intro f v hv
    have hs := h.2.2.2 (f ∘ ou_shift (-a)) (ou_shiftGrad (-a) v)
      (ou_weakGrad_shift mass g (-a) hv)
    rw [← ou_shift_gradient_pairing mass g a, ← ou_shift_pairing mass g a f Z,
      ← ou_shift_pairing mass g a f (wave j)] at hs
    have hW : wave j ∘ ou_shift a =
        fun φ => Complex.exp (-(wavePhase j a * Complex.I)) * wave j φ :=
      funext fun φ => exports_wave_translate j a φ
    rw [hW, ou_pairing_const_mul] at hs
    rw [ou_gradient_pairing_const_mul, ou_pairing_const_mul]
    change χ * l2InnerField μ v (ou_shiftGrad a G) +
      ((↑((r ^ 2)⁻¹ : ℝ) : ℂ)) * (χ * l2Inner μ f (Z ∘ ou_shift a)) = _
    calc
      _ = χ * (l2InnerField μ v (ou_shiftGrad a G) +
          ((↑((r ^ 2)⁻¹ : ℝ) : ℂ)) * l2Inner μ f (Z ∘ ou_shift a)) := by ring
      _ = (A : ℂ) * l2Inner μ f (wave j) := by
        rw [hs, mul_left_comm χ, ← mul_assoc χ, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- The selected scalar response at every positive radius lies in the
sector of its spin wave. -/
public theorem ou_response_in_sector (hExist : ResponseFamily.ExistsUnique.Stmt)
    (mass g : ℝ) (hg : 0 < g) (j : TorusSite L)
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (h : IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) A Z G)
    {r : ℝ} (hr : 0 < r) : InSector (torusGibbs L mass g) j (Z r) := by
  intro a
  let χ := fun x : TorusSite L => Complex.exp (wavePhase j x * Complex.I)
  let Z' := fun u φ => χ (-a) * Z u (ou_shift (-a) φ)
  let G' := fun u φ x => χ (-a) * ou_shiftGrad (-a) (G u) φ x
  have h' : IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) A Z' G' :=
    fun u hu => ou_response_shift_character mass g j (-a) (h u hu)
  have he := ((hExist L mass g hg j).2.2.2 A A Z' Z G' G h' h r hr).2.1
  filter_upwards [he] with φ hφ
  have hh : χ (-a) * Z r (torusShiftField a φ) = Z r φ := by
    change χ (-a) * Z r (fun x => φ (x - a)) = Z r φ
    simpa only [Z', ou_shift, sub_eq_add_neg] using hφ
  have hi := congrArg (χ a * ·) hh
  rwa [← mul_assoc, show χ a * χ (-a) = 1 from ou_wave_character_inv j a, one_mul] at hi

end Phi44.Proofs
