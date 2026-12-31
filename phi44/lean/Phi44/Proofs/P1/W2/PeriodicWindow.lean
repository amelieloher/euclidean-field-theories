module

public import Phi44.Proofs.P1.W2.LocalizedWindow
public import Phi44.Proofs.P1.W2.ShiftFrequencies
public import Phi44.Proofs.P1.W2.Periodic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Applying the localized window bound to the cell phase (paper lines 3389 and 3401). -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)

@[expose] def wave (p x : E) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * ⟪x, p⟫ : ℝ) : ℂ))

private theorem continuous_wave (p : E) : Continuous (wave p) := by
  unfold wave
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (by fun_prop : Continuous (fun x : E => 2 * Real.pi * ⟪x, p⟫))).const_mul _)

private theorem norm_wave (p x : E) : ‖wave p x‖ = 1 := by
  rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem wave_mul (p q x : E) : wave p x * wave q x = wave (p + q) x := by
  rw [wave, wave, wave, ← Complex.exp_add, inner_add_right]
  congr 1
  push_cast
  ring

theorem fourier_as_wave (f : E → ℂ) (q : E) :
    (𝓕 f) q = ∫ x, f x * wave (-q) x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [wave]
  rw [inner_neg_right, smul_eq_mul, mul_comm (f x)]
  congr 2
  push_cast
  ring

/-- The windowed phase is written in coordinates (x=2pi z), so the
frequency variable in the Mathlib Fourier transform is angular momentum. -/
@[expose] def angularCellWave (R : ℝ) (p : E) (b : Fin 4 → ℝ) (z : E) : ℂ :=
  wave (R • p) z *
    Complex.exp (Complex.I * ((∑ i, b i * Int.fract (2 * Real.pi * R * z i) : ℝ) : ℂ))

local notation "Torus" => UnitAddTorus (Fin 4)

local instance instPeriodicWindow1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instPeriodicWindow2 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A plane wave with bounded torus modulation, in the angular normalization. -/
@[expose] def angularModulatedWave (R : ℝ) (p : E) (V : Torus → ℂ) (z : E) : ℂ :=
  wave (R • p) z * V (fun i => (2 * Real.pi * R * z i : UnitAddCircle))

private theorem periodic_window_series (V : Torus → ℂ) (hV : Measurable V)
    {N : ℝ} (hN : ∀ t, ‖V t‖ ≤ N) :
    ∃ γ : (Fin 4 → ℤ) → ℂ, HasSum (fun k => ‖γ k‖ ^ 2) (∫ t, ‖V t‖ ^ 2) ∧
      ∀ {R : ℝ}, 0 < R → ∀ (p q : E) {θ : E → ℂ},
        Continuous θ → HasCompactSupport θ → (∃ M, ∀ x, ‖θ x‖ ≤ M) →
        HasSum (fun k => γ k *
          (𝓕 θ) (q - (R • p + (2 * Real.pi * R) • (toLp 2 (fun i => (k i : ℝ)) : E))))
          ((𝓕 fun z => θ z * angularModulatedWave R p V z) q) := by
  obtain ⟨γ, hγ, hS⟩ := exists_rescaledTorus_integralSeries V hV hN
  refine ⟨γ, hγ, fun {R} hR p q {θ} hθ hc ⟨M, hM⟩ => ?_⟩
  let G (z : E) := θ z * wave (R • p - q) z
  have hGc : Continuous G := hθ.mul (continuous_wave _)
  have hcG : HasCompactSupport G := hc.mono (f' := G) fun x hx hz => hx (by simp [G, hz])
  let D := 2 * Real.pi * R
  let e := MeasurableEquiv.toLp 2 (Fin 4 → ℝ)
  have he := PiLp.volume_preserving_ofLp (Fin 4)
  have he' := he.symm e.symm
  have hcomp (F : E → ℂ) : (∫ x, F (e x)) = ∫ z, F z :=
    he'.integral_comp e.measurableEmbedding F
  have h := hS (R := D) (by dsimp [D]; positivity) (f := G ∘ e)
    (hGc.measurable.comp e.measurable)
    (hcG.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm)
    ⟨M, fun x => by
      change ‖θ (e x) * wave (R • p - q) (e x)‖ ≤ M
      rw [norm_mul, norm_wave, mul_one]
      exact hM _⟩
  have hphase (x : E) :
      G x * V (fun i => (D * x i : UnitAddCircle)) =
        (θ x * angularModulatedWave R p V x) * wave (-q) x := by
    unfold G angularModulatedWave D
    rw [sub_eq_add_neg, ← wave_mul]
    ring
  have hfreq (k : Fin 4 → ℤ) (x : E) :
      Complex.exp (Complex.I * ((2 * Real.pi * D * ∑ i, (k i : ℝ) * x i : ℝ) : ℂ)) =
        wave (D • (toLp 2 (fun i => (k i : ℝ)) : E)) x := by
    rw [wave, inner_smul_right, PiLp.inner_apply]
    simp only [RCLike.inner_apply', conj_trivial, mul_comm (x _)]
    ring_nf
  have hmod (k : Fin 4 → ℤ) (x : E) :
      G x * Complex.exp (Complex.I * ((2 * Real.pi * D * ∑ i, (k i : ℝ) * x i : ℝ) : ℂ)) =
        θ x * wave (-(q - (R • p + D • (toLp 2 (fun i => (k i : ℝ)) : E)))) x := by
    rw [hfreq]
    dsimp only [G]
    rw [mul_assoc, wave_mul]
    congr 2
    abel
  have hmain :
      (∫ x : Fin 4 → ℝ, (G ∘ e) x * V (fun i => (D * x i : UnitAddCircle))) =
        (𝓕 fun z => θ z * angularModulatedWave R p V z) q := by
    rw [fourier_as_wave]
    change (∫ x, (fun z : E => G z * V (fun i => (D * z i : UnitAddCircle))) (e x)) = _
    exact (hcomp (fun z => G z * V (fun i => (D * z i : UnitAddCircle)))).trans
      (integral_congr_ae (Filter.Eventually.of_forall hphase))
  have hcoeff (k : Fin 4 → ℤ) :
      (∫ x : Fin 4 → ℝ, (G ∘ e) x *
        Complex.exp (Complex.I * ((2 * Real.pi * D * ∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) =
        (𝓕 θ) (q - (R • p + D • (toLp 2 (fun i => (k i : ℝ)) : E))) := by
    rw [fourier_as_wave]
    change (∫ x, (fun z : E => G z *
      Complex.exp (Complex.I * ((2 * Real.pi * D * ∑ i, (k i : ℝ) * z i : ℝ) : ℂ))) (e x)) = _
    exact (hcomp (fun z => G z * Complex.exp (Complex.I * ((2 * Real.pi * D * ∑ i, (k i : ℝ) * z i : ℝ) : ℂ)))).trans
      (integral_congr_ae (Filter.Eventually.of_forall (hmod k)))
  simp_rw [hmain, hcoeff] at h
  exact h

/-- The shifted harmonics of the fractional-part phase have no lower
angular frequency than the base momentum inside the Brillouin zone. -/
theorem localizedModulatedWindow (f : 𝓢(E, ℂ)) (hf : HasCompactSupport (⇑f : E → ℂ))
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : E ≃ₗᵢ[ℝ] E) (a : E) (L R : ℝ), 1 ≤ L → 1 ≤ R →
      ∀ (p : E), ofLp p ∈ brillouinZone → ∀ (V : Torus → ℂ), Measurable V →
        ∀ {N : ℝ}, (∀ t, ‖V t‖ ≤ N) →
        let θ := fun z : E => f (L⁻¹ • A (z - a))
        ∫⁻ q, windowWeight (-s) q *
            ENNReal.ofReal (‖(𝓕 fun z => θ z * angularModulatedWave R p V z) q‖ ^ 2) ≤
          ENNReal.ofReal (B * L ^ 4) * (ENNReal.ofReal (N ^ 2) * windowWeight (-s) (R • p)) := by
  obtain ⟨B, hB, hwin⟩ := localizedFourierWindow f hs
  refine ⟨B, hB, fun A a L R hL hR p hp V hV N hN => ?_⟩
  dsimp only
  let θ (z : E) := f (L⁻¹ • A (z - a))
  have hsub : Continuous (fun z : E => z - a) := continuous_id.sub continuous_const
  have hθ : Continuous θ := f.continuous.comp ((A.continuous.comp hsub).const_smul L⁻¹)
  have hc : HasCompactSupport θ := by
    have hL₀ : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
    let e := ((Homeomorph.addRight (-a)).trans A.toHomeomorph).trans
      (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL₀))
    exact hf.comp_homeomorph e
  obtain ⟨γ, hγ, hseries⟩ := periodic_window_series V hV hN
  let P (k : Fin 4 → ℤ) : E := R • p + (2 * Real.pi * R) • (toLp 2 (fun i => (k i : ℝ)) : E)
  have hsep (k j : Fin 4 → ℤ) (hkj : k ≠ j) : 2 ≤ dist (P k) (P j) :=
    (show (2 : ℝ) ≤ 2 * Real.pi * R from
      (le_mul_of_one_le_right (by norm_num) ((by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le)).trans
        (le_mul_of_one_le_right (by positivity) hR)).trans
      (separated_shiftedMomentum _ (zero_le_one.trans hR) k j hkj)
  have he (q : E) : (𝓕 fun z => θ z * angularModulatedWave R p V z) q =
      ∑' k, γ k * (𝓕 θ) (q - P k) :=
    (hseries (zero_lt_one.trans_le hR) p q hθ hc
      ⟨_, fun x => f.norm_le_seminorm ℂ _⟩).tsum_eq.symm
  change (∫⁻ q, windowWeight (-s) q *
    ENNReal.ofReal (‖(𝓕 fun z => θ z * angularModulatedWave R p V z) q‖ ^ 2)) ≤ _
  simp_rw [he]
  refine (hwin γ P hγ.summable hsep A a L hL).trans ?_
  apply mul_le_mul_right
  have hn (k : Fin 4 → ℤ) : ‖R • p‖ ≤ ‖P k‖ := by
    simpa only [P, smul_add, smul_smul, mul_comm R (2 * Real.pi)] using
      norm_le_shiftedMomentum hp (zero_le_one.trans hR) k
  calc
    _ ≤ ∑' k, ENNReal.ofReal (‖γ k‖ ^ 2) * windowWeight (-s) (R • p) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply mul_le_mul_right
      unfold windowWeight
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hn k) 2) _) (neg_nonpos.mpr hs))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hγ.summable,
        hγ.tsum_eq]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hfV : Integrable (fun t => ‖V t‖ ^ 2) := memLp_one_iff_integrable.mp
        (MemLp.of_bound (hV.norm.pow_const 2).aestronglyMeasurable (N ^ 2)
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hN t) 2))
      have h := integral_mono hfV (integrable_const (N ^ 2))
        (fun t => pow_le_pow_left₀ (norm_nonneg _) (hN t) 2)
      simpa using h

/-- The unit-modulus phase of paper line 3389 has the localized
negative Sobolev bound at the unshifted frequency. -/
theorem localizedPeriodicWindow (f : 𝓢(E, ℂ)) (hf : HasCompactSupport (⇑f : E → ℂ))
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : E ≃ₗᵢ[ℝ] E) (a : E) (L R : ℝ), 1 ≤ L → 1 ≤ R →
      ∀ (p : E), ofLp p ∈ brillouinZone → ∀ (b : Fin 4 → ℝ),
        let θ := fun z : E => f (L⁻¹ • A (z - a))
        ∫⁻ q, windowWeight (-s) q *
            ENNReal.ofReal (‖(𝓕 fun z => θ z * angularCellWave R p b z) q‖ ^ 2) ≤
          ENNReal.ofReal (B * L ^ 4) * windowWeight (-s) (R • p) := by
  obtain ⟨B, hB, h⟩ := localizedModulatedWindow f hf hs
  refine ⟨B, hB, fun A a L R hL hR p hp b => ?_⟩
  have he (z : E) : angularModulatedWave R p (periodicPhase b) z = angularCellWave R p b z := by
    rw [angularModulatedWave, angularCellWave, periodicPhase_coe]
  have hw := h A a L R hL hR p hp (periodicPhase b) (measurable_periodicPhase b)
    (fun t => (norm_periodicPhase b t).le)
  simp_rw [he, one_pow, ENNReal.ofReal_one, one_mul] at hw
  exact hw

end Phi44.Proofs.W2
