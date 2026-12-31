module

public import SigmaModel.Proofs.FieldLimit.Coupling.HeatProfiles
public import SigmaModel.Proofs.FieldLimit.Coupling.ProfileTime
public import SigmaModel.Proofs.FieldLimit.Coupling.ResolventGraph
public import SigmaModel.Statements.FieldLimit.Strong
public import SigmaModel.Proofs.Bg.Lattice.Heat.PlaneHeat
import all SigmaModel.Proofs.Bg.Lattice.HeatDerivatives.Time

/-! # Differentiable resolvent paths on each stopped heat interval, L8186. -/

public section

open MeasureTheory Set InnerProductSpace
open scoped NNReal

namespace SigmaModel.FieldCouplingProof

noncomputable local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance

/-- Backward heat test, before its release time. -/
noncomputable def backwardProfile (T : ℝ) (f : E2 → ℝ) (t : ℝ) : E2 → ℝ :=
  planeHeat (T - t) f

private theorem backwardProfile_deriv {f : E2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {T t : ℝ} (ht : t ∈ Icc 0 T) (x : E2) :
    HasDerivWithinAt (fun u => backwardProfile T f u x)
      (fieldLap (backwardProfile T f t) x) (Icc 0 T) t := by
  have hd := Bg.HeatDerivatives.hasDerivWithinAt_planeHeat hf hB (sub_nonneg.mpr ht.2) x
  have hinner : HasDerivWithinAt (fun u : ℝ => T - u) (-1) (Icc 0 T) t :=
    ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
  have hmap : MapsTo (fun u : ℝ => T - u) (Icc 0 T) (Ici 0) :=
    fun u hu => sub_nonneg.mpr hu.2
  have h := hd.comp t hinner hmap
  simpa [backwardProfile, fieldLap, Function.comp_def] using h

/-- Heat time differentiation of the linear field test, controlled by the
weighted spatial derivatives. -/
theorem backwardProfile_linear_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : (E2 → ℝ) →ₗ[ℝ] E) (C : ℝ)
    (hY : ∀ f, Integrable f → ‖Y f‖ ≤ C * ∫ x, |f x|)
    {f : E2 → ℝ} (hf : ContDiff ℝ 6 f) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hb : ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => Y (backwardProfile T f u))
      (Y (fieldLap (backwardProfile T f t))) (Icc 0 T) t := by
  obtain ⟨C₀, hC₀, hheat⟩ := Bg.PlaneHeatDerivatives.proof
  let D := C₀ * B * (1 + T) ^ 4
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨hsp, _⟩ := hheat f hf B hB hb
  have hh (u : ℝ) (hu : u ∈ Icc 0 T) :
      ContDiff ℝ 6 (backwardProfile T f u) ∧ ∀ j ≤ 6, ∀ x,
        (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (backwardProfile T f u) x‖ ≤ D := by
    obtain ⟨hs, hm⟩ := hsp (T - u) (sub_nonneg.mpr hu.2)
    refine ⟨hs, fun j hj x => (hm j hj x).trans ?_⟩
    dsimp [D]
    have h₁ : 0 ≤ 1 + (T - u) := by linarith [hu.2]
    have h₂ : 1 + (T - u) ≤ 1 + T := by linarith [hu.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 4) (mul_nonneg hC₀.le hB)
  have hnorm (u : ℝ) (hu : u ∈ Icc 0 T) (x : E2) :
      (1 + ‖x‖) ^ 8 * ‖backwardProfile T f u x‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using (hh u hu).2 0 (by norm_num) x
  have hLap (u : ℝ) (hu : u ∈ Icc 0 T) (x : E2) :
      (1 + ‖x‖) ^ 8 * ‖fieldLap (backwardProfile T f u) x‖ ≤ ‖laplacianTrace‖ * D := by
    have hl := fieldLap_jet_bound (j := 0) ((hh u hu).1.of_le (by norm_num)) x
    rw [norm_iteratedFDeriv_zero] at hl
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((hh u hu).2 2 (by norm_num) x) (norm_nonneg _))
  have hgi (u : ℝ) (hu : u ∈ Icc 0 T) : Integrable (backwardProfile T f u) :=
    (fieldDecay_integral_bound (hh u hu).1.continuous (hnorm u hu)).1
  have hvi (u : ℝ) (hu : u ∈ Icc 0 T) : Integrable (fieldLap (backwardProfile T f u)) :=
    (fieldDecay_integral_bound
      (fieldLap_contDiff (j := 0) ((hh u hu).1.of_le (by norm_num))).continuous
      (hLap u hu)).1
  have hB' := Bg.HeatDerivatives.unweighted_derivative_bound hb
  apply profile_hasDerivWithinAt Y C hY (convex_Icc 0 T)
    (backwardProfile T f) (fun t => fieldLap (backwardProfile T f t)) hgi hvi
    (fun x => (‖laplacianTrace‖ * D) * ((1 + ‖x‖) ^ 8)⁻¹)
    (integrable_fieldDecay.const_mul _) (fun t ht x => backwardProfile_deriv hf hB' ht x)
  intro t ht x
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hLap t ht x

/-- Uniform weighted spatial bounds for a positive Laplacian, losing two
orders of differentiability. -/
theorem weighted_lap_bound {f : E2 → ℝ} {j : ℕ} {B : ℝ}
    (hf : ContDiff ℝ (j + 2 : ℕ) f)
    (hb : ∀ i ≤ j + 2, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    ∀ i ≤ j, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ i (fieldLap f) x‖ ≤
      ‖laplacianTrace‖ * B := by
  intro i hi x
  have hi' : i + 2 ≤ j + 2 := by omega
  exact (mul_le_mul_of_nonneg_left
    (fieldLap_jet_bound (hf.of_le (by exact_mod_cast hi')) x) (by positivity)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hb _ hi' x) (norm_nonneg _))

theorem weighted_add_bound {f g : E2 → ℝ} {j : ℕ} {A B : ℝ}
    (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g)
    (ha : ∀ i ≤ j, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hb : ∀ i ≤ j, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ∀ i ≤ j, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ i (f + g) x‖ ≤ A + B := by
  intro i hi x
  rw [iteratedFDeriv_add (hf.of_le (by exact_mod_cast hi)) (hg.of_le (by exact_mod_cast hi))]
  change (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x‖ ≤ _
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
    (by rw [mul_add]; exact add_le_add (ha i hi x) (hb i hi x))

theorem heat_add_profiles {f g : E2 → ℝ} (hf : Integrable f) (hg : Integrable g)
    (t : ℝ) : planeHeat t (f + g) = planeHeat t f + planeHeat t g := by
  ext x
  by_cases ht : 0 < t
  · obtain ⟨_, _, H⟩ := Bg.PlaneHeat.proof
    have h₁ := (H f hf).1 t ht x
    have h₂ := (H g hg).1 t ht x
    simp only [planeHeat, ht, ite_eq_left, Pi.add_apply]
    simp_rw [mul_add]
    exact integral_add h₁ h₂
  · simp [planeHeat, ht]

theorem fieldLap_add_profiles {f g : E2 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    fieldLap (f + g) = fieldLap f + fieldLap g := by
  ext x
  unfold fieldLap
  rw [laplacianWithin_univ, laplacianWithin_univ, laplacianWithin_univ]
  simp only [Pi.neg_apply, Pi.add_apply, hf.contDiffAt.laplacian_add hg.contDiffAt, neg_add]

/-- The resolvent of the backward test gives a continuous generator path whose
value derivative is the resolvent of the positive Laplacian profile. -/
theorem resolvent_backward_graph {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (P : (ℝ≥0 → ℂ) → E →L[ℂ] E)
    (hP : Bg.Spectrum.IsFormCalculus G P) (θ : ℝ) (hθ : 0 < θ)
    (Y : (E2 → ℝ) →ₗ[ℝ] E) (C : ℝ)
    (hY : ∀ f, Integrable f → ‖Y f‖ ≤ C * ∫ x, |f x|)
    {f : E2 → ℝ} (hf : ContDiff ℝ 10 f) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hb : ∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    let g := backwardProfile T f
    let Z := fieldResolventTest P θ Y
    let a := fun t => θ⁻¹ • (Y (g t + fieldLap (g t)) - Z (g t))
    let v := fun t => Z (fieldLap (g t))
    ContinuousOn (fun t => Z (g t)) (Icc 0 T) ∧ ContinuousOn a (Icc 0 T) ∧
      ContinuousOn v (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, Bg.Spectrum.IsGenerator G (Z (g t)) (a t) ∧
        HasDerivWithinAt (fun u => Z (g u)) (v t) (Icc 0 T) t := by
  dsimp only
  let p := f + fieldLap f
  have hl8 : ContDiff ℝ 8 (fieldLap f) := fieldLap_contDiff (j := 8) (by exact_mod_cast hf)
  have hp8 : ContDiff ℝ 8 p := (hf.of_le (by norm_num)).add hl8
  have hpb := weighted_add_bound (j := 8) (hf.of_le (by norm_num : (8 : WithTop ℕ∞) ≤ 10)) hl8
    (fun i hi => hb i (by omega)) (weighted_lap_bound (j := 8) (by exact_mod_cast hf) hb)
  let w := fieldLap p
  have hw6 : ContDiff ℝ 6 w := fieldLap_contDiff (j := 6) (by exact_mod_cast hp8)
  have hwb := weighted_lap_bound (j := 6) (by exact_mod_cast hp8) hpb
  have hfi : Integrable f := (fieldDecay_integral_bound hf.continuous
    (fun x => by simpa only [norm_iteratedFDeriv_zero] using hb 0 (by norm_num) x)).1
  have hli : Integrable (fieldLap f) := (fieldDecay_integral_bound hl8.continuous
    (fun x => by simpa only [norm_iteratedFDeriv_zero] using
      weighted_lap_bound (j := 8) (by exact_mod_cast hf) hb 0 (by norm_num) x)).1
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      backwardProfile T p t = backwardProfile T f t + fieldLap (backwardProfile T f t) := by
    unfold backwardProfile p
    rw [heat_add_profiles hfi hli, fieldLap_planeHeat (hf.of_le (by norm_num))
      (Bg.HeatDerivatives.unweighted_derivative_bound (fun i hi => hb i (by omega)))
      (sub_nonneg.mpr ht.2)]
  have he' (t : ℝ) (ht : t ∈ Icc 0 T) :
      backwardProfile T w t = fieldLap (backwardProfile T p t) := by
    unfold backwardProfile w
    exact (fieldLap_planeHeat (hp8.of_le (by norm_num))
      (Bg.HeatDerivatives.unweighted_derivative_bound (fun i (hi : i ≤ 6) => hpb i (by omega)))
      (sub_nonneg.mpr ht.2)).symm
  have hder := backwardProfile_linear_deriv Y C hY (hp8.of_le (by norm_num))
    (by positivity : 0 ≤ B + ‖laplacianTrace‖ * B) hT (fun j (hj : j ≤ 6) => hpb j (by omega))
  have hder' := backwardProfile_linear_deriv Y C hY hw6
    (by positivity : 0 ≤ ‖laplacianTrace‖ * (B + ‖laplacianTrace‖ * B)) hT hwb
  let R := P (Bg.Spectrum.resolventSymbol θ)
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun u => R (Y (backwardProfile T p u))) t =
        fieldResolventTest P θ Y (backwardProfile T f t) := by
    simp only [R, fieldResolventTest, he t ht]
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) :
      R (Y (backwardProfile T w t)) =
        fieldResolventTest P θ Y (fieldLap (backwardProfile T f t)) := by
    have hg6 : ContDiff ℝ 6 (backwardProfile T f t) :=
      (Bg.HeatDerivatives.planeHeat_contDiff_and_iteratedFDeriv (hf.of_le (by norm_num))
        (Bg.HeatDerivatives.unweighted_derivative_bound (fun i hi => hb i (by omega)))
        (sub_nonneg.mpr ht.2)).1
    rw [he' t ht, he t ht, fieldLap_add_profiles (hg6.of_le (by norm_num))
      (fieldLap_contDiff (j := 2) (hg6.of_le (by norm_num)))]
    rfl
  have hcont : ContinuousOn (fun t => R (Y (backwardProfile T p t))) (Icc 0 T) :=
    R.continuous.comp_continuousOn (fun t ht => (hder t ht).continuousWithinAt)
  have hpcont : ContinuousOn (fun t => Y (backwardProfile T p t)) (Icc 0 T) :=
    fun t ht => (hder t ht).continuousWithinAt
  refine ⟨hcont.congr (fun t ht => (htime t ht).symm), ?_, ?_, ?_⟩
  · refine (hpcont.sub hcont).const_smul θ⁻¹ |>.congr ?_
    intro t ht
    simp only [Pi.smul_apply, Pi.sub_apply]
    rw [← he t ht, ← htime t ht]
  · exact (R.continuous.comp_continuousOn (fun t ht => (hder' t ht).continuousWithinAt)).congr
      (fun t ht => (hv t ht).symm)
  · intro t ht
    refine ⟨?_, ?_⟩
    · exact shifted_resolvent_generator hP θ hθ _
    · have hd := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hder t ht)
      rw [← he' t ht] at hd
      exact (hd.congr (fun u hu => (htime u hu).symm)
        (htime t ht).symm).congr_deriv (hv t ht)

end SigmaModel.FieldCouplingProof
