module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S1314.TwoGrad.OneFormBilinear
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Phi44.Proofs.S12.Testing.Calculus

/-!
# Intertwining for a spatially localized linear observable

For the linear observable at paper line 5209, recover the scalar
resolvent and its gradient by finite superposition of wave responses.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.ColField

open TwoGrad S12Testing

variable {L : ℕ} [NeZero L]

/-- The linear spin observable with deterministic spatial coefficients. -/
@[expose] public noncomputable def spinLinear (h : TorusSite L → ℂ) (φ : TorusField L) : ℂ :=
  ∑ x, h x * (φ x : ℂ)

private theorem add_sources (mass g R : ℝ)
    {h₁ h₂ : TorusSite L → ℂ} {F₁ F₂ : TorusField L → ℂ}
    {G₁ G₂ : TorusField L → TorusSite L → ℂ}
    {U₁ U₂ : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hF₁ : IsWeakGenerator (torusGibbs L mass g) F₁ G₁
      (fun φ => ((R ^ 2)⁻¹ : ℝ) * (F₁ φ - spinLinear h₁ φ)))
    (hF₂ : IsWeakGenerator (torusGibbs L mass g) F₂ G₂
      (fun φ => ((R ^ 2)⁻¹ : ℝ) * (F₂ φ - spinLinear h₂ φ)))
    (hG₁ : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => h₁ x) G₁ U₁)
    (hG₂ : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => h₂ x) G₂ U₂)
    (a b : ℂ) :
    let F := fun φ => a * F₁ φ + b * F₂ φ
    let G := fun φ x => a * G₁ φ x + b * G₂ φ x
    let U := fun x φ y => a * U₁ x φ y + b * U₂ x φ y
    let h := fun x => a * h₁ x + b * h₂ x
    IsWeakGenerator (torusGibbs L mass g) F G
      (fun φ => ((R ^ 2)⁻¹ : ℝ) * (F φ - spinLinear h φ)) ∧
    IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => h x) G U := by
  intro F G U h
  let μ := torusGibbs L mass g
  let s : ℂ := ((R ^ 2)⁻¹ : ℝ)
  have he (φ : TorusField L) : spinLinear h φ = a * spinLinear h₁ φ + b * spinLinear h₂ φ := by
    simp only [spinLinear, h, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  constructor
  · convert weakGenerator_lincomb hF₁ hF₂ a b using 2
    rename_i φ
    change s * (F φ - spinLinear h φ) =
      a * (s * (F₁ φ - spinLinear h₁ φ)) + b * (s * (F₂ φ - spinLinear h₂ φ))
    rw [he]
    dsimp only [F]
    ring
  · have h₁d := hG₁.2.2.1
    have h₂d := hG₂.2.2.1
    refine ⟨hG₁.1, fun x => ((hG₁.2.1 x).const_mul a).add ((hG₂.2.1 x).const_mul b),
      hVecDomain_lincomb h₁d h₂d a b, ?_⟩
    intro v V hv
    change hForm μ mass g v V G U + s * l2InnerField μ v G =
      s * l2InnerField μ v (fun _ x => h x)
    rw [hForm_lincomb mass g hv h₁d h₂d a b,
      l2InnerField_lincomb (fun i => (hv i).1.1) (fun i => (h₁d i).1.1) (fun i => (h₂d i).1.1) a b,
      l2InnerField_lincomb (fun i => (hv i).1.1) hG₁.2.1 hG₂.2.1 a b]
    have hh₁ := hG₁.2.2.2 v V hv
    have hh₂ := hG₂.2.2.2 v V hv
    change hForm μ mass g v V G₁ U₁ + s * l2InnerField μ v G₁ = s * l2InnerField μ v (fun _ x => h₁ x) at hh₁
    change hForm μ mass g v V G₂ U₂ + s * l2InnerField μ v G₂ = s * l2InnerField μ v (fun _ x => h₂ x) at hh₂
    linear_combination a * hh₁ + b * hh₂

private theorem response_source {mass g : ℝ}
    (hOne : OneFormIdentity.Stmt) (hLaw : ResponseFamily.ExistsUnique.Stmt)
    (hDensity : HasGibbsDensity (gibbsEnergy L mass g))
    (hg : 0 < g) {R : ℝ} (hR : 0 < R) (j : TorusSite L) :
    ∃ F G U,
      IsWeakGenerator (torusGibbs L mass g) F G
        (fun φ => ((R ^ 2)⁻¹ : ℝ) * (F φ - spinLinear (waveCoeff j) φ)) ∧
      IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => waveCoeff j x) G U := by
  let μ := torusGibbs L mass g
  let : IsProbabilityMeasure μ := hDensity.isProbabilityMeasure
  obtain ⟨hX, _, ⟨a, z, v, h⟩, _⟩ := hLaw L mass g hg j
  let A := a R
  let Z := z R
  let G := v R
  have hZ : IsResponse μ (wave j) (waveCoeff j) R A Z G := h R hR
  obtain ⟨U, hU, hVec⟩ := Bridge.response_gradient_equation hOne mass g hg j hZ
  let s : ℂ := ((R ^ 2)⁻¹ : ℝ)
  let c := s / (A : ℂ)
  have hc : c * (A : ℂ) = s := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hZ.1.ne')
  let F' := fun φ => c * Z φ
  let G' := fun φ x => c * G φ x
  let U' := fun x φ y => c * U x φ y
  have hF' : IsWeakGrad μ F' G' := by
    simpa only [zero_mul, add_zero, F', G'] using weakGrad_lincomb hZ.2.1 hZ.2.1 c 0
  refine ⟨F', G', U', ⟨hF', ?_, ?_⟩, ?_⟩
  · exact (hF'.1.sub hX).const_mul s
  · intro p P hp
    have h := hZ.2.2.2 p P hp
    change l2InnerField μ P G + s * l2Inner μ p Z = (A : ℂ) * l2Inner μ p (wave j) at h
    change l2InnerField μ P (c • G) = -l2Inner μ p (s • (F' - wave j))
    rw [field_scale, scalar_scale, scalar_sub hp.1 hF'.1 hX]
    change _ = -(s * (l2Inner μ p (c • Z) - l2Inner μ p (wave j)))
    rw [scalar_scale]
    calc
      _ = c * ((A : ℂ) * l2Inner μ p (wave j) - s * l2Inner μ p Z) := by
        rw [← h, add_sub_cancel_right]
      _ = _ := by rw [mul_sub, ← mul_assoc c, hc]; ring
  · have hh (x : TorusSite L) : MemLp (fun _ : TorusField L => waveCoeff j x) 2 μ := memLp_const _
    refine ⟨hR, hh, ?_, ?_⟩
    · simpa only [zero_mul, add_zero, G', U'] using hVecDomain_lincomb hU hU c 0
    intro p P hp
    have h' := hVec p P hp
    have hlin : hForm μ mass g p P G' U' = c * hForm μ mass g p P G U := by
      simpa only [zero_mul, add_zero, G', U'] using hForm_lincomb mass g hp hU hU c 0
    change hForm μ mass g p P G' U' + s * l2InnerField μ p (c • G) = _
    rw [hlin, field_scale, mul_left_comm s, ← mul_add, h', ← mul_assoc, hc]

/-- For any deterministic profile, the weak scalar resolvent of its
linear observable has gradient equal to the one-form resolvent. -/
public theorem localized_resolvent {mass g : ℝ}
    (hOne : OneFormIdentity.Stmt) (hResp : ResponseFamily.ExistsUnique.Stmt)
    (hDensity : HasGibbsDensity (gibbsEnergy L mass g))
    (hg : 0 < g) {R : ℝ} (hR : 0 < R) (h : TorusSite L → ℂ) :
    ∃ F G U,
      IsWeakGenerator (torusGibbs L mass g) F G
        (fun φ => ((R ^ 2)⁻¹ : ℝ) * (F φ - spinLinear h φ)) ∧
      IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => h x) G U := by
  classical
  let μ := torusGibbs L mass g
  let : IsProbabilityMeasure μ := hDensity.isProbabilityMeasure
  let c (j : TorusSite L) := ((L : ℂ) ^ 2)⁻¹ * Phi44.torusFourier h j
  have he (x : TorusSite L) : h x = ∑ j, c j * waveCoeff j x := by
    have hf := (Proofs.torusFourier L).2.1 h x
    calc
      _ = ((L : ℂ) ^ 4)⁻¹ * ∑ j, Phi44.torusFourier h j * Complex.exp (wavePhase j x * Complex.I) := hf
      _ = _ := by
        simp only [Finset.mul_sum, c, waveCoeff]
        apply Finset.sum_congr rfl
        intro j _
        rw [show (L : ℂ) ^ 4 = (L : ℂ) ^ 2 * (L : ℂ) ^ 2 by ring, mul_inv]
        ring
  suffices hi : ∀ S : Finset (TorusSite L), ∃ F G U,
      IsWeakGenerator μ F G
        (fun φ => ((R ^ 2)⁻¹ : ℝ) * (F φ - spinLinear (fun x => ∑ j ∈ S, c j * waveCoeff j x) φ)) ∧
      IsHResolvent μ mass g R (fun _ x => ∑ j ∈ S, c j * waveCoeff j x) G U by
    obtain ⟨F, G, U, hF, hG⟩ := hi Finset.univ
    have he' : h = fun x => ∑ j, c j * waveCoeff j x := funext he
    exact ⟨F, G, U, he'.symm ▸ hF, he'.symm ▸ hG⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h0 : IsWeakGrad μ (fun _ => 0) (fun _ _ => 0) := by
      exact ⟨MemLp.zero, fun _ => MemLp.zero, fun _ _ _ _ => by simp⟩
    refine ⟨0, 0, 0, ⟨h0, ?_, ?_⟩, ⟨hR, ?_, ?_, ?_⟩⟩
    · simp [spinLinear]
    · intro p P _
      simp [l2Inner, l2InnerField, spinLinear]
    · intro x
      simp only [Finset.sum_empty]
      exact memLp_const _
    · exact fun _ => ⟨h0, by simp⟩
    · intro p P _
      simp [hForm, l2InnerField]
  | insert j S hj ih =>
    obtain ⟨F, G, U, hF, hG⟩ := ih
    obtain ⟨F', G', U', hF', hG'⟩ := response_source hOne hResp hDensity hg hR j
    refine ⟨fun φ => c j * F' φ + F φ, fun φ x => c j * G' φ x + G φ x,
      fun x φ y => c j * U' x φ y + U x φ y, ?_⟩
    simpa only [Finset.sum_insert hj, one_mul] using
      add_sources mass g R hF' hF hG' hG (c j) 1

end Phi44.Proofs.ColField
