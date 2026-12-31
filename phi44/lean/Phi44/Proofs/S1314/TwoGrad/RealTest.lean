module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Tuned
import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S1314.TwoGrad.WeakUnique

/-!
# Reality of the sector-zero test

The datum in line 5240 is real. Conjugation of the resolvent
equation and uniqueness yield real test gradients and real
weak second derivatives in the level law.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private theorem conjugate_sector_zero {μ : Measure (TorusField L)}
    {f : TorusField L → ℂ} (hf : f ∈ sectorPerp μ (0 : TorusSite L)) :
    (fun φ => conj (f φ)) ∈ sectorPerp μ (0 : TorusSite L) := by
  obtain ⟨hw, hF, hs, hperp⟩ := hf
  have hh (φ : TorusField L) : conj (wave (0 : TorusSite L) φ) = wave 0 φ := by
    simp only [wave, waveCoeff_zero_eq, map_sum, map_mul, map_inv₀, map_pow, Complex.conj_natCast, Complex.conj_ofReal]
  refine ⟨hw, hF.star, ?_, ?_⟩
  · intro a
    have hz : wavePhase (0 : TorusSite L) a = 0 := by simp [wavePhase]
    filter_upwards [hs a] with φ hφ
    have h': f (torusShiftField a φ) = f φ := by
      simpa only [hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using hφ
    simp only [h', hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  · have he : l2Inner μ (wave 0) (fun φ => conj (f φ)) = conj (l2Inner μ (wave 0) f) := by
      simp only [l2Inner, ← integral_conj, map_mul, hh]
    rw [he, hperp, map_zero]

omit [NeZero L] in
private theorem conj_scalar_pairing (μ : Measure (TorusField L)) (f g : TorusField L → ℂ) :
    conj (l2Inner μ (fun φ => conj (f φ)) g) = l2Inner μ f (fun φ => conj (g φ)) := by
  simp only [l2Inner, ← integral_conj, map_mul, Complex.conj_conj]

private theorem conj_field_pairing (μ : Measure (TorusField L)) (v w : TorusField L → TorusSite L → ℂ) :
    conj (l2InnerField μ (fun φ x => conj (v φ x)) w) = l2InnerField μ v (fun φ x => conj (w φ x)) := by
  simp only [l2InnerField, ← integral_conj, map_sum, map_mul, Complex.conj_conj]

/-- At sector zero, a real datum gives an almost-everywhere real
solution and almost-everywhere real gradient. -/
public theorem form_resolvent_real (hRes : FormResolvent.ExistsUnique.Stmt)
    {H : TorusField L → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {z f : TorusField L → ℂ} {v : TorusField L → TorusSite L → ℂ} {s : ℝ} (hs : 0 < s)
    (hz : ∀ φ, (z φ).im = 0)
    (hf : IsFormResolvent (gibbsLaw H) (sectorPerp (gibbsLaw H) 0) s z f v) :
    (∀ᵐ φ ∂gibbsLaw H, (f φ).im = 0) ∧ ∀ x, ∀ᵐ φ ∂gibbsLaw H, (v φ x).im = 0 := by
  let μ := gibbsLaw H
  have hz' : (fun φ => conj (z φ)) = z := by
    funext φ
    apply Complex.ext
    · exact Complex.conj_re _
    · rw [Complex.conj_im, hz, neg_zero]
  have hfc : IsFormResolvent μ (sectorPerp μ 0) s z (fun φ => conj (f φ))
      (fun φ x => conj (v φ x)) := by
    refine ⟨hf.1, conjugate_sector_zero hf.2.1, weakGrad_conj hf.2.2.1, ?_⟩
    intro w W hw hW
    have he := congrArg (conj : ℂ → ℂ) (hf.2.2.2 _ _ (conjugate_sector_zero hw) (weakGrad_conj hW))
    simpa only [map_add, map_mul, Complex.conj_ofReal, conj_scalar_pairing, conj_field_pairing, hz'] using he
  have hw : MemLp (wave (0 : TorusSite L)) 2 μ := hf.2.1.1
  obtain ⟨h₁, h₂⟩ := (hRes L H hH hD 0 hw s hs z hf.1).2 _ _ _ _ hf hfc
  have him (a : ℂ) (h : a = conj a) : a.im = 0 := by
    have hh := congrArg Complex.im h
    rw [Complex.conj_im] at hh
    linarith
  exact ⟨h₁.mono fun _ ha => him _ ha, fun x => (h₂ x).mono fun _ ha => him _ ha⟩

/-- The weak derivatives of a real function are real almost
everywhere in its Gibbs law. -/
public theorem weakGrad_real {H : TorusField L → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {f : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) (hr : ∀ᵐ φ ∂gibbsLaw H, (f φ).im = 0)
    (x : TorusSite L) :
    ∀ᵐ φ ∂gibbsLaw H, (G φ x).im = 0 := by
  have he : (fun φ => conj (f φ)) =ᵐ[gibbsLaw H] f := hr.mono fun _ h => by
    apply Complex.ext
    · exact Complex.conj_re _
    · rw [Complex.conj_im, h, neg_zero]
  have hv := weakGrad_congr_ae (absolutelyContinuous_tilted hD.1) (weakGrad_conj hf) he
    (fun _ => ae_of_all _ fun _ => rfl)
  exact (weakGrad_unique_gibbs hH hD hv hf x).mono fun φ h => by
    have hh := congrArg Complex.im h
    rw [Complex.conj_im] at hh
    linarith

end Phi44.Proofs.TwoGrad
