module

public import Phi44.Defs.S12.Tuned
public import Phi44.Proofs.S7.Ref.Form
import Phi44.Proofs.S12.Testing.Calculus

/-! A translation with phase away from one in the spin sector,
as used in Lemma 13.4, lines 4605 and 4619. -/

open MeasureTheory
open scoped ComplexConjugate

namespace Phi44.Proofs.Source

/-- Testing against a sector vector converts a translation difference
of the test into multiplication by the phase difference. -/
public theorem sector_pairing_translation {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {R F : TorusField N → ℂ}
    (hR : MemLp R 2 μ) (hF : MemLp F 2 μ) (p a : TorusSite N)
    (hSector : InSector μ p R)
    (hT : MeasurePreserving (torusShiftField a) μ μ) :
    l2Inner μ R (F - F ∘ torusShiftField a) =
      (1 - formWave p a) * l2Inner μ R F := by
  let ζ := formWave p a
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) (Equiv.addRight a)
  have he : ⇑e = torusShiftField a := by
    funext φ x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
    change φ (x + -a) = φ (x - a)
    rw [sub_eq_add_neg]
  have hp : MeasurePreserving e μ μ := he.symm ▸ hT
  have hcomp : MemLp (F ∘ torusShiftField a) 2 μ := hF.comp_measurePreserving hT
  have hζnorm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ : ζ * conj ζ = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζnorm, one_pow, Complex.ofReal_one]
  have hpair : l2Inner μ R F = conj ζ * l2Inner μ R (F ∘ torusShiftField a) := by
    unfold l2Inner
    rw [← hp.integral_comp' (fun x => conj (R x) * F x), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hSector a] with φ hφ
    change R (torusShiftField a φ) = ζ * R φ at hφ
    simp only [Function.comp_apply, he, hφ, map_mul, mul_assoc]
  have hpair' : l2Inner μ R (F ∘ torusShiftField a) = ζ * l2Inner μ R F := by
    rw [hpair, ← mul_assoc, hζ, one_mul]
  rw [S12Testing.scalar_sub hR hF hcomp, hpair', sub_mul, one_mul]

end Phi44.Proofs.Source
