module

public import Mathlib.MeasureTheory.Constructions.Pi
import Phi44Eps.Proofs.Foundations.OrderedCoupling.Sites

/-!
# Ordered couplings on a finite set of sites

`exists_orderedCoupling_pi` is `exists_orderedCoupling_fin` for `X → ℝ` with a finite set `X` in place of `Fin n` (for `OrderedCoupling.Stmt`, paper `paper/phi44eps.tex`, line 6119).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

/-- **The ordered coupling on `ℝ^X`**, for a family of positive weights that satisfy the condition of the four functions theorem for every ordered pair of parameters. -/
theorem exists_orderedCoupling_pi (X : Type) [Fintype X] (ρ : Measure ℝ) [SigmaFinite ρ] (hρ : ρ ≠ 0) (H : Type) [Preorder H] [MeasurableSpace H]
    (w : H → (X → ℝ) → ℝ≥0∞) (hm : Measurable fun p : H × (X → ℝ) => w p.1 p.2) (h0 : ∀ h φ, w h φ ≠ 0)
    (hd : ∀ h, ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ x, G x ≠ ⊤) ∧ ∫⁻ x, G x ∂ρ ≠ ⊤ ∧ ∀ φ, w h φ ≤ ∏ i, G (φ i))
    (hs : ∀ h h', h ≤ h' → ∀ φ ψ, w h φ * w h' ψ ≤ w h (φ ⊓ ψ) * w h' (φ ⊔ ψ)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (T : H → Ω → X → ℝ), IsProbabilityMeasure P ∧
      Measurable (fun p : H × Ω => T p.1 p.2) ∧
      (∀ h (f : (X → ℝ) → ℝ≥0∞), Measurable f →
        (∫⁻ ω, f (T h ω) ∂P) * ∫⁻ φ, w h φ ∂Measure.pi (fun _ => ρ) = ∫⁻ φ, f φ * w h φ ∂Measure.pi (fun _ => ρ)) ∧
      ∀ ω h h', h ≤ h' → T h ω ≤ T h' ω := by
  let j := (Fintype.equivFin X).symm
  obtain ⟨e, he, hev⟩ : ∃ e : (Fin (Fintype.card X) → ℝ) → X → ℝ,
      MeasurePreserving e (Measure.pi fun _ => ρ) (Measure.pi fun _ => ρ) ∧ ∀ x i, e x i = x (j.symm i) :=
    ⟨MeasurableEquiv.piCongrLeft (fun _ : X => ℝ) j, measurePreserving_piCongrLeft (fun _ => ρ) j, fun x i => by
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]⟩
  have hinf (x y) : e (x ⊓ y) = e x ⊓ e y := by
    funext i
    simp only [hev, Pi.inf_apply]
  have hsup (x y) : e (x ⊔ y) = e x ⊔ e y := by
    funext i
    simp only [hev, Pi.sup_apply]
  have hwh (h : H) : Measurable (w h) := hm.comp measurable_prodMk_left
  obtain ⟨Ω, _, P, T, hP, hTm, hTl, hTo⟩ := exists_orderedCoupling_fin ρ hρ (Fintype.card X) H (fun h x => w h (e x))
    (hm.comp (measurable_fst.prodMk (he.measurable.comp measurable_snd))) (fun h x => h0 h _)
    (fun h => by
      obtain ⟨G, hG, hG', hi, hle⟩ := hd h
      refine ⟨1, G, ENNReal.one_ne_top, hG, hG', hi, fun x => (hle (e x)).trans_eq ?_⟩
      simp only [hev, one_mul]
      exact Equiv.prod_comp j.symm fun i => G (x i))
    (fun h h' hh x y => by simpa only [hinf, hsup] using hs h h' hh (e x) (e y))
  refine ⟨Ω, inferInstance, P, fun h ω => e (T h ω), hP, he.measurable.comp hTm, fun h f hf => ?_, fun ω h h' hh i => ?_⟩
  · have key := hTl h (fun x => f (e x)) (hf.comp he.measurable)
    rwa [he.lintegral_comp (hwh h), he.lintegral_comp (f := fun φ => f φ * w h φ) (hf.mul (hwh h))] at key
  · simp only [hev]
    exact hTo ω h h' hh _

end Phi44Eps.Proofs
