module

public import Phi44Eps.Defs.Core.FreeState
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.Signs.Normalisation

/-!
# The parameter `b` of the Ising model

Paper `paper/phi44eps.tex`, lines 756, 772 and 2383–2387. "In the Ising model `Q(0)` does not matter": the law does not read the diagonal of the interaction (`freeState_congr_offDiag`). "The weight of `σ` is
`exp((b/2)⟨σ,J_Rσ⟩)` up to a constant, and `χ_R` contains the factor `b`": the two-point function divided by `b` depends only on `b J` off the diagonal (`twoPoint_scale`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionMass

variable {b b' : ℝ} {J J' : Site → ℝ}

private theorem kernelMatrix_congr {c c' : ℝ} (h : ∀ x, x ≠ 0 → c' * J' x = c * J x) (Λ : Finset Site) (x y : Λ) (hxy : x ≠ y) :
    (c' • kernelMatrix J' Λ) x y = (c • kernelMatrix J Λ) x y := h _ (sub_ne_zero.2 fun e => hxy (Subtype.ext e))

theorem freeState_congr_offDiag (hb : 0 < b) (h : ∀ x, x ≠ 0 → J' x = J x) : freeState ⊤ b J' 0 = freeState ⊤ b J 0 := by
  have h1 : boxLawFinite ⊤ b J' 0 = boxLawFinite ⊤ b J 0 := funext fun n => Subtype.ext (by
    have h2 := (isingNormalisation (box n) b hb (kernelMatrix J (box n)) fun x => (0 : Field) x).1 (kernelMatrix J' (box n)) fun x y hxy =>
      h _ (sub_ne_zero.2 fun e => hxy (Subtype.ext e))
    simp only [boxLawFinite, boxLaw, finiteLaw, h2])
  rw [freeState, freeState, h1]

/-- The two-point function of the finite Ising model is `b` times that of the signs with the matrix `b J`. -/
private theorem pairMoment_signs {X : Type} [Fintype X] (hb : 0 < b) (J : Matrix X X ℝ) (x y : X) :
    pairMoment (ferroLaw ⊤ b J 0) x y = b * pairMoment (ferroLaw ⊤ 1 (b • J) 0) x y := by
  have h := (isingNormalisation X b hb J 0).2
  rw [smul_zero] at h
  rw [h, pairMoment, integral_map (by fun_prop : Measurable fun (σ : X → ℝ) x => √b * σ x).aemeasurable (by fun_prop : Measurable fun φ : X → ℝ => φ x * φ y).aestronglyMeasurable, pairMoment, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change √b * σ x * (√b * σ y) = b * (σ x * σ y)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hb.le]

theorem twoPoint_scale (hb : 0 < b) (hb' : 0 < b') (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (h : ∀ x, x ≠ 0 → b' * J' x = b * J x) (z : Site) :
    b * twoPoint (freeState ⊤ b' J' 0) z = b' * twoPoint (freeState ⊤ b J 0) z := by
  have h1 := (FreeInequalities.tendsto_pairMoment (g := ⊤) ⟨ENNReal.zero_lt_top, fun _ => hb'⟩ hJ' 0 z).const_mul b
  have h2 := (FreeInequalities.tendsto_pairMoment (g := ⊤) ⟨ENNReal.zero_lt_top, fun _ => hb⟩ hJ 0 z).const_mul b'
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop {0, z}] with Λ hΛ
  have m0 : (0 : Site) ∈ Λ := hΛ (by simp)
  have mz : z ∈ Λ := hΛ (by simp)
  obtain ⟨r, hr⟩ := FreeInequalities.exists_retract m0
  rw [FreeInequalities.pairMoment_boxLaw _ _ _ hr m0 mz, FreeInequalities.pairMoment_boxLaw _ _ _ hr m0 mz, pairMoment_signs hb, pairMoment_signs hb',
    (isingNormalisation Λ 1 one_pos (b • kernelMatrix J Λ) 0).1 (b' • kernelMatrix J' Λ) (kernelMatrix_congr h Λ)]
  ring

end Phi44Eps.Proofs.InsertionMass
