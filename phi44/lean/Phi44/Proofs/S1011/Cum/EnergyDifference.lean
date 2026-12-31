module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S1011.Cum.QuadraticBound
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepCCont.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-!
# Assembling the derivatives of the matched energy difference

The precision, Wick quartic and two remainders of Lemma 11.7,
paper lines 3694–3702.
-/

public section

open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

variable {b n n' N : ℕ} [NeZero b] [NeZero N] {ν ν' t g g' : ℝ}

private theorem refQuad_smooth (M : Matrix (TorusSite N) (TorusSite N) ℝ) :
    ContDiff ℝ ∞ (fun x : TorusField N => 1 / 2 * (x ⬝ᵥ (M *ᵥ x))) := by
  have h (u : TorusSite N) : ContDiff ℝ ∞ (fun x : TorusField N => x u * (M *ᵥ x) u) :=
    (ContinuousLinearMap.proj u).contDiff.mul
      ((ContinuousLinearMap.proj u).comp M.mulVecLin.toContinuousLinearMap).contDiff
  exact contDiff_const.mul (ContDiff.sum fun u _ => h u)

/-- The derivative envelopes for the precision, Wick quartic and
remainders add on the common side of the two tori. -/
theorem energy_difference_derivBounds (HA HB : TorusField N → ℝ)
    (hHA : ContDiff ℝ ∞ HA) (hHB : ContDiff ℝ ∞ HB)
    (hCA : (refCov b n N ν t).PosDef) (hCB : (refCov b n' N ν' t).PosDef)
    {r ρ a d₁ d₂ e₁ e₂ : ℝ} (hr : ρ ≤ r) (ha : 0 ≤ a) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hquad : ∀ x y, |(refCov b n N ν t)⁻¹ x y - (refCov b n' N ν' t)⁻¹ x y| ≤
      a * Real.exp (-r * torusDist x y))
    (hquartic₁ : DerivBound ρ 1 (fun x => quarticPart b n N ν t g x - quarticPart b n' N ν' t g' x) d₁)
    (hquartic₂ : DerivBound ρ 2 (fun x => quarticPart b n N ν t g x - quarticPart b n' N ν' t g' x) d₂)
    (hrem₁ : ∀ k ∈ ({1, 2} : Set ℕ), DerivBound r k (expandRemainder b n N ν t g HA) e₁)
    (hrem₂ : ∀ k ∈ ({1, 2} : Set ℕ), DerivBound r k (expandRemainder b n' N ν' t g' HB) e₂) :
    DerivBound ρ 1 (fun x => HA x - HB x) ((a + d₁) + (e₁ + e₂)) ∧
    DerivBound ρ 2 (fun x => HA x - HB x) ((a + d₂) + (e₁ + e₂)) := by
  let A := (refCov b n N ν t)⁻¹
  let B := (refCov b n' N ν' t)⁻¹
  let F : TorusField N → ℝ := fun x => 1 / 2 * (x ⬝ᵥ ((A - B) *ᵥ x))
  let G : TorusField N → ℝ := fun x => quarticPart b n N ν t g x - quarticPart b n' N ν' t g' x
  let R := expandRemainder b n N ν t g HA
  let R' := expandRemainder b n' N ν' t g' HB
  have hS : (A - B)ᵀ = A - B := by
    change ((refCov b n N ν t)⁻¹ - (refCov b n' N ν' t)⁻¹)ᵀ = _
    rw [Matrix.transpose_sub, hCA.inv.isHermitian.isSymm.eq, hCB.inv.isHermitian.isSymm.eq]
  have hAs := refQuad_smooth A
  have hBs := refQuad_smooth B
  have hFs : ContDiff ℝ ∞ F := refQuad_smooth (A - B)
  have hP := stepCCont_quartic_smooth (b := b) (m := n) (N := N) (ν := ν) (t := t) (g := g)
  have hP' := stepCCont_quartic_smooth (b := b) (m := n') (N := N) (ν := ν') (t := t) (g := g')
  have hGs : ContDiff ℝ ∞ G := hP.sub hP'
  have hRs : ContDiff ℝ ∞ R := ((hHA.sub contDiff_const).sub hAs).sub hP
  have hR's : ContDiff ℝ ∞ R' := ((hHB.sub contDiff_const).sub hBs).sub hP'
  have he : (fun x => HA x - HB x) =
      fun x => (F x + G x) + (R x - R' x) + (HA 0 - HB 0) := by
    funext x
    simp only [F, G, R, R', expandRemainder, refQuad, Matrix.sub_mulVec, dotProduct_sub, A, B]
    ring
  obtain ⟨hF₁, hF₂⟩ := quadratic_derivBounds (A - B) hS hr ha hquad
  have hw (k : ℕ) (hk : k ∈ ({1, 2} : Set ℕ)) (d : ℝ) (hD : DerivBound ρ k G d)
      (hF : DerivBound ρ k F a) :
      DerivBound ρ k (fun x => HA x - HB x) ((a + d) + (e₁ + e₂)) := by
    have hk₀ : k ≠ 0 := by
      rcases hk with h | h <;> simp_all
    have hFk := contDiff_infty.mp hFs k
    have hGk := contDiff_infty.mp hGs k
    have hRk := contDiff_infty.mp hRs k
    have hR'k := contDiff_infty.mp hR's k
    have hR₁ := stepA_derivBound_mono (hrem₁ k hk) le_rfl he₁ hr
    have hR₂ := stepA_derivBound_mono (hrem₂ k hk) le_rfl he₂ hr
    intro x ys
    have hsplit : derivEntry k (fun x => HA x - HB x) x ys =
        (derivEntry k F x ys + derivEntry k G x ys) +
        (derivEntry k R x ys - derivEntry k R' x ys) := by
      rw [he]
      unfold derivEntry
      rw [fun_iteratedFDeriv_add_apply ((hFk.add hGk).add (hRk.sub hR'k)).contDiffAt contDiffAt_const,
        iteratedFDeriv_const_of_ne hk₀, Pi.zero_apply, add_zero,
        fun_iteratedFDeriv_add_apply (hFk.add hGk).contDiffAt (hRk.sub hR'k).contDiffAt,
        fun_iteratedFDeriv_add_apply hFk.contDiffAt hGk.contDiffAt,
        fun_iteratedFDeriv_sub_apply hRk.contDiffAt hR'k.contDiffAt]
      rfl
    rw [hsplit, add_mul, add_mul, add_mul]
    exact (abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add (hF x ys) (hD x ys)))
      ((abs_sub _ _).trans (add_le_add (hR₁ x ys) (hR₂ x ys))))
  exact ⟨hw 1 (by simp) d₁ hquartic₁ hF₁, hw 2 (by simp) d₂ hquartic₂ hF₂⟩

end Phi44.Proofs.Cum
