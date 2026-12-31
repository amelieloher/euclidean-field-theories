module

public import Phi44.Statements.S8a.Interp
import Phi44.Proofs.S8b.Zstep.JetAlgebra
import Phi44.Proofs.S8b.Zstep.Interpolation

/-! # The factors of the differentiated interpolation (paper lines 2221–2227) -/

open MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

private theorem zstep_mulVec_smooth {ι : Type*} [Fintype ι]
    (A : Matrix ι (TorusSite N) ℝ) (i : ι) :
    ContDiff ℝ 2 (fun φ : TorusField N => (A *ᵥ φ) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun x _ => contDiff_const.mul (contDiff_apply ℝ ℝ x)

private theorem zstep_quad_smooth (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    ContDiff ℝ 2 (fun φ : TorusField N => 1 / 2 * (φ ⬝ᵥ (A *ᵥ φ))) := by
  simp only [dotProduct]
  exact contDiff_const.mul (ContDiff.sum fun x _ => (contDiff_apply ℝ ℝ x).mul
    (zstep_mulVec_smooth A x))

private theorem zstep_quartic_smooth {ν t g : ℝ} :
    ContDiff ℝ 2 (quarticPart b m N ν t g) := by
  let J := condMean b 0 m N ν t
  change ContDiff ℝ 2 (fun φ : TorusField N => ν ^ 2 * g / 4 * ∑ x,
    ((J *ᵥ φ) x ^ 4 - 6 * levelZeroCov b m N ν t x x * (J *ᵥ φ) x ^ 2))
  exact contDiff_const.mul (ContDiff.sum fun x _ =>
    ((zstep_mulVec_smooth J x).pow 4).sub (contDiff_const.mul ((zstep_mulVec_smooth J x).pow 2)))

/-- The quadratic and quartic factors are smooth, as are the perturbation
and its quadratic-plus-remainder part. -/
public theorem zstep_perturbation_smooth {ν t g : ℝ} {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 2 (massQuad b m N ν t) ∧ ContDiff ℝ 2 (quarticPart b m N ν t g) ∧
    ContDiff ℝ 2 (stepV b m N ν t H) ∧
    ContDiff ℝ 2 (fun φ => stepV b m N ν t H φ - quarticPart b m N ν t g φ) := by
  have h₄ := zstep_quartic_smooth (b := b) (N := N) (m := m) (ν := ν) (t := t) (g := g)
  have hV : ContDiff ℝ 2 (stepV b m N ν t H) :=
    (hH.sub contDiff_const).sub (zstep_quad_smooth ((refCov b m N ν t)⁻¹))
  exact ⟨zstep_quad_smooth (refInvDerivT b m N ν t), h₄, hV, hV.sub h₄⟩

/-- The factor left after removing the quartic term has strength
`C (|r| + K' g²)`, using both nonquartic bounds of Lemma 8.8. -/
public theorem zstep_nonquartic_bound {ν t g r ϱ C K' : ℝ} {H : TorusField N → ℝ}
    (hH : ContDiff ℝ 2 H)
    (h₂ : ∀ i ∈ ({1, 2} : Finset ℕ),
      DerivBound ϱ i (fun φ => ν * r * massQuad b m N ν t φ) (C * |r|))
    (hR : ∀ i ∈ ({1, 2} : Finset ℕ),
      DerivBound ϱ i (stepVr b m N ν t r g H) (C * K' * g ^ 2)) :
    ∀ i ∈ ({1, 2} : Finset ℕ),
      DerivBound ϱ i (fun φ => stepV b m N ν t H φ - quarticPart b m N ν t g φ)
        (C * (|r| + K' * g ^ 2)) := by
  obtain ⟨hQ, h₄, hV, _⟩ := zstep_perturbation_smooth (b := b) (m := m) (ν := ν) (t := t) (g := g) hH
  let V₂ (φ : TorusField N) := ν * r * massQuad b m N ν t φ
  have hV₂ : ContDiff ℝ 2 V₂ := contDiff_const.mul hQ
  have hform : (fun φ => stepV b m N ν t H φ - quarticPart b m N ν t g φ) =
      fun φ => V₂ φ + stepVr b m N ν t r g H φ := by
    funext φ
    rw [zstep_stepV_split (r := r) (gm := g)]
    unfold V₂
    ring
  have hformR : stepVr b m N ν t r g H =
      fun φ => stepV b m N ν t H φ - quarticPart b m N ν t g φ - V₂ φ := by
    funext φ
    rw [congrFun hform φ]
    ring
  have hVr : ContDiff ℝ 2 (stepVr b m N ν t r g H) := hformR ▸ (hV.sub h₄).sub hV₂
  intro i hi
  have hik : (i : WithTop ℕ∞) ≤ 2 := by
    have hi : i = 1 ∨ i = 2 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
    rcases hi with rfl | rfl <;> norm_num
  have h := zstep_jet_add (hV₂.of_le hik) (hVr.of_le hik) (h₂ i hi) (hR i hi)
  rw [hform]
  convert h using 1
  ring

end Phi44.Proofs
