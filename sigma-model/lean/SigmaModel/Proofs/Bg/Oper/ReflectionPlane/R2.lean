module

public import SigmaModel.Statements.Bg.Oper.ReflectionPositivity
import SigmaModel.Proofs.Bg.Oper.ReflectionPlane.Plane
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reflection forms for real half-local tests

`ReflectionPlaneForm` identifies the site form and the unit-translate pairing
of L285–L291 with the respective site and bond forms at L6599.

-/

public section

open MeasureTheory

namespace SigmaModel.Bg

open ReflectionPositivity

private theorem planeForm_of_local {n : ℕ} (hn : 0 < n)
    (μ : Measure (Config (Site 0 0) n)) (k : ℕ)
    (A : Finset (Site 0 0)) (F : Config (Site 0 0) n → ℝ) (hF : Measurable F) (C : ℝ)
    (hC : ∀ q, |F q| ≤ C) (hA : DependsOn F (A : Set (Site 0 0))) :
    ∃ G : Config A n → ℂ, Measurable G ∧ (∀ q, ‖G q‖ ≤ C) ∧
      (planeForm μ k A G).re = ∫ q, F (fun x => q (planeReflect k x)) * F q ∂μ := by
  classical
  let spin : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  let extend (p : Config A n) (x : Site 0 0) := if h : x ∈ A then p ⟨x, h⟩ else spin
  have hext : Measurable extend := by
    refine Measurable.of_eval fun x => ?_
    by_cases h : x ∈ A
    · simpa [extend, h] using measurable_pi_apply (⟨x, h⟩ : A)
    · simp [extend, h]
  have hval (q : Config (Site 0 0) n) : F (extend fun x => q x) = F q :=
    hA fun x hx => by
      have hx' : x ∈ A := hx
      simp [extend, hx']
  refine ⟨fun p => (F (extend p) : ℂ), Complex.measurable_ofReal.comp (hF.comp hext),
    fun p => by simpa using hC (extend p), ?_⟩
  have heq (q : Config (Site 0 0) n) :
      star ((F (extend fun x : A => q (planeReflect k x)) : ℂ)) *
        (F (extend fun x : A => q x) : ℂ) =
      ((F (fun x => q (planeReflect k x)) * F q : ℝ) : ℂ) := by
    rw [hval q, hval (fun x => q (planeReflect k x))]
    simp
  simp only [planeForm, heq, integral_complex_ofReal, Complex.ofReal_re]

private theorem shift_reflected_bond {n : ℕ} (q : Config (Site 0 0) n) :
    shiftOne (fun x => q (planeReflect 1 x)) = reflect q := by
  funext x
  simp [planeReflect, reflect, shiftOne]

theorem ReflectionPlaneForm.proof : ReflectionPlaneForm.Stmt := by
  classical
  intro n β hn hβ R _ hR hE μ _ hμ F ⟨hF, ⟨C, hC⟩, A, hA, hdep⟩
  constructor
  · obtain ⟨G, hG, hbound, heq⟩ := planeForm_of_local hn μ 0 A F hF C hC hdep
    have hp := (ReflectionPlane.proof n β hn hβ R hR hE μ hμ 0 (by decide)
      A (fun x hx => hA x hx) G C hG hbound).1
    have hreflect (q : Config (Site 0 0) n) :
        (fun x => q (planeReflect 0 x)) = reflect q := by
      funext x
      simp [planeReflect, reflect]
    simpa only [heq, hreflect, reflForm] using hp
  · let B := A.image fun x : Site 0 0 => ((x.1 + 1, x.2) : Site 0 0)
    have hshift : Measurable (shiftOne : Config (Site 0 0) n → Config (Site 0 0) n) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    obtain ⟨G, hG, hbound, heq⟩ := planeForm_of_local hn μ 1 B (fun q => F (shiftOne q))
      (hF.comp hshift) C (fun q => hC (shiftOne q)) (fun q r hqr => hdep fun x hx =>
        hqr _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
    have hB : PlaneTest 1 B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have h0 : (0 : ℤ) ≤ coordInt y.1 := hA y hy
      change (1 : ℤ) ≤ coordInt y.1 + 1
      omega
    have hp := (ReflectionPlane.proof n β hn hβ R hR hE μ hμ 1 le_rfl B hB G C hG hbound).1
    simpa only [heq, shift_reflected_bond, reflForm] using hp

end SigmaModel.Bg
