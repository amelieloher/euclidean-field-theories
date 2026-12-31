module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Second derivatives through a retraction, without differentiability

A general calculus lemma used for the pole jets of `ReferenceRatioEstimate` (P2:L2999). Let `χ`
be a chart with a local left inverse `π`, and let `G` be invariant under `χ ∘ π` and under
linear maps that carry `χ (π y)` back to `y`. Then the second derivative of `G ∘ χ` at zero is
the second derivative of `G` at `χ 0`, provided the first derivative of `G` kills the second
derivative of `χ`. Nothing is assumed about the differentiability of `G`: where one side is not
differentiable, neither is the other, and both second derivatives are zero.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.ReferenceRatioEstimate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem fderiv_fderiv_retraction (G : H → M) (χ : E → H) (π : H → E) (p : H) (hχ0 : χ 0 = p)
    (hχ : ContDiffAt ℝ 2 χ 0) (hπ : ContDiffAt ℝ 2 π p)
    (hπχ : ∀ᶠ u in 𝓝 (0 : E), π (χ u) = u) (hG : ∀ᶠ y in 𝓝 p, G y = G (χ (π y)))
    (hS : ∀ᶠ y in 𝓝 p, ∃ S : H →L[ℝ] H, G ∘ S = G ∧ S (χ (π y)) = y) (a b : E)
    (hrad : fderiv ℝ G p (fderiv ℝ (fderiv ℝ χ) 0 a b) = 0) :
    fderiv ℝ (fderiv ℝ (G ∘ χ)) 0 a b =
      fderiv ℝ (fderiv ℝ G) p (fderiv ℝ χ 0 a) (fderiv ℝ χ 0 b) := by
  obtain ⟨F, hF⟩ : ∃ F, F = G ∘ χ := ⟨_, rfl⟩
  rw [← hF]
  have hπ0 : π p = 0 := by rw [← hχ0]; exact hπχ.self_of_nhds
  have hχt : Tendsto χ (𝓝 0) (𝓝 p) := hχ0 ▸ hχ.continuousAt
  have hπt : Tendsto π (𝓝 p) (𝓝 0) := hπ0 ▸ hπ.continuousAt
  have hχev : ∀ᶠ u in 𝓝 (0 : E), ContDiffAt ℝ 2 χ u := hχ.eventually (by simp)
  have hπev : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 π y := hπ.eventually (by simp)
  have hGF : ∀ᶠ y in 𝓝 p, G =ᶠ[𝓝 y] F ∘ π := by
    refine Filter.Eventually.eventually_nhds ?_
    filter_upwards [hG] with y hy
    rw [hF]
    exact hy
  have hA : ∀ᶠ u in 𝓝 (0 : E),
      fderiv ℝ F u = (fderiv ℝ G (χ u)).comp (fderiv ℝ χ u) := by
    filter_upwards [hχev, hπχ, hχt.eventually hGF, hχt.eventually hπev] with u hu hinv hloc hp
    have hχd := hu.differentiableAt two_ne_zero
    by_cases h : DifferentiableAt ℝ G (χ u)
    · rw [hF]
      exact fderiv_comp u h hχd
    · have hFn : ¬ DifferentiableAt ℝ F u := by
        intro hFd
        refine h (DifferentiableAt.congr_of_eventuallyEq ?_ hloc)
        refine DifferentiableAt.comp (χ u) ?_ (hp.differentiableAt two_ne_zero)
        rwa [hinv]
      rw [fderiv_zero_of_not_differentiableAt hFn, fderiv_zero_of_not_differentiableAt h,
        ContinuousLinearMap.zero_comp]
  have hB : ∀ᶠ y in 𝓝 p, fderiv ℝ G y = (fderiv ℝ F (π y)).comp (fderiv ℝ π y) := by
    filter_upwards [hGF, hπev, hS, hπt.eventually hχev] with y hloc hp hSy hχy
    by_cases h : DifferentiableAt ℝ F (π y)
    · rw [hloc.fderiv_eq]
      exact fderiv_comp y h (hp.differentiableAt two_ne_zero)
    · have hGn : ¬ DifferentiableAt ℝ G y := by
        intro hGd
        obtain ⟨S, hGS, hSp⟩ := hSy
        have hGχ : DifferentiableAt ℝ G (χ (π y)) := by
          rw [← hGS]
          refine DifferentiableAt.comp _ ?_ S.differentiableAt
          rwa [hSp]
        exact h (hF ▸ hGχ.comp (π y) (hχy.differentiableAt two_ne_zero))
      rw [fderiv_zero_of_not_differentiableAt hGn, fderiv_zero_of_not_differentiableAt h,
        ContinuousLinearMap.zero_comp]
  have hχd2 : DifferentiableAt ℝ (fderiv ℝ χ) 0 :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hχd : DifferentiableAt ℝ χ 0 := hχ.differentiableAt two_ne_zero
  have hiff : DifferentiableAt ℝ (fderiv ℝ F) 0 ↔ DifferentiableAt ℝ (fderiv ℝ G) p := by
    constructor
    · intro h
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hB
      have hDπ : DifferentiableAt ℝ (fderiv ℝ π) p :=
        (hπ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      refine DifferentiableAt.clm_comp ?_ hDπ
      refine DifferentiableAt.comp p ?_ (hπ.differentiableAt two_ne_zero)
      rwa [hπ0]
    · intro h
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hA
      refine DifferentiableAt.clm_comp ?_ hχd2
      refine DifferentiableAt.comp 0 ?_ hχd
      rwa [hχ0]
  by_cases h : DifferentiableAt ℝ (fderiv ℝ G) p
  · have h' : DifferentiableAt ℝ (fderiv ℝ G) (χ 0) := by rwa [hχ0]
    have hd := (h'.hasFDerivAt.comp 0 hχd.hasFDerivAt).clm_comp hχd2.hasFDerivAt
    rw [Filter.EventuallyEq.fderiv_eq hA]
    change fderiv ℝ (fun y => ((fderiv ℝ G ∘ χ) y).comp (fderiv ℝ χ y)) 0 a b = _
    rw [hd.fderiv]
    change fderiv ℝ G (χ 0) (fderiv ℝ (fderiv ℝ χ) 0 a b) +
      fderiv ℝ (fderiv ℝ G) (χ 0) (fderiv ℝ χ 0 a) (fderiv ℝ χ 0 b) = _
    rw [hχ0, hrad, zero_add]
  · rw [fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt (mt hiff.1 h)]
    rfl

/-- A function invariant under the scalings `x ↦ (1 + s r x) x` of a family has a derivative
that kills the radial directions. -/
theorem fderiv_radial_eq_zero {X V : Type*} [Fintype X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (G : (X → V) → M)
    (hG : ∀ (z : X → V) (c : X → ℝ), (∀ x, 0 < c x) → G (fun x => c x • z x) = G z)
    (p : X → V) (r : X → ℝ) : fderiv ℝ G p (fun x => r x • p x) = 0 := by
  by_cases h : DifferentiableAt ℝ G p
  · obtain ⟨q, hq⟩ : ∃ q : X → V, q = fun x => r x • p x := ⟨_, rfl⟩
    rw [← hq]
    have h1 : HasDerivAt (fun s : ℝ => p + s • q) q 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
      rw [one_smul] at h
      exact h
    have h2 : HasDerivAt (fun s : ℝ => G (p + s • q)) (fderiv ℝ G p q) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h1
      simpa using h.hasFDerivAt
    have h3 : (fun s : ℝ => G (p + s • q)) =ᶠ[𝓝 0] fun _ => G p := by
      have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, 0 < 1 + s * r x := by
        refine eventually_all.2 fun x => ?_
        have : Tendsto (fun s : ℝ => 1 + s * r x) (𝓝 0) (𝓝 (1 + 0 * r x)) :=
          (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
        exact this.eventually_const_lt (by norm_num)
      filter_upwards [hpos] with s hs
      have he : p + s • q = fun x => (1 + s * r x) • p x := by
        funext x
        rw [hq]
        change p x + s • (r x • p x) = (1 + s * r x) • p x
        rw [add_smul, one_smul, smul_smul]
      rw [he]
      exact hG p _ hs
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (G p)).congr_of_eventuallyEq h3)
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

end SigmaModel.ReferenceRatioEstimate
