module

public import SigmaModel.Proofs.Spin.Cutoff.Closed.SpinCutoff
public import SigmaModel.Proofs.Bg.Sphere.Calculus.SpinExtension
public import SigmaModel.Proofs.Spin.Contraction.SiteDerivative
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-!
# A global extension of the source used in the derivative formula

L3406–L3416. The source cutoff is smooth near the full spin space.
Extend it to an ambient function with exactly the same differentials
at the sphere product.
-/

public section

namespace SigmaModel.SpinContraction

open Bg
open scoped ENNReal Topology

/-- Smooth ambient extension of the weighted test with its given uniform site bounds. -/
theorem cutoff_extension (n l m : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l) (J : ℝ) (hJ : 1 ≤ J) :
    ∃ (C b₀ : ℝ) (K : ℕ), 0 < C ∧ 1 < b₀ ∧
      ∀ (b : ℝ), b₀ ≤ b → ∀ o : Lattice,
      let S := spinWindow o (spinRadius 1 b)
      ∀ (x : S), x.1 = o →
      ∀ f : (S → Amb n) → Tensor n l, SpinTestNear b f → SpinEquivariant f →
      (∀ e : Sph n, f (fun _ => e) = 0) →
      let f₀ := fun q => spinChordCutoff (descendingCutoff 1 2) b q • f q
      let N := spinSemi x b J m f
      ∃ F : (S → Amb n) → Tensor n l, ContDiff ℝ 1 F ∧
        (∀ q : Config S n, F =ᶠ[𝓝 (ambientConfig q)] f₀) ∧
        ∀ q : Config S n,
          ENNReal.ofReal ‖F (ambientConfig q)‖ +
            ENNReal.ofReal (spinNoise b) * ∑ y, spinSiteDeriv F q y ≤
            ENNReal.ofReal (C * (1 + Real.log b) ^ K) * N := by
  obtain ⟨_, _, hχ⟩ := Bg.RescaledCutoff.proof 1
  obtain ⟨hs, hr, hone, hz, _⟩ := hχ 1 2 (by norm_num)
  obtain ⟨C, b₀, K, hC, hb₀, H⟩ :=
    SpinCutoff.proof n l m hn hl _ hs hr hone hz J hJ
  refine ⟨C, b₀, K, hC, hb₀, ?_⟩
  intro b hb o S x hx f hf heq hzero f₀ N
  obtain ⟨⟨U, hU, hFU, hmem⟩, hbnd⟩ := H b hb o x hx f hf heq hzero
  obtain ⟨F, hF, hEq⟩ := Bg.SpinExtension.proof n 1 U f₀ hU hmem hFU
  refine ⟨F, hF, hEq, fun q => ?_⟩
  have hv := (hEq q).eq_of_nhds
  have hd (y : S) : spinSiteDeriv F q y = spinSiteDeriv f₀ q y := by
    unfold spinSiteDeriv
    simp only [(hEq q).fderiv_eq (𝕜 := ℝ)]
  simp only [hv, hd]
  exact hbnd q

end SigmaModel.SpinContraction
