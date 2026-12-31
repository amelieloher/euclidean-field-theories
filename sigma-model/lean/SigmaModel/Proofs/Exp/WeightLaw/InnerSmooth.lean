module

public import SigmaModel.Proofs.Exp.WeightLaw.InnerUniform

/-! Smoothness for arbitrary finite rotation families on the unmarked domain (L7087–7092). -/

public section

namespace SigmaModel.WeightLaw

open Classical IntegralBase DensityTransferBound GaussianCoordinates Filter Bg MeasureTheory
open scoped Topology

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Smoothness itself does not require the rotation directions to be normalized. -/
theorem inner_smooth (X₀ : StepOn ℝ n G G') (C : Finset (StepLabel G G'))
    (j : ℕ) (K γ g₀ g₁ M : ℝ) (hK : 1 ≤ K) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')
    (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef) :
    let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
      X.T,X.T',X.F,X.K⟩
    let B := X₀.selections.support C
    let m := StepOn.patternOf C
    let I := X₀.free B m
    SameGeometry X X₀ → InnerScales X g₀ g₁ → X.S.c₀ = Y.S.c₀ →
    ∀ e : ℝ, 0 ≤ e → e ≤ 1 → LawComparison X Y B m I K γ e → TestPackage X C M →
    (∀ l ∈ C, l.outs = ∅) →
    ∀ (choice : G' → Option Lattice), (∀ y k, choice y = some k → k ∈ X.g.block) →
    ∀ (η : Config (X.fixed B m) n) (V : Config G' n), X.GoodOutput C V →
    ∀ A : Fin j → G' → Skew n,
      ContDiffAt ℝ 8 (fun z =>
        (∫ Z, X.integrand B C (rotateSpins A z V) choice
          (X.sample B m (rotateSpins A z V) η Z) ∂X.noise n B m) -
        (∫ Z, X.integrand B C (rotateSpins A z V) choice
          (Y.sample B m (rotateSpins A z V) η Z) ∂Y.noise n B m)) 0 := by
  intro Y B m I hgeo hsc hc e he he' hLaw hTest hno choice hchoice η V hGood A
  have hB := selection_support_eq_of_scales X X₀ hgeo.grid hgeo.fine hgeo.coarse hgeo.blocks C
  change X.selections.support C = B at hB
  let A' := freezeDirections B A
  obtain ⟨u,hu,hA'⟩ := frozen_direction_bound B A
  obtain ⟨J,hJ,hrot⟩ := rotation_bounds n (max 1 (j*u)) (le_max_left _ _)
  obtain ⟨hv,hfr⟩ := hrot A' u hu (le_max_right _ _) hA' V
  obtain ⟨hDom,_⟩ := chart_package X C M hTest hsc.positive B hB I hLaw.free V hGood A'
    (good_germ X C V hGood j A') (Or.inl hno) choice hchoice η
  obtain ⟨D,hD,hdom⟩ := hDom
  let M' := max M D
  have hM' : 0 ≤ M' := hTest.nonneg.trans (le_max_left _ _)
  have hBase (v : I → Amb n) : jetNorm 8
      (fun y => stepTest X B m η I V A' (fun W => X.integrand B C W choice) y
        (heldRead (stepPoles X I V) (heldSites (physicalSites X B C) I)
          (stepFrames X I A' y) v)) 0 ≤ Real.exp 1*M' :=
    (Tools.jetAt_jetNorm_le (hdom.self_of_nhds v)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _))
  obtain ⟨N,hN,h⟩ := inner_law_uniform X₀ C j K γ g₀ g₁ J M' hK hγ hγ₁
    hg₀ hg₁ (zero_le_one.trans hJ) hM'
  obtain ⟨hs,_⟩ := h 𝕜 X O' S' a' hgeo hsc hc e he he' hLaw
    (hTest.mono (le_max_left _ _)) choice hchoice V η A' hGood hv hfr
    ⟨D,hD,hdom⟩ hBase
  have hlocal := inner_output_local X O' S' a' C M hTest
    (hsc.grid.choose_spec.lawful) hsc.coarse B hB choice hchoice η
  apply hs.congr_of_eventuallyEq
  filter_upwards [] with z
  apply hlocal
  intro y hy
  change y ∈ B at hy
  simp only [rotateSpins,A',freezeDirections,ite_eq_left hy]

end SigmaModel.WeightLaw
