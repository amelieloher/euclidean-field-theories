module

public import SigmaModel.Proofs.Step.Tail.UniformInputs
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.Region.Scales
public import SigmaModel.Proofs.Step.Orbit.PlaneRegular

/-! Common covariance and read-scale hypotheses of the retained calculation,
LowWindowRetainedBound, L2028–L2048. -/

public section

namespace SigmaModel.WindowRetained

structure PlaneGaussianInputs (n : ℕ) (X₀ : StepData) (K : ℝ) : Prop where
  read : ExpRegion.ReadScales X₀
  cap : 3*X₀.Kc*X₀.u ≤ 1/8
  threshold : X₀.u' ≤ 1/8
  entry : ∀ B x y, |(X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).covK B ∅ x y| ≤ K
  psd : ∀ B, ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).matC B ∅).PosSemidef

theorem PlaneGaussianInputs.mono {n : ℕ} {X₀ : StepData} {K K' : ℝ}
    (h : PlaneGaussianInputs n X₀ K) (hle : K ≤ K') : PlaneGaussianInputs n X₀ K' :=
  ⟨h.read,h.cap,h.threshold,fun B x y => (h.entry B x y).trans hle,h.psd⟩

theorem uniform_plane_gaussian (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => 0 < X.M → PlaneGaussianInputs n X K := by
  have hn' : 2 ≤ n := by omega
  have h := StepTail.tail_common_inputs LargeStep.proof n Cl hn hCl
  have hV : Uniformly n Cl fun _ K X₀ => 0 < X₀.M →
      X₀.u' ≤ 1/8 ∧ 3*X₀.Kc*X₀.u ≤ 1/8 ∧
      ∀ B x y, |(X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).covK B ∅ x y| ≤ K := by
    refine Uniformly.mono hn' h ?_
    intro m K X₀ hK hnorm H hM
    let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
    have hReg := Orbit.onPlane_zero_regular (𝕜 := ℝ) (n := n) X₀ (r := 8)
      le_rfl hM K true
    have H' := (H ℝ Lattice Lattice X 8 0 0 rfl hReg).2
    obtain ⟨_,_,_,_,_,_,_,hu,_,hcap,hcov⟩ := H'
    exact ⟨hu,hcap,fun B x y => (hcov B ∅).1 x y⟩
  have hR : Uniformly n Cl fun _ _ X₀ => 0 < X₀.M → ExpRegion.ReadScales X₀ := by
    refine Uniformly.mono hn' (ExpRegion.readScales_uniform LargeStep.proof n Cl hn hCl) ?_
    intro m K X₀ hK hnorm H hM
    exact H ℝ Lattice Lattice (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) 8 0 0 rfl
      (Orbit.onPlane_zero_regular X₀ le_rfl hM K true)
  have hPsd : Uniformly n Cl fun _ _ X₀ => 0 < X₀.M → ∀ B,
      ((X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).matC B ∅).PosSemidef := by
    refine Uniformly.mono hn' (ExpRegion.covariance_uniform n Cl hn hCl) ?_
    intro m K X₀ hK hnorm H hM B
    let e : Sph n := ⟨EuclideanSpace.single (⟨0,by omega⟩ : Fin n) 1,by simp⟩
    let V : Config Lattice n := fun _ => e
    exact H ℝ Lattice Lattice (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) 8 0 0 rfl
      (Orbit.onPlane_zero_regular X₀ le_rfl hM K true) V B ∅
  have hVR := Uniformly.and hn' hV hR (by
    intro m m' K K' X hnorm hm hK hKK h hM
    exact ⟨(h hM).1,(h hM).2.1,fun B x y => ((h hM).2.2 B x y).trans hKK⟩)
    (by unfold IsMonotoneBound; intros; assumption)
  have hAll := Uniformly.and hn' hVR hPsd (by
    intro m m' K K' X hnorm hm hK hKK h
    exact ⟨fun hM => ⟨(h.1 hM).1,(h.1 hM).2.1,
      fun B x y => ((h.1 hM).2.2 B x y).trans hKK⟩,h.2⟩)
    (by unfold IsMonotoneBound; intros; assumption)
  exact Uniformly.mono hn' hAll fun _ _ _ _ _ H hM =>
    ⟨H.1.2 hM,(H.1.1 hM).2.1,(H.1.1 hM).1,(H.1.1 hM).2.2,H.2 hM⟩

end SigmaModel.WindowRetained
