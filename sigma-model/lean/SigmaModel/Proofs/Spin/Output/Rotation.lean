module

public import SigmaModel.Defs.Spin.Auxiliary
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# Rotation covariance of the frozen chart ingredients for SpinOutputRegular

Paper 1, L3293–L3302 and L5218. A common orthogonal change of coordinates
preserves the observation cost and the realized auxiliary action.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.SpinOutput

private theorem block_kernel_rotate {n : ℕ} (g : StepGrid) (b : ℝ)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (s : Lattice → Amb n) (v : Amb n) :
    g.blockKernel b (fun k => R (s k)) (R v) = g.blockKernel b s v := by
  have hmean : g.mean (fun k => R (s k)) = R (g.mean s) := by
    rw [StepGrid.mean, StepGrid.mean, map_sum]
    simp only [map_smul]
  have hden (u : Amb n) :
      (∫ q : Sph n, Real.exp (-b * ‖(q : Amb n) - R u‖ ^ 2 / 2) ∂sphUnif n) =
        ∫ q : Sph n, Real.exp (-b * ‖(q : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n := by
    let f := fun q : Sph n => Real.exp (-b * ‖(q : Amb n) - R u‖ ^ 2 / 2)
    have hf : Measurable f := by dsimp only [f]; fun_prop
    have hR := Bg.SphereUniform.proof n R
    change (∫ q, f q ∂sphUnif n) = _
    calc
      _ = ∫ q, f q ∂(sphUnif n).map (rotSpin R) := by rw [hR.map_eq]
      _ = _ := by
        rw [integral_map hR.measurable.aemeasurable hf.aestronglyMeasurable]
        simp only [f, rotSpin, ← map_sub R, LinearIsometryEquiv.norm_map]
  have hout (u : Amb n) :
      Real.exp (-b * ‖R v - R u‖ ^ 2 / 2) /
        (∫ q : Sph n, Real.exp (-b * ‖(q : Amb n) - R u‖ ^ 2 / 2) ∂sphUnif n) =
      Real.exp (-b * ‖v - u‖ ^ 2 / 2) /
        (∫ q : Sph n, Real.exp (-b * ‖(q : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n) := by
    rw [← map_sub R, LinearIsometryEquiv.norm_map, hden]
  simp only [StepGrid.blockKernel, hmean, LinearIsometryEquiv.norm_map, ← map_smul R, hout]

/-- The auxiliary transition is invariant under a common orthogonal transformation. -/
theorem transition_rotate {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    X.locTransition g b i (rotConfig R q) (rotConfig R V) = X.locTransition g b i q V := by
  unfold TorusChain.locTransition
  apply Finset.prod_congr rfl
  intro Y _
  exact block_kernel_rotate _ _ _ _ _

private theorem tangAt_rotate {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site 0 0) n)
    (o x : Site 0 0) : tangAt (rotConfig R q) o x = R (tangAt q o x) := by
  simp only [tangAt, tang, rotConfig, rotSpin, Subtype.coe_mk, map_sub, map_smul,
    LinearIsometryEquiv.inner_map_map]

private theorem term_rotate {n h : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site 0 0) n) :
    polyTermOn sym r o (rotConfig R q) = polyTermOn sym r o q := by
  simp only [polyTermOn, unitSquare, tangAt_rotate, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.norm_map]

private theorem action_main_rotate {n : ℕ} (K : StepRules) (i : ℕ) (σ b : ℝ)
    (κ : Lattice → ℝ) (x : Lattice) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config Lattice n) :
    spinActionMain K i σ b κ x (rotConfig R q) = spinActionMain K i σ b κ x q := by
  unfold spinActionMain
  congr 1
  · simp only [rotConfig, rotSpin, Subtype.coe_mk, LinearIsometryEquiv.inner_map_map]
  · apply Finset.sum_congr rfl
    intro p _
    congr 1
    apply tsum_congr
    intro v
    split
    · rw [show (fun y => rotConfig R q (toLattice y)) =
          rotConfig R (fun y => q (toLattice y)) by rfl, term_rotate]
    · rfl

/-- The realized action is invariant under the same rotation on every input spin. -/
theorem auxiliary_action_rotate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    {K : StepRules} {i : ℕ} {A : ℕ → ℝ} {Fc : FormClass} {c C : ℝ}
    {κ : Lattice → ℝ} {O : StepOps Lattice Lattice}
    {P : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef} {d : ℕ} {A₀ : ℝ}
    (hD : D.IsRealization K i A Fc c C κ O P ε ε' d A₀)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ((spinAux L r).Grp 0) n) :
    D.action (rotConfig R q) = D.action q := by
  obtain ⟨_, _, f, _, hf, _, he⟩ := hD
  rw [he]
  unfold spinActionFold
  apply Finset.sum_congr rfl
  intro x _
  let p : Config Lattice n := fun y => q (((spinAux L r).per 0).proj y)
  change spinActionMain K i D.σ D.b κ _ (rotConfig R p) +
      spinActionTranslate f _ (rotConfig R p) =
    spinActionMain K i D.σ D.b κ _ p + spinActionTranslate f _ p
  rw [action_main_rotate]
  exact congrArg (fun z : ℝ => spinActionMain K i D.σ D.b κ _ p + z) (hf _ R)

end SigmaModel.SpinOutput
