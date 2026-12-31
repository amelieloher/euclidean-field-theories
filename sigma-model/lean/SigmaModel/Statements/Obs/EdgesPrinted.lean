module

public import SigmaModel.Defs.Obs.Edges

/-!
# Printed form of the edge kernels (p.obs.scalar, l.obs.isometry, l.count.incline)

`Isometry.Stmt` gives the roots `𝖤` of the corrected lifts `𝖡 = c₀ + 𝖤²`. Here are the clauses of
L790-L794 for these kernels `𝖡` themselves, among them `𝖡(0) = I` and the exponential sums of
`𝖡⁻¹`.
-/

@[expose] public section

namespace SigmaModel

/-- **The corrected edge kernel** (L790-L794 and L933 with L935-L937; for the first inclined
observation L6656-L6658). For every root `𝖤` of a form `κ` of the class `F`, in the sense of
`EdgeCoef.IsRoot` (which `Isometry.Stmt` asserts for its roots), the kernel `𝖡 = c₀ I + 𝖤²`
exists and is a lift of `κ`: self-adjoint, `K = ∇* 𝖡 ∇`, `𝖡(0) = I`, `c I ≤ 𝖡`, exponential sums
of `𝖡` and of `𝖡⁻¹`, invariance under quarter turns. The constants depend on `F, c₀` and the
constants `c, B` of the root only. The second clause is `𝖡_0 = I` for the root `√(1-c₀) I` of
the depth zero (L996, L1096). The other clauses of p.obs.scalar and l.count.incline are in
`GridInstances.Stmt`, `LaplaceForm.Stmt`, `FreeStep.Stmt`, `Covariance.Stmt`, `Prediction.Stmt`
and `Isometry.Stmt`. -/
def CorrectedKernel.Stmt : Prop :=
  (∀ (F : FormClass) (c₀ c B : ℝ), 0 < c₀ → 0 < c → ∃ c' B' : ℝ, 0 < c' ∧ 0 < B' ∧
    ∀ (κ : Lattice → ℝ) (ε : EdgeCoef), IsForm F κ → ε.IsRoot κ c₀ c B →
      ∃ β : EdgeCoef, edgeKer β = c₀ • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ) +
          kerMul (edgeKer ε) (edgeKer ε) ∧ β.IsLift κ c' B') ∧
  ∀ c₀ : ℝ, 0 ≤ c₀ → c₀ ≤ 1 →
    edgeKer (edgeScalar 1) = c₀ • (kerOne : EdgeOf Lattice → EdgeOf Lattice → ℝ) +
      kerMul (edgeKer (edgeScalar √(1 - c₀))) (edgeKer (edgeScalar √(1 - c₀)))

end SigmaModel
