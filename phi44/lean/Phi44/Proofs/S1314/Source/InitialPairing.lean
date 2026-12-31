module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Source.ChainTelescope
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-! The initial pairing difference in the telescope of lines 4592–4594. -/

open MeasureTheory

namespace Phi44.Proofs.Source

private theorem extended_pairing_transport (Ch : ObservationChain) {e d : ℕ} (h : e = d)
    (u v : TorusField (Ch.extSide e) → ℂ) :
    l2Inner (Ch.extLaw e) u v = l2Inner (Ch.extLaw d)
      (fun φ => u (castField (congrArg Ch.extSide h.symm) φ))
      (fun φ => v (castField (congrArg Ch.extSide h.symm) φ)) := by
  subst d
  rfl

/-- Subtracting the pairing at the first observation leaves the
pairing with the round-trip error of the spin test. -/
public theorem initial_prediction_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (i : ℕ) (hi : i ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ν : Measure (TorusField (Ch.side i)) := Ch.extLaw (i + 1)
    let e := show 0 + (i + 1) ≤ Ch.M + 1 by change 0 + (i + 1) ≤ M + 1; omega
    ∀ (R u : TorusField (Ch.side 0) → ℂ), MemLp R 2 μ → MemLp u 2 μ →
      let P₀ := Ch.condExpUp 0 (i + 1) e u
      let F₀ := Ch.condExpDown 0 (i + 1) e P₀
      MemLp (u - (show TorusField (Ch.side 0) → ℂ from F₀)) 2 μ ∧
        l2Inner μ R u - l2Inner ν (Ch.spinsTo i hi R) (Ch.spinsTo i hi u) =
          l2Inner μ R (u - (show TorusField (Ch.side 0) → ℂ from F₀)) := by
  intro Ch μ ν e R u hR hu P₀ F₀
  have hP₀ : MemLp P₀ 2 (Ch.extLaw (0 + (i + 1))) :=
    (TwoGrad.condExpUp_memLp hD hCons b Q M mass g hg 0 (i + 1) e u hu).1
  have hF₀ : MemLp F₀ 2 μ :=
    (TwoGrad.condExpDown_memLp hD hCons b Q M mass g hg 0 (i + 1) e P₀ hP₀).1
  refine ⟨hu.sub hF₀, ?_⟩
  have h := conditional_pairing_difference hD hCons b Q M mass g hg 0 (i + 1) e R u hR hu
  have hcast : l2Inner (Ch.extLaw (0 + (i + 1))) (Ch.condExpUp 0 (i + 1) e R) P₀ =
      l2Inner ν (Ch.spinsTo i hi R) (Ch.spinsTo i hi u) :=
    extended_pairing_transport Ch (Nat.zero_add _) _ _
  exact (congrArg (l2Inner μ R u - ·) hcast).symm.trans h

private theorem extended_norm_transport (Ch : ObservationChain) {e d : ℕ} (h : e = d)
    (u : TorusField (Ch.extSide e) → ℂ) :
    sqNorm (Ch.extLaw e) u = sqNorm (Ch.extLaw d)
      (fun φ => u (castField (congrArg Ch.extSide h.symm) φ)) := by
  subst d
  rfl

/-- Backward conditioning from the spins contracts the scalar
squared norm in the observation law. -/
public theorem spinsTo_sqNorm_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (i : ℕ) (hi : i ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ν : Measure (TorusField (Ch.side i)) := Ch.extLaw (i + 1)
    ∀ (u : TorusField (Ch.side 0) → ℂ), MemLp u 2 μ →
      sqNorm ν (Ch.spinsTo i hi u) ≤ sqNorm μ u := by
  intro Ch μ ν u hu
  let e := show 0 + (i + 1) ≤ Ch.M + 1 by change 0 + (i + 1) ≤ M + 1; omega
  have hcast : sqNorm (Ch.extLaw (0 + (i + 1))) (Ch.condExpUp 0 (i + 1) e u) =
      sqNorm ν (Ch.spinsTo i hi u) := extended_norm_transport Ch (Nat.zero_add _) _
  exact hcast.symm.trans_le (TwoGrad.condExpUp_memLp hD hCons b Q M mass g hg 0 (i + 1) e u hu).2

end Phi44.Proofs.Source
