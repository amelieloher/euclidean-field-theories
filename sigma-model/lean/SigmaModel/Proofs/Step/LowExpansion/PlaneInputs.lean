module

public import SigmaModel.Proofs.Step.LowExpansion.CutFormal
public import SigmaModel.Proofs.Step.LowExpansion.FieldStencils
public import SigmaModel.Proofs.Step.LowExpansion.StencilBudgets
public import SigmaModel.Proofs.Step.LowExpansion.MarginBudget
public import SigmaModel.Proofs.Step.LowExpansion.CoefficientBounds
public import SigmaModel.Proofs.Step.WindowPolynomial.Marginals
public import SigmaModel.Proofs.Step.Evaluation.StepEvaluation

/-! Uniform plane data for the deterministic short numerator (L2036–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical FormalContraction ObsFold LowKernelEstimates

/-- Complete-window covariance entries from LowWindowMarginals. -/
@[expose] def PlaneCovariance (n : ℕ) (X₀ : StepData) : Prop :=
  let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0,0,0⟩
  ∀ B, ∀ x y : Lattice, planeBall x (3*X.range+3) ⊆ X.free B ∅ →
    y ∈ X.free B ∅ → X.covK B ∅ x y = (X₀.shortIn n).ops.cov x y

/-- The absolute estimates at the common constant, before imposing a large-strength cutoff. -/
structure PlaneInputs (n : ℕ) (X₀ : StepData) (K : ℝ) : Prop where
  grid : ∃ A : ℕ → ℝ, X₀.g.IsRegular A
  avg : X₀.O.avg = X₀.g.avg
  sideLower : 100 ≤ X₀.g.side
  sideUpper : (X₀.g.side : ℝ) ≤ K
  sym : (false,false,false) ∈ X₀.sym
  stencil : FiniteFieldStencils (X₀.shortIn n)
  fieldMass : FormalInput.FieldMass (X₀.shortIn n)
  mass : StencilMass (X₀.shortIn n) K
  origin : OriginMass (X₀.shortIn n) K
  cutOrigin : OriginMass (cutFormal (X₀.shortIn n) (X₀.M/1000)) K
  root : AbsBound X₀.cutO.root
  root' : AbsBound X₀.cutO.root'
  covariance : PlaneCovariance n X₀
  margin : PlaneMarginBudget n X₀ K
  family : ∀ p ∈ polyOrders, FamilyLe K⁻¹ K (X₀.poly p.1 p.2)
  coeffTail : ∀ Y j, j ≤ 7 →
    (PowerSeries.coeff j ((X₀.shortIn n).exponentAt Y -
      (cutFormal (X₀.shortIn n) (X₀.M/1000)).exponentAt Y)).NormLe (fun _ => 1)
      (K * Real.exp (-K⁻¹ * X₀.M))

theorem OriginMass.mono {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    {I : FormalInput X X'} {K K' : ℝ} (h : OriginMass I K) (hle : K ≤ K') :
    OriginMass I K' :=
  ⟨fun Y => (h.sites Y).trans hle,fun Y => (h.rows Y).trans hle,
    fun Y => (h.bonds Y).trans hle,fun Y => (h.normals Y).trans hle,
    fun p hp => (h.templates p hp).trans hle⟩

theorem PlaneInputs.mono {n : ℕ} {X₀ : StepData} {K K' : ℝ}
    (h : PlaneInputs n X₀ K) (hK : 1 ≤ K) (hKK : K ≤ K') : PlaneInputs n X₀ K' := by
  have hi := inv_anti₀ (zero_lt_one.trans_le hK) hKK
  refine ⟨h.grid,h.avg,h.sideLower,h.sideUpper.trans hKK,h.sym,h.stencil,h.fieldMass,
    h.mass.mono hKK,h.origin.mono hKK,h.cutOrigin.mono hKK,h.root,h.root',h.covariance,
    h.margin.mono hK hKK,fun p hp => bound_mono (bound_rate_mono (h.family p hp) hi) hKK,
    fun Y j hj => norm_mono (h.coeffTail Y j hj) ?_⟩
  exact mul_le_mul hKK (Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) X₀.M)]))
    (Real.exp_nonneg _) (zero_le_one.trans (hK.trans hKK))

theorem uniform_plane_covariance (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n)
    (hCl : Cl.IsValid) : Uniformly n Cl fun _ _ X₀ => PlaneCovariance n X₀ :=
  Uniformly.mono (by omega) (LowWindowMarginals.proof n Cl hn hCl)
    (fun _ _ _ _ _ h B => (h B).1)

end SigmaModel.LowExpansionAux
