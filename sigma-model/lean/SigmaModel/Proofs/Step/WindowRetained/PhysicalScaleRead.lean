module

public import SigmaModel.Proofs.Step.WindowRetained.TermScale
public import SigmaModel.Proofs.Step.WindowRetained.RegionalCounts
public import SigmaModel.Proofs.Step.WindowRetained.RegionalKernel
public import SigmaModel.Proofs.Step.WindowRetained.PlaneRange
public import SigmaModel.Proofs.Step.WindowRetained.PlaneCharges

/-! Collect the region entries and carrier cardinalities into the tail scale,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LowExpansionAux

theorem physical_scale_read {n : ℕ} (X₀ : StepData) (B : Finset Lattice) (K T : ℝ)
    (P : PlaneInputs n X₀ K) (hK : 1 ≤ K)
    (hS : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane K⁻¹ (2*K))
    (hkin : |Real.sqrt X₀.S.c₀| ≤ 2*K)
    (hprec : ∀ x y, X₀.range < Periods.plane.dist x y →
      (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).prec x y = 0)
    (hcov : ∀ x y, |(X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).covK B ∅ x y| ≤ K)
    (hb : 1 ≤ X₀.b) (hbT : X₀.b ≤ T) (he : 0 ≤ X₀.eps ∧ X₀.eps ≤ 1)
    (hT : 65540 ≤ T) (hKT : 2*K ≤ T) (hcharge : Real.exp 1*K ≤ T)
    (hn : 2+(n:ℝ) ≤ T)
    (hcount : RegionalCounts (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B T) :
    PhysicalTermScale (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B T := by
  let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  have hKT' : K ≤ T := by linarith
  have hquad := regional_quad_kernel (n := n) X₀ B (2*K) K⁻¹ (by positivity)
    (by positivity) hkin hS
  have hquad' : QuadraticKernelBound X B T :=
    ⟨hquad.kinetic.trans hKT,fun e f => (hquad.root e f).trans hKT,
      fun e f => (hquad.root' e f).trans hKT,
      fun i j => (hquad.isoM i j).trans hKT,fun i j => (hquad.isoN i j).trans hKT⟩
  obtain ⟨hrow,hA⟩ := regional_row_entries P
  have hbase : FinitePathScale X B T :=
    ⟨hT,hquad',hcount.edges,hcount.coarse,hcount.free,hcount.rows,
      fun i x => (hrow i x).trans hKT',fun x _ y _ => (hcov x y).trans hKT',he,hn⟩
  refine ⟨hbase,hcount.blocks,hcount.sites,hcount.plaquettes,hb,hbT,
    fun x y => (hA x y).trans hKT',fun x y => (hcov x y).trans hKT',
    hprec,regional_covariance_range X B,?_⟩
  intro p hp
  obtain ⟨hs,h⟩ := plane_charge_bound P hK p hp
  exact ⟨hs,h.trans hcharge⟩

end SigmaModel.WindowRetained
