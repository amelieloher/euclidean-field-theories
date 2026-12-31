module

public import SigmaModel.Proofs.Step.WindowRetained.TermScale

/-! Enlargement of the common finite regional scale, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

variable {n : ℕ} {X : StepOn ℝ n Lattice Lattice} {B : Finset Lattice}
  {T S t : ℝ}

/-- All finite cardinality and kernel bounds enlarge together. -/
theorem PhysicalTermScale.mono (h : PhysicalTermScale X B T) (hle : T ≤ S) :
    PhysicalTermScale X B S := by
  refine ⟨⟨h.large.trans hle,⟨h.kernel.kinetic.trans hle,fun e f =>
      (h.kernel.root e f).trans hle,fun e f => (h.kernel.root' e f).trans hle,
      fun i j => (h.kernel.isoM i j).trans hle,fun i j => (h.kernel.isoN i j).trans hle⟩,
    h.fine_card.trans hle,h.coarse_card.trans hle,h.free_card.trans hle,h.row_card.trans hle,
    fun i x => (h.row i x).trans hle,
    fun x hx y hy => (h.covariance x hx y hy).trans hle,h.eps,h.dim.trans hle⟩,
    h.block_card.trans hle,h.site_card.trans hle,h.plaquette_card.trans hle,h.strength,
    h.strength_le.trans hle,fun x y => (h.precision x y).trans hle,
    fun x y => (h.covariance_all x y).trans hle,h.precision_range,h.covariance_range,
    fun p hp => ⟨(h.charge p hp).1,(h.charge p hp).2.trans hle⟩⟩

theorem CutoffPathScale.mono (h : CutoffPathScale X T t) (hle : T ≤ S) :
    CutoffPathScale X S t :=
  ⟨h.pos,h.one,h.inv.trans hle,h.graph,h.attachment,h.chart_pos,h.chart_cap⟩

end SigmaModel.WindowRetained
