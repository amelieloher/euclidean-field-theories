module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S8b.FlowDiff.Laplace
import Phi44.Proofs.S8b.FlowDiff.Reference
import Phi44.Proofs.S8b.FlowDiff.Remainder

/-!
The bare-mass derivative of the finite flow has a finite derivative
remainder as in paper lines 2185–2193 and 2213.
-/

open scoped ContDiff

namespace Phi44.Proofs

public theorem flowBareDerivative_of (h1 : FlowDomain.Stmt) (h2 : FirstObservationPosterior.site.Stmt)
    (_h3 : ObservationPosterior.Stmt) (_h4 : StepImage.Derivatives.Stmt)
    (_h5 : TiltedMean.hasDerivWithinAt_family.Stmt) (_h6 : JointCumulant.hasDerivWithinAt_family.Stmt) :
    FlowBareDerivative.Stmt := by
  intro b Q M _ _ mass g hg m hm
  let N := levelSide Q b M m
  let H (l : ℝ) := flowEnergy b Q M l g m
  have hH := flowEnergy_mass_field_contDiff h1 h2 b Q M hg m hm
  refine ⟨fun φ => ?_, fun r hr ν hν t ht => ?_⟩
  · have hc : ContDiff ℝ ∞ (fun l : ℝ => (l, φ)) := contDiff_id.prodMk contDiff_const
    exact (hH.comp hc).differentiable (by simp) mass
  · have hp : ContDiff ℝ ∞ (fun φ : TorusField N => (mass, φ)) :=
      contDiff_const.prodMk contDiff_id
    have hF : ContDiff ℝ 3 (bareDeriv b m H mass) :=
      ((flowEnergy_bareDeriv_contDiff h1 h2 b Q M hg m hm).comp hp).of_le (by simp)
    obtain ⟨B₂, hB₂, h₂⟩ := flowEnergy_entries_le h1 h2 b Q M hg m hm mass 2 (by decide)
    obtain ⟨B₃, hB₃, h₃⟩ := flowEnergy_entries_le h1 h2 b Q M hg m hm mass 3 (by decide)
    have hl : mass ∈ Set.Icc (mass - 1) (mass + 1) :=
      ⟨sub_le_self _ zero_le_one, le_add_of_nonneg_right zero_le_one⟩
    have hv : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
    have hC := ((referenceMatricesPosDef N).2 b m ν t hv ht.1).2
    exact flowDiff_remainder_of_poly m hr.le hν ht.1 hC
      (flowDiff_refInvDerivT_total_pos b m N hv ht.1) hF hB₂ hB₃ 9 16 (fun u xs => (h₂ mass hl u xs).2) (fun u xs => (h₃ mass hl u xs).2)

end Phi44.Proofs
