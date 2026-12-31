module

public import SigmaModel.Proofs.Exp.WeightLaw.PartialJet
public import SigmaModel.Proofs.Exp.TransferBound.RelativeMoving

/-! # Measurability of the moving Gaussian density jet difference (L7085–L7092). -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates DensityTransferBound Bg Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Joint logarithmic smoothness, together with the common chart identity, makes the
difference of density jet norms measurable on the reference-coordinate cylinder. -/
theorem moving_density_jet_measurable (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m m' : E → ι → Amb n)
    (g : ℝ) (C C' : Matrix ι ι ℝ) (x : E)
    (hR₀ : ∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, ContinuousAt
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) x)
    (hs : ∀ v ∈ transportDomain T S, ContDiffAt ℝ r (fun p : E × (ι → Amb n) =>
      movingExponent T S (R p.1) (m p.1) g C p.2 + chartLogWeight T S R p.2 p.1) (x,v))
    (hs' : ∀ v ∈ transportDomain T S, ContDiffAt ℝ r (fun p : E × (ι → Amb n) =>
      movingExponent T S (R p.1) (m' p.1) g C' p.2 + chartLogWeight T S R p.2 p.1) (x,v)) :
    AEStronglyMeasurable (fun v => jetNorm r (fun z =>
      movingWeight T S R m g C v z-movingWeight T S R m' g C' v z) x)
      (volume.restrict (transportDomain T S)) := by
  let U := transportDomain T S
  let f := fun p : E × (ι → Amb n) =>
    Real.exp (movingExponent T S (R p.1) (m p.1) g C p.2 + chartLogWeight T S R p.2 p.1) -
    Real.exp (movingExponent T S (R p.1) (m' p.1) g C' p.2 + chartLogWeight T S R p.2 p.1)
  have h := continuousOn_partial_jetNorm r f x U (fun v hv => (hs v hv).exp.sub (hs' v hv).exp)
  have hEq := movingWeight_log_uniform T S R m g C x hR₀ hR
  have hEq' := movingWeight_log_uniform T S R m' g C' x hR₀ hR
  apply (h.aestronglyMeasurable (transportDomain_open T S).measurableSet).congr
  filter_upwards [ae_restrict_mem (transportDomain_open T S).measurableSet] with v hv
  have he : (fun z => f (z,v)) =ᶠ[nhds x] fun z =>
      movingWeight T S R m g C v z-movingWeight T S R m' g C' v z :=
    (hEq.and hEq').mono fun z hz => congrArg₂ (· - ·) (hz.1 v hv).symm (hz.2 v hv).symm
  unfold jetNorm jetNormOver
  exact Finset.sum_congr rfl fun k _ => by rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]

end SigmaModel.WeightLaw


