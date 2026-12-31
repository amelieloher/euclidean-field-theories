module

public import SigmaModel.Proofs.Lift.GaussianCompare.ClosedJets
public import SigmaModel.Statements.Lift.GaussianBounds

/-!
# First jets on closed convex sets
For LiftJointDivergence, L4050–L4056. Interior bounds pass to the boundary
by continuity of the within derivative.
-/

public section

open Set Filter
namespace SigmaModel.LiftJointDivergenceProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {f g : E → ℝ} {B C : ℝ}

/-- First jets on the interior control ordinary first jets on the closed domain. -/
theorem closed_first_jet (hS : IsClosed S) (hc : Convex ℝ S)
    (hne : (interior S).Nonempty) (hf : ContDiffOn ℝ 1 f S)
    (h : ∀ j ≤ 1, ∀ x ∈ interior S, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    LiftJetLe 1 S B f := by
  refine ⟨hf, fun j hj x hx => ?_⟩
  have hu := uniqueDiffOn_convex hc hne
  have hcl := (hc.closure_interior_eq_closure_of_nonempty_interior hne).trans hS.closure_eq
  have hcont := (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hu).norm x hx
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hcl.symm ▸ hx)
  have hT := hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlim, Eventually.of_forall fun k => interior_subset (hv k)⟩)
  refine (LiftGaussianCompareAnalysis.norm_iteratedFDeriv_le_within hS hc hne hf hx hj).trans
    (le_of_tendsto' hT fun k => ?_)
  change ‖iteratedFDerivWithin ℝ j f S (v k)‖ ≤ B
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu
    ((hf (v k) (interior_subset (hv k))).contDiffAt
      (mem_interior_iff_mem_nhds.mp (hv k)) |>.of_le (by exact_mod_cast hj))
    (interior_subset (hv k))]
  exact h j hj _ (hv k)

/-- Agreement on a closed convex domain suffices for transfer of first jets. -/
theorem closed_first_jet_congr (hS : IsClosed S) (hc : Convex ℝ S)
    (hne : (interior S).Nonempty) (hf : LiftJetLe 1 S B f) (he : EqOn f g S) :
    LiftJetLe 1 S B g := by
  refine closed_first_jet hS hc hne (hf.1.congr he.symm) fun j hj x hx => ?_
  have he' : f =ᶠ[nhds x] g :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) he
  rw [← (he'.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2 j hj x (interior_subset hx)

/-- First jet bounds add on a closed convex domain. -/
theorem closed_first_jet_add (hS : IsClosed S) (hc : Convex ℝ S)
    (hne : (interior S).Nonempty) (hf : LiftJetLe 1 S B f) (hg : LiftJetLe 1 S C g) :
    LiftJetLe 1 S (B+C) (fun x => f x + g x) := by
  refine closed_first_jet hS hc hne (hf.1.add hg.1) fun j hj x hx => ?_
  have hf' := (hf.1 x (interior_subset hx)).contDiffAt (mem_interior_iff_mem_nhds.mp hx)
  have hg' := (hg.1 x (interior_subset hx)).contDiffAt (mem_interior_iff_mem_nhds.mp hx)
  change ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf'.of_le (by exact_mod_cast hj))
    (hg'.of_le (by exact_mod_cast hj))]
  exact (norm_add_le _ _).trans
    (add_le_add (hf.2 j hj x (interior_subset hx)) (hg.2 j hj x (interior_subset hx)))

end SigmaModel.LiftJointDivergenceProof
