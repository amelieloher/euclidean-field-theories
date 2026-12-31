module

public import SigmaModel.Statements.Exp.Product
import SigmaModel.Proofs.Exp.CentreMean.Geometry
import SigmaModel.Proofs.Obs.Energy.SelectedGram
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! # Selected precision for FreeGaussianIntegral (L1235–L1248, L1499). -/

public section

open scoped Matrix

namespace SigmaModel.FreeGaussian

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
  (X : StepOn 𝕜 n G G')

theorem sites_univ (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') :
    X.sites Finset.univ = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨⟨Y, k⟩, h⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at h
  exact Finset.mem_biUnion.mpr ⟨Y, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, k.property, h⟩⟩

theorem freeIn_univ (s : StepState n G G') (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') : X.freeIn s Finset.univ = X.free s.B s.m := by
  classical
  simp [StepOn.freeIn, sites_univ X hg hc]

theorem selected_gram (m : Finset (Mark G G')) (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (ha : X.O.avg = X.g.avg)
    (hM : 100 * ((X.g.side : ℝ) + 2) ≤ X.M) :
    (X.matD Finset.univ m)ᵀ * X.matD Finset.univ m =
      Matrix.of (fun x y : X.free Finset.univ m => X.prec x y) := by
  classical
  have he : X.edges Finset.univ = Finset.univ := by
    simp [StepOn.edges, sites_univ X hg hc, Periods.bondsIn]
  have hzero (r : RowOf G ⊕ G') (hr : r ∉ X.rows Finset.univ m)
      (x : G) (hx : x ∈ X.free Finset.univ m) : X.rowK r x = 0 := by
    have hn : X.Near m (5 / 2) (ExpCentreMean.affinePlace X r) := by
      by_contra hh
      apply hr
      change ¬ X.Near m (5 / 2) (rowPlace X.g X.T X.T' (Sum.map Prod.snd id r)) at hh
      simpa [StepOn.rows, he] using hh
    obtain ⟨a, ham, har⟩ := hn
    by_contra hne
    have hab := ExpCentreMean.rowK_within X hg hc ha hne
    have had := ExpCentreMean.PlaceWithin.of_dist_le har
    have hbd := (hab.symm.trans had).dist_le
    have hf := (Finset.mem_filter.mp hx).2
    apply hf
    refine ⟨a, ham, hbd.trans ?_⟩
    linarith [ExpCentreMean.cutRange_le X, Nat.cast_nonneg (α := ℝ) X.g.side]
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, StepOn.matD, Matrix.of_apply]
  rw [Finset.sum_coe_sort (X.rows Finset.univ m) (fun r => X.rowK r x * X.rowK r y)]
  rw [SelectedGram.proof _ _ X.rowK hzero x x.property y y.property]
  simp [StepOn.prec, StepOps.gram, StepOn.rowK, Fintype.sum_sum_type, tsum_fintype,
    kerMul, kerT]

end SigmaModel.FreeGaussian
