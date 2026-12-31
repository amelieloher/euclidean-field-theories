module

public import SigmaModel.Proofs.Exp.Marginals.Buffers

/-!
# RegionMarginals: marginal covariance
The covariance part of WindowLocal (L1156–L1159, L1174–L1175) follows directly
from the two principal windows. Their membership tests agree by L1501–L1505.
-/

public section

namespace SigmaModel.ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

theorem cov_far (B : Finset G') (m : Finset (Mark G G')) {x y : G}
    (h : ¬ X.T.dist x y ≤ X.range) : X.covK B m x y = 0 := by
  classical
  unfold StepOn.covK windowCov
  simp [windowInv,window,h,ObsEnergy.dist_symm X.T y x]

theorem cov_eq {B S : Finset G'} (m : Finset (Mark G G')) (x y : G)
    (h : ∀ z, X.T.dist z x ≤ X.range ∨ X.T.dist z y ≤ X.range →
      (z ∈ X.free B m ↔ z ∈ X.free S m)) :
    X.covK B m x y = X.covK S m x y := by
  classical
  have he (p : G) (hp : ∀ z, X.T.dist z p ≤ X.range →
      (z ∈ X.free B m ↔ z ∈ X.free S m)) :
      window X.T.dist (X.free B m) X.range p =
      window X.T.dist (X.free S m) X.range p := by
    ext z
    simp only [window,Finset.mem_filter]
    by_cases hz : X.T.dist z p ≤ X.range
    · simp [hz,hp z hz]
    · simp [hz]
  have hi (a b : G) (hab : window X.T.dist (X.free B m) X.range b =
      window X.T.dist (X.free S m) X.range b) :
      windowInv X.prec X.T.dist (X.free B m) X.range 0 a b =
      windowInv X.prec X.T.dist (X.free S m) X.range 0 a b := by
    let entry (W : Finset G) : ℝ := if hb : a ∈ W ∧ b ∈ W then
      (Matrix.of fun u v : W => X.prec u v + if u = v then (0 : ℝ) else 0)⁻¹
        ⟨a,hb.1⟩ ⟨b,hb.2⟩ else 0
    exact congrArg entry hab
  unfold StepOn.covK windowCov
  rw [hi x y (he y fun z hz => h z (Or.inr hz)),hi y x (he x fun z hz => h z (Or.inl hz))]

theorem free_near (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {U S B : Finset G'} {x z : G} (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hB : S ⊆ B) (hU : wide X.g X.T' X.M 1 U ⊆ S) (hx : x ∈ X.sites U)
    (hz : X.T.dist x z ≤ X.M / 2) (m : Finset (Mark G G')) :
    z ∈ X.free B m ↔ z ∈ X.free S m := by
  classical
  have hS := local_site X hg hc hM hU hx (site_close X.T hz)
  simp only [StepOn.free,Finset.mem_filter,hS,sites_mono X hB hS,true_and]

theorem cov_local (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {U S B : Finset G'} {x y : G} (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hB : S ⊆ B) (hU : wide X.g X.T' X.M 1 U ⊆ S)
    (hx : x ∈ X.sites U) (hy : y ∈ X.sites U) (m : Finset (Mark G G')) :
    X.covK B m x y = X.covK S m x y := by
  apply cov_eq X
  intro z hz
  rcases hz with hz | hz
  · exact free_near X hg hc hM hB hU hx (by
      rw [ObsEnergy.dist_symm X.T x z]
      linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M]) m
  · exact free_near X hg hc hM hB hU hy (by
      rw [ObsEnergy.dist_symm X.T y z]
      linarith [range_le X, Nat.cast_nonneg (α := ℝ) X.M]) m

end SigmaModel.ExpMarginals
