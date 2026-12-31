module

public import SigmaModel.Defs.Stable.Law

/-!
# Coefficient norm under injective renaming (L6501, L6505)


-/

public section

namespace SigmaModel.StableComparison

open MvPolynomial

/-- Injective renaming preserves the absolute coefficient sum. -/
theorem rotorCoeffNorm_rename {σ τ 𝕜 : Type*} [RCLike 𝕜] (e : σ → τ)
    (he : Function.Injective e) (p : MvPolynomial σ 𝕜) :
    rotorCoeffNorm (rename e p) = rotorCoeffNorm p := by
  classical
  unfold rotorCoeffNorm
  rw [support_rename_of_injective he,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective he h]
  exact Finset.sum_congr rfl fun x _ => by rw [coeff_rename_mapDomain e he]

end SigmaModel.StableComparison
