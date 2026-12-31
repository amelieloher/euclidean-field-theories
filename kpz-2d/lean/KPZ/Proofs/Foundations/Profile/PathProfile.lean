module

public import KPZ.Statements.Foundations.Noise
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Smoothness

/-!
# The path profile in the white-noise Hilbert space

The (L^2) realization, covariance, and disjoint-set additivity of the profile in
Section 8.2, together with continuity on paths and smooth dependence on the
bridge endpoints.
-/

public section

namespace KPZ.Foundations

theorem pathProfile : PathProfile.Stmt := by
  intro η d v l hd hv hl I hI hm
  exact ⟨Profile.memLp_fun η hd hv hl hI hm,
    Profile.continuous_profile η hd hv hl hI hm,
    fun _ hj hjm => Profile.inner_profile η hd hv hl hI hm hj hjm,
    fun _ hj hjm hij => Profile.profile_union η hd hv hl hI hm hj hjm hij,
    Profile.smooth_profile η hd hv hl hI hm⟩

end KPZ.Foundations
