module

public import SigmaModel.Proofs.Drift.TorusMatch.Trace
import all SigmaModel.Proofs.Drift.TorusMatch.Trace
import SigmaModel.Proofs.Drift.MapFolding.Winding
import all SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# Local covariance entries of the short-range quotient, L2238

The common retained noise carrier fits in a ball of less than half a
period. On that carrier, no covariance entry contains a second lift.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient

/-- A quotient matrix entry is exactly one plane entry whenever the latter
is the sole nonzero lift of its column. -/
theorem KernelFoldData.entry_exact {Γ A B A' B' : Type} [AddGroup Γ]
    {P : PeriodQuotient Γ A A'} {Q : PeriodQuotient Γ B B'}
    {K : A → B → ℝ} {L : A' → B' → ℝ} (h : KernelFoldData P Q K L)
    [Fintype B'] (x : A) (y : B)
    (hn : ∀ z, Q.proj z = Q.proj y → z ≠ y → K x z = 0) :
    L (P.proj x) (Q.proj y) = K x y := by
  let f (z : B') : ℝ := if z = Q.proj y then 1 else 0
  have he := h.action_eq x f
  rw [tsum_eq_single (Q.proj y), tsum_eq_single y] at he
  · simpa [f] using he
  · intro z hz
    by_cases hz' : Q.proj z = Q.proj y <;> simp [f,hz',hn z,hz]
  · intro z hz
    simp [f,hz]

/-- Distinct plane points with the same square-period image are separated
by at least one side length. -/
theorem same_period_dist_ge (s : ℕ) [NeZero s] (x y : Lattice)
    (h : (Periods.square s s).proj x = (Periods.square s s).proj y) (hne : x ≠ y) :
    (s : ℝ) ≤ Periods.plane.dist x y := by
  rw [StepSymmetry.plane_dist]
  exact DriftMapFold.square_long s (y-x) (sub_ne_zero.mpr hne.symm)
    (by rw [map_sub, h, sub_self])

theorem local_entry_fold {Γ : Type} [AddGroup Γ] {s : ℕ} [NeZero s]
    {P : PeriodQuotient Γ Lattice (Site s s)}
    {K : Lattice → Lattice → ℝ} {L : Site s s → Site s s → ℝ}
    (h : KernelFoldData P P K L) (hP : P.proj = (Periods.square s s).proj)
    {R : ℝ} (hK : KernelRange Periods.plane id id R K)
    (x y : Lattice) (hxy : Periods.plane.dist x y + R < s) :
    L (P.proj x) (P.proj y) = K x y := by
  apply h.entry_exact
  intro z hz hne
  by_contra hn
  have hd := hK x z hn
  have hlong := same_period_dist_ge s y z (by simpa [hP] using hz.symm) hne.symm
  have ht := ObsEnergy.dist_triangle Periods.plane y x z
  rw [ObsEnergy.dist_symm Periods.plane y x] at ht
  change Periods.plane.dist x z ≤ R at hd
  linarith

/-- Projection is injective on any set with diameter strictly less than the
side length. -/
theorem short_set_injective (s : ℕ) [NeZero s] (S : Set Lattice)
    (hS : ∀ x ∈ S, ∀ y ∈ S, Periods.plane.dist x y < s) :
    Set.InjOn (Periods.square s s).proj S := by
  intro x hx y hy he
  by_contra hn
  exact (not_lt_of_ge (same_period_dist_ge s x y he hn)) (hS x hx y hy)

end SigmaModel.DriftTorusMatch
