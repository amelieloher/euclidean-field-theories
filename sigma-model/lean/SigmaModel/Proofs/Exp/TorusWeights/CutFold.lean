module

public import SigmaModel.Proofs.Obs.Trace.Folding
public import SigmaModel.Proofs.Obs.TorusStep.Periodisation
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Exp.Translation.Kernels
public import SigmaModel.Proofs.Tools.Place.Place

/-! Unique surviving entry of a folded finite-range kernel (paper L1206–L1208, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open ObsTorus ObsLoads
open ObsTorus.PeriodQuotient

/-- A periodization reduces to a single plane entry when any other lift lies beyond the range.
The column places are in doubled fine coordinates. -/
theorem fold_range_eq {Γ I J I' J' : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J')
    (A : I → J → ℝ) (hi : P.Invariant Q A)
    (a : I → Lattice) (b : J → Lattice) (period : Γ → Lattice)
    (hb : ∀ γ j, b (Q.shift γ j) = b j + 2 • period γ)
    {s p : ℝ} (hl : ∀ γ ≠ 0, p ≤ euclNorm (period γ))
    (hr : ∀ i j, A i j ≠ 0 → placeDist (a i) (b j) ≤ s)
    (i : I) (j : J) (hsize : placeDist (a i) (b j) + s < p) :
    P.fold Q A (P.proj i) (Q.proj j) = A i j := by
  rw [ObsTrace.fold_at_lift P Q hi]
  let z₀ : {z // Q.proj z = Q.proj j} := ⟨j, rfl⟩
  rw [tsum_eq_single z₀]
  intro z hz
  by_contra hn
  obtain ⟨γ, hγ⟩ := (Q.orbit j z.val).mp z.property.symm
  have hγ' : γ ≠ 0 := by
    intro he
    rw [he, Q.zero_shift] at hγ
    exact hz (Subtype.ext hγ.symm)
  have h1 := hr i z.val hn
  rw [← hγ, hb] at h1
  have h2 := ObsLoads.euclNorm_add_le (b j + 2 • period γ - a i) (a i - b j)
  rw [show b j + 2 • period γ - a i + (a i - b j) = 2 • period γ by abel,
    Tools.eucl_two, show b j + 2 • period γ - a i = -(a i - (b j + 2 • period γ))
      by abel, ObsLoads.euclNorm_neg] at h2
  unfold placeDist at h1 hsize
  linarith [hl γ hγ']

end SigmaModel.TorusWeightsProof

