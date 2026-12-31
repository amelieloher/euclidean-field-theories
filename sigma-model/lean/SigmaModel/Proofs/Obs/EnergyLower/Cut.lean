module

public import SigmaModel.Proofs.Obs.TorusStep.TorusStep
public import SigmaModel.Proofs.Exp.Energy.OperatorLoss
public import SigmaModel.Proofs.Obs.Isometry.MixedFactor

/-! Base-site cut bounds for EnergyLower (L1206, L1262–L1266). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergyLower

open ObsTorus ObsFold EnergyLowerAt

variable {Γ I J I' J' : Type} [AddGroup Γ]

/-- Truncation by a translation-invariant distance preserves the folded row and column bounds.
The tail has an exponentially small absolute bound. -/
theorem cut_bounds (P : PeriodQuotient Γ I I') (Q : PeriodQuotient Γ J J')
    {K : I → J → ℝ} {d : I → J → ℝ} {d' : I' → J' → ℝ}
    {a r b s : ℝ} (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j)
    (hproj : ∀ i j, d' (P.proj i) (Q.proj j) ≤ d i j)
    (hI : P.Invariant Q K) (hD : ∀ γ i j, d (P.shift γ i) (Q.shift γ j) = d i j)
    (hK : KernelLe d a K r b) :
    CutBounds d' (P.fold Q K) (P.fold Q (restrictKernel (fun i j => d i j ≤ s) K))
      a r b s := by
  obtain ⟨hk, ht⟩ := folded_cut_bounds P Q ha hd hproj hI
    (fun γ i j => by rw [hD]) hK (fun _ _ h => le_of_not_ge h)
  refine ⟨hk, ht, ?_⟩
  intro i j h
  obtain ⟨z, hz, hn⟩ := ObsEnergy.foldKernel_ne_zero h
  have hle : d (P.lift i) z ≤ s := by
    by_contra! hh
    exact hn (by simp [restrictKernel, hh.not_ge])
  simpa only [P.proj_lift i, hz] using (hproj (P.lift i) z).trans hle

end SigmaModel.ObsEnergyLower
