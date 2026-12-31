module

public import YMFlow.M3.Proofs.Ward.Sp
public import YMFlow.M3.Statements.Joint

/-!
# l.ward, helper: the statements on one lattice

The absolute convergence of the functional and `WardOn` on one lattice, for two local actions which are stationary at `U^{(t)}`
for small `t`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Ward

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

/-- **`WardOn` on one lattice.** -/
theorem ward_one (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (h0 : Lib.Ward.StatEv W0 X)
    (h1 : Lib.Ward.StatEv W1 X) : M3.WardOn X linkSites ptSites (oneLattice W0 W1 H X) (Kker W0 X) (Dker0 X) (IsPair W0 X) :=
  (Lib.Ward.spOk_one W0 W1 H X h0 h1).wardOn fun _ _ h => h

/-- **Absolute convergence on one lattice.** -/
theorem absConv_one (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N) (h0 : Lib.Ward.StatEv W0 X)
    (h1 : Lib.Ward.StatEv W1 X) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) {G : TKer N (Link ℤ) (Link ℤ)}
    {Nk : TKer N (Pt ℤ) (Link ℤ)} (hp : IsPair W0 X G Nk) :
    (oneLattice W0 W1 H X).AbsConv G.labFF Nk.labGF (chiR χ R) :=
  (FSp.absConv (Lib.Ward.fsp_one W0 W1 H X h0 h1)) (Lib.Ward.cell_one (N := N)).cel (Lib.Ward.ofS_one W0 W1 H X) rfl hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
    (Lib.Ward.isCut_chi hχ hR)

end YMFlow.M3.Proofs.Ward
