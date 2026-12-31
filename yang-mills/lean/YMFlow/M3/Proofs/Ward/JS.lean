module

public import YMFlow.M3.Proofs.Ward.Tad0
public import YMFlow.Lib.Ward.RAD1

/-!
# l.ward, helper: the statements on the joint space

The data of the joint space, its cells, `WardOn` and the absolute convergence of the functional.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Ward

open YMFlow

variable {N : ℕ}

/-! ## The weights and the cells -/

/-! ## The data -/

section Data

variable {ε : ℝ} (K : Construction N ε) (X : Lie N) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
  (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)

/-- **`WardOn` on the joint space.** -/
theorem ward_joint {τ : ℝ} (hτ : Lib.Ward.CpTau K X τ) (h0 : Lib.Ward.StatEv W0.toLocalTerms (fineX K.b X))
    (h1 : Lib.Ward.StatEv W1.toLocalTerms (fineX K.b X)) : M3.WardOn X (jointLinkSites K.b) (finePtSites K.b) (jointSpace K W0 X W1 H)
      (jointKker K W0 X) (jointDker K.b X (l := 0) ![]) (IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b)
        (jointKker K W0 X) (jointDker K.b X (l := 0) ![]) TKer.one) :=
  ((Lib.Ward.fsp_joint K X W0 W1 H hτ h0 h1).spOk (Lib.Ward.cell_joint (Lib.Misc.K_b_pos K)) (Lib.Ward.gcell_joint (Lib.Misc.K_b_pos K)) (Lib.Ward.ofS_joint K X W0 W1 H hτ)
    (fun _ _ _ => rfl) fun _ _ _ => rfl).wardOn fun _ _ h => h

/-- **Absolute convergence on the joint space.** -/
theorem absConv_joint {τ : ℝ} (hτ : Lib.Ward.CpTau K X τ) (h0 : Lib.Ward.StatEv W0.toLocalTerms (fineX K.b X))
    (h1 : Lib.Ward.StatEv W1.toLocalTerms (fineX K.b X)) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) {G : TKer N JLink JLink}
    {Nk : TKer N (Pt ℤ) JLink} (hp : IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b) (jointKker K W0 X)
      (jointDker K.b X (l := 0) ![]) TKer.one G Nk) : (jointSpace K W0 X W1 H).AbsConv G.lab Nk.lab (chiR χ R) :=
  (FSp.absConv (Lib.Ward.fsp_joint K X W0 W1 H hτ h0 h1)) (Lib.Ward.cell_joint (N := N) (Lib.Misc.K_b_pos K)).cel (Lib.Ward.ofS_joint K X W0 W1 H hτ) rfl
    hp.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 (Lib.Ward.isCut_chi hχ hR)

end Data

end YMFlow.M3.Proofs.Ward
