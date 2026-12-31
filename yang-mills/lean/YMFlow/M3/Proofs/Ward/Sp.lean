module

public import YMFlow.Lib.Ward.RU1

/-!
# l.ward, helper: the generic result for a space of fields, and the vertices of the Haar density
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Ward

open YMFlow

variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

/-- Absolute convergence of the functional for kernels of polynomial growth. -/
theorem FSp.absConv (s : Lib.Ward.FSp X dF dG supp v h Φ W) {C CG C0 : Type} [Finite C0] [Fintype C]
    {S : LoopSpace (Ix × LieIdx N) (Pt ℤ × LieIdx N) C CG} {c0 : C0 → Ix} (hcel : Lib.Ward.Cel dF c0)
    (hS : Lib.Ward.VD.ofS S (Lib.Ward.wS dF) (Lib.Ward.wS dG) (fun φ => supp φ.1 ×ˢ Finset.univ) Lib.Ward.cCC = Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W)
    (hpos : S.pos = fun p => dF.pos p.1) {G : TKer N Ix Ix} {Nk : TKer N (Pt ℤ) Ix} (hG : G.PolyGrowth dF dF)
    (hN : Nk.PolyGrowth dG dF) {ψ : (Dir → ℝ) → ℝ} {R : ℝ} (hψ : Lib.Ward.IsCut ψ R) : S.AbsConv G.lab Nk.lab ψ := by
  refine Lib.Ward.absConv_of (wF := Lib.Ward.wS dF) (wG := Lib.Ward.wS dG) (supp := fun φ => supp φ.1 ×ˢ Finset.univ) (CC := Lib.Ward.cCC)
    (pG := fun p => dG.pos p.1) ?_ ?_ (Lib.Ward.gg_of_poly hG) (Lib.Ward.gg_of_poly hN) hψ
  · rw [hS]; exact s.ok hcel
  · rw [hS, hpos]; exact s.str hcel

/-! ### The vertices of the Haar density -/

end YMFlow.M3.Proofs.Ward
