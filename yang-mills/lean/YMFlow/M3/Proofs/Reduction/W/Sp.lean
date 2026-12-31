module

public import YMFlow.M3.Proofs.Reduction.W.DcG

/-!
(Copied from `YMFlow.M3.Proofs.Ward.Sp` (proof of l.ward), namespace `YMFlow.M3.Proofs.Reduction`; the actions are only
asked to be smooth in `t` (`ActCd`), the results which need stationarity are removed.)
# l.ward, helper: the generic result for a space of fields, and the vertices of the Haar density
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

/-- The data of a space of fields. -/
structure FSp (X : Lie N) (dF : SiteData Ix) (dG : SiteData (Pt ℤ)) (supp : Pt ℤ → Finset Ix)
    (v : Ix → GLab N → ℝ → Lie N → Lie N) (h : Ix → ℝ → Lie N → ℝ) (Φ W : List (Ix × LieIdx N) → ℝ → ℝ) : Prop where
  g : Lib.Ward.GaugeV_Reduction supp v h
  gt : Lib.Ward.GaugeT v h
  gc : Lib.Ward.GaugeC X dF dG v h
  a : ActCd Φ
  b : ActCd W
  ca : Lib.Ward.ActCv X dF Φ
  cb : Lib.Ward.ActCv X dF W
  da : Lib.Ward.ActDc dF Φ
  db : Lib.Ward.ActDc dF W
  sF : Lib.Ward.SOk dF
  sG : Lib.Ward.SOk dG
  hF : Lib.Ward.IsWt (Lib.Ward.wS (N := N) dF)
  hG : Lib.Ward.IsWt (Lib.Ward.wS (N := N) dG)
  hfin : ∀ k : Ix, {x | k ∈ supp x}.Finite

variable {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

theorem FSp.cv (s : FSp X dF dG supp v h Φ W) : Lib.Ward.CvOk X dF dG (Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W) :=
  mkVD_cv s.gc s.g s.gt s.sF s.a s.b s.ca s.cb

theorem FSp.str (s : FSp X dF dG supp v h Φ W) {C0 : Type} [Finite C0] {c0 : C0 → Ix} (hcel : Lib.Ward.Cel dF c0) :
    Lib.Ward.Str (Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W) (fun p => dF.pos p.1) (fun p => dG.pos p.1) :=
  mkVD_str s.sF s.sG hcel s.g s.hfin s.cv s.b s.da s.db s.gt

/-! ### The vertices of the Haar density -/

end YMFlow.M3.Proofs.Reduction
