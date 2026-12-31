module

public import YMFlow.M3.Proofs.Reduction.Two
public import YMFlow.M3.Proofs.Reduction.Asm

/-!
# l.reduction, helper: the absolute convergence of the sums of (V), from the classes of the lines

For vertices with the bounds `Str` and the symmetries of `Φ'''`, `Φ''''`: the sums of the varied first line (`LSm`) for
lines of polynomial growth; the sums of the varied graphs (`PsiSm`) and the clauses of `Hyp` with a varied line which
decays faster than every power (`DecL`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

namespace VI

variable {v : Lib.Ward.VD (FLab N) (GLab N)} {pF : FLab N → Dir → ℝ} {pG : GLab N → Dir → ℝ}
variable (h : Lib.Ward.Str v pF pG) (hF : Lib.Ward.IsWt v.wF) (hG : Lib.Ward.IsWt v.wG)
include h hF hG

theorem lSm_poly {g dg : FLab N → FLab N → Lib.Ward.T3}
    {n dn : GLab N → FLab N → Lib.Ward.T3} (hg : Lib.Ward.GG v.wF v.wF g) (hdg : Lib.Ward.GG v.wF v.wF dg) (hn : Lib.Ward.GG v.wG v.wF n)
    (hdn : Lib.Ward.GG v.wG v.wF dn) : LSm v g dg n dn where
  l1 := Sm.of_slices fun c => sm_W2 h hF hdg (cellF c)
  l2 := Sm.of_slices fun c => sm_V4 h hF hdg hg (cellF c)
  l3 := Sm.of_slices fun c => sm_V4 h hF hg hdg (cellF c)
  l4 := Sm.of_slices fun c => sm_D2c h hF hG hdn hg (cellF c)
  l5 := Sm.of_slices fun c => sm_D2c h hF hG hn hdg (cellF c)

theorem psiSm_dec (hS1 : ∀ a b c, v.S a b c = v.S b a c) (hS2 : ∀ a b c, v.S a b c = v.S a c b)
    {g dg : FLab N → FLab N → Lib.Ward.T3} {n dn : GLab N → FLab N → Lib.Ward.T3} (hg : Lib.Ward.GG v.wF v.wF g) (hn : Lib.Ward.GG v.wG v.wF n)
    (hdg : Lib.Ward.DecL pF pF dg) (hdn : Lib.Ward.DecL pG pF dn) : PsiSm v g dg n dn where
  c1 := Sm.of_slices fun c => cubA h hF hdg hg hg (cellF c)
  c2 := Sm.of_slices fun c => cubB h hF hS1 hg hdg hg (cellF c)
  c3 := Sm.of_slices fun c => cubC h hF hS1 hS2 hg hg hdg (cellF c)
  g1 := Sm.of_slices fun c => ghB h hF hG hdn hn hg (cellF c)
  g2 := Sm.of_slices fun c => ghC h hF hG hn hdn hg (cellF c)
  g3 := Sm.of_slices fun c => ghA h hF hG hn hn hdg (cellF c)

/-- The clauses of `Hyp` from the classes of the lines. -/
theorem hyp_of {X : Lie N} (cv : Lib.Ward.CvOk X linkSites ptSites v) (hS1 : ∀ a b c, v.S a b c = v.S b a c)
    (hS2 : ∀ a b c, v.S a b c = v.S a c b) (hsw : ∀ i j a b, v.V4 i j a b = v.V4 a b i j)
    {g dg : FLab N → FLab N → Lib.Ward.T3} {n dn : GLab N → FLab N → Lib.Ward.T3} (gs : ∀ i j, g i j = g j i)
    (dgs : ∀ i j, dg i j = dg j i) (cg : Lib.Ward.C2 X linkSites linkSites g) (cdg : Lib.Ward.C2 X linkSites linkSites dg)
    (cn : Lib.Ward.C2 X ptSites linkSites n) (cdn : Lib.Ward.C2 X ptSites linkSites dn) (hg : Lib.Ward.GG v.wF v.wF g) (hn : Lib.Ward.GG v.wG v.wF n)
    (hdg : Lib.Ward.GG v.wF v.wF dg) (hdn : Lib.Ward.GG v.wG v.wF dn) (ddg : Lib.Ward.DecL pF pF dg) (ddn : Lib.Ward.DecL pG pF dn)
    (i1 : ∀ i j, Lib.Ward.Sm fun p : FLab N × FLab N => v.V4 i j p.1 p.2 * g p.1 p.2)
    (i2 : ∀ i j, Lib.Ward.Sm fun p : Fin 4 → FLab N => g (p 0) (p 1) * v.S i (p 1) (p 2) * g (p 2) (p 3) * v.S j (p 3) (p 0))
    (i3 : ∀ i j, Lib.Ward.Sm fun p : GLab N × FLab N => n p.1 p.2 * v.D2 i j p.2 p.1)
    (i4 : ∀ i j, Lib.Ward.Sm fun p : GLab N × FLab N × GLab N × FLab N => n p.1 p.2.1 * v.D1 i p.2.1 p.2.2.1 *
      n p.2.2.1 p.2.2.2 * v.D1 j p.2.2.2 p.1)
    (i5 : ∀ k φ, Lib.Ward.Sm fun pq : (FLab N × FLab N) × (GLab N × FLab N) => v.D1 pq.1.1 k pq.2.1 * n pq.2.1 pq.2.2 *
      v.D1 pq.1.2 pq.2.2 φ * g pq.1.1 pq.1.2)
    (i6 : ∀ k φ, Lib.Ward.Sm fun p : FLab N × FLab N => v.D2 p.1 p.2 k φ * g p.1 p.2) : Hyp v g dg n dn X where
  cv := cv
  S1 := hS1
  S2 := hS2
  Vsw := hsw
  gs := gs
  dgs := dgs
  hg := cg
  hdg := cdg
  hn := cn
  hdn := cdn
  i1 := i1
  i2 := i2
  i3 := i3
  i4 := i4
  i5 := i5
  i6 := i6
  hW c := sm_W2 h hF hdg (cellF c)
  hq1 p := sm_V4b h hF hg hdg p
  hq2 q := sm_V4c h hF hsw hg hdg q
  hq3 p := sm_V4 h hF hdg hg p
  hd1 p := sm_D2a h hF hG hdn hg p
  hd2 q := sm_D2b h hF hdn hg q
  hd3 p := sm_D2c h hF hG hn hdg p
  hc1 p := (Sm.congr' ((cubB h hF hS1 hg ddg hg p).comp_inj (Lib.Ward.fin5E (FLab N)).symm.injective)) fun x => rfl
  hc2 q := by
    have hi : Function.Injective fun x : FLab N × (FLab N × FLab N × FLab N × FLab N) =>
        (![x.1, x.2.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2] : Fin 5 → FLab N) := fun x y e =>
      Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (Prod.ext (congrFun e 3) (Prod.ext (congrFun e 2)
        (congrFun e 4))))
    refine (Sm.congr' ((cubA h hF ddg hg hg q).comp_inj hi)) fun x => ?_
    show v.S q x.1 x.2.1 * v.S x.2.2.2.1 x.2.2.1 x.2.2.2.2 * dg q x.2.2.2.1 * g x.1 x.2.2.1 * g x.2.1 x.2.2.2.2 = _
    rw [hS1 x.1 q, hS1 x.2.2.2.1 x.2.2.1]
    ring
  hc3 p := cubA h hF ddg hg hg p
  hg1 p := by
    have hi : Function.Injective fun x : GLab N × (FLab N × FLab N × GLab N × FLab N) =>
        ((x.2.1, x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2) : FLab N × GLab N × FLab N × GLab N × FLab N) := fun x y e => by
      have a1 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.2.1) e
      have a2 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.1) e
      have a3 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.2.2.1) e
      have a4 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.2.2.2.1) e
      have a5 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.2.2.2.2) e
      exact Prod.ext a1 (Prod.ext a2 (Prod.ext a3 (Prod.ext a4 a5)))
    exact (Sm.congr' ((ghB h hF hG ddn hn hg p).comp_inj hi)) fun x => rfl
  hg2 q := gh2 h hF hG ddn hn hg q
  hg3 p := by
    have hi : Function.Injective fun x : GLab N × (FLab N × GLab N × FLab N × FLab N) =>
        ((x.2.1, x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2) : FLab N × GLab N × FLab N × GLab N × FLab N) := fun x y e => by
      have a1 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.2.2.2.1) e
      have a2 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.1) e
      have a3 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.2.1) e
      have a4 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.2.2.1) e
      have a5 := congrArg (fun z : FLab N × GLab N × FLab N × GLab N × FLab N => z.2.2.2.2) e
      exact Prod.ext a1 (Prod.ext a2 (Prod.ext a3 (Prod.ext a4 a5)))
    exact (Sm.congr' ((ghC h hF hG hn ddn hg p).comp_inj hi)) fun x => rfl
  hg4 q := gh4 h hF hG ddn hn hg q
  hg5 p := ghA h hF hG hn hn ddg p

end VI

end YMFlow.M3.Proofs.Reduction
