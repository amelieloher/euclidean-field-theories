module

public import YMFlow.M3.Statements.Common

/-!
# M3 statements I: the field energy, the kernels, the joint space and the comparison

Nodes l.fieldenergy (B:59-62), l.kernels (B:188-204), x.graphs (B:306-319), l.ward (B:343-357), x.joint (new,
running text B:404-449), l.slow (B:451-468), l.compositions (B:470-486), l.twovertices (B:513-532), l.ends
(B:559-565), l.generator (B:656-664), l.compare (B:713-719). Clause maps in the docstrings; departures in
the statements themselves.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

open scoped ContDiff

namespace YMFlow.M3

variable {N : ℕ} {ε : ℝ}

namespace FieldEnergy

/-- **l.fieldenergy** (B:59-62): "For every gauge condition, `a_{∞,2} = 2[t²]𝔉₂(t)`" — every gauge condition in the
sense of `IsGaugeCond` (AppBGraph, with the target representation as a parameter), every unit
`X`, the Haar chart, and the inverse `G0` at `t = 0` in the tree gauge, which `𝔉₂` uses for the lines (B:29).
Flow of order `q ≥ 2` (`W_{∞,h} = Fd.Winf h`). The sums of `𝔉₂` converge absolutely at every order (`F2AbsConv`,
B:57; M3A finding 4, M3C finding 3); `G0` exists by M2's l.criticalfield (`IsInvExpZ`). The proof uses x.reproduction
(B:45-53). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ (T : Type) (TT : ℕ+ → Type) (G : GaugeCond N T TT),
    IsGaugeCond K.b G → ∀ X : Lie N, ‖X‖ = 1 → ∀ H : HaarChart N,
    ∀ G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ, IsTreeInv0 K (Fd.Winf 0) X G0 →
      (∀ nt : ℕ, F2AbsConv K (Fd.Winf 0) (Fd.Winf 1) (Fd.Winf 2) H X G.tgZ G.onZ G0 nt) ∧
      Fd.ainf 2 = 2 * frakF2 K (Fd.Winf 0) (Fd.Winf 1) (Fd.Winf 2) H X G.tgZ G.onZ G0 2

end FieldEnergy

namespace Kernels

/-- **l.kernels** (B:188-204): for `R ≥ 2` there are the families `𝒢_R`, `𝒮_R` with (e.kernelid) and (i)-(iii)
(`IsFundSol`, AppBLat). Stated for every `X` with `‖X‖ ≤ 1`, since the joint space uses it on the fine lattice for
`X/b²` (B:418, "with the length `bR` in fine units"; the paper rescales `t`). The proof uses x.spin (B:128-146). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ ≤ 1 →
    ∃ G : ℝ → TKer N (Link ℤ) (Link ℤ), ∃ S : ℝ → TKer N (Pt ℤ) (Pt ℤ), IsFundSol (Fd.Winf 0).toLocalTerms X G S

end Kernels

namespace Graphs

/-- **x.graphs** (e.graphs) (B:17, B:306-319): the orthogonal and the tree gauge are gauge conditions (B:17, with
inverses `invZ`, `invT`; M3A finding 4); for the orthogonal gauge the pair of (e.graphs) exists (`IsGraphsPair`,
unique), it is a pair for the translations of the coarse lattice and decays exponentially in transport frames
(B:308), all sums of `ℱ_∞` and of the tadpole converge absolutely for it (`LoopSpace.AbsConv`) and so does
`⟨𝔭,𝒢𝔭⟩` per coarse cell (`TadpolePairAbsConv`, asked only here; M3C finding 3) — the domain of `graphsRHS` — and
`[tⁿ]𝔉₂ = [tⁿ](b⁴W°_{∞,2}(U^{(t/b²)}) + ℱ_∞(𝒢,𝒩) - ½⟨𝔭,𝒢𝔭⟩)`, `n ≤ 2`. The proof uses `F2AbsConv` of
l.fieldenergy at the orders `n ≤ 2`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 → ∀ H : HaarChart N,
  (∃ (invZ : Field ℤ (SU N) → GLab N → GLab N → ℝ)
    (invT : (L : ℕ+) → Field (Torus L) (SU N) → Pt (Torus L) × LieIdx N → Pt (Torus L) × LieIdx N → ℝ),
    IsGaugeCond K.b (orthoGauge K.b invZ invT)) ∧
  (∃ (invZ : Field ℤ (SU N) → GLab N → FLab N → ℝ)
    (invT : (L : ℕ+) → Field (Torus L) (SU N) → Pt (Torus L) × LieIdx N → Link (Torus L) × LieIdx N → ℝ),
    IsGaugeCond K.b (treeGauge K.b invZ invT)) ∧
  ∀ (invZ : Field ℤ (SU N) → GLab N → GLab N → ℝ)
    (invT : (L : ℕ+) → Field (Torus L) (SU N) → Pt (Torus L) × LieIdx N → Pt (Torus L) × LieIdx N → ℝ),
    IsGaugeCond K.b (orthoGauge K.b invZ invT) →
  ∀ G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ, IsTreeInv0 K (Fd.Winf 0) X G0 →
    (∃ G Nk, IsGraphsPair K (Fd.Winf 0) X G Nk) ∧
    ∀ G Nk, IsGraphsPair K (Fd.Winf 0) X G Nk →
      IsPairOn (fineX K.b X) (InCoarseZ K.b) (fineKker K (Fd.Winf 0) X) (fineD K.b X) (intOne K.b) G Nk ∧
      G.ExpDecay (fineX K.b X) linkSites linkSites ∧ Nk.ExpDecay (fineX K.b X) ptSites linkSites ∧
      (fineLattice K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X).AbsConv G.labFF Nk.labGF (fun _ => 1) ∧
      (fineLattice K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms H X).TadpolePairAbsConv G.labFF Nk.labGF ∧
      ∀ n : Fin 3, frakF2 K (Fd.Winf 0) (Fd.Winf 1) (Fd.Winf 2) H X (orthoGauge K.b invZ invT).tgZ
          (orthoGauge K.b invZ invT).onZ G0 n =
        graphsRHS K (Fd.Winf 0) (Fd.Winf 1).toLocalTerms (Fd.Winf 2).toLocalTerms H X G Nk n

end Graphs

namespace Ward

/-- **l.ward** (B:343-357) on both spaces of B:267: one lattice (`oneLattice`, pairs `IsPair`) and the joint space
(`jointSpace`, pairs `IsPairS` for the coarse translations with `I_g = I`). On one lattice the tadpole of every pair
vanishes (B:291-292; M3A finding 4). For every cutoff, `R ≥ 2` and pair, all sums of `ℱ_R` and of the tadpole
converge absolutely (B:302-304; M3C finding 3), on both spaces. The stationary gauge identity
`Φ'''[𝒟φ] = -𝒟'_φ(0)*𝒦 - 𝒦𝒟'_φ(0)` (Step 1, B:357 at `A = 0`; used by l.vertex, B:911) holds for `W_{∞,0}` at
`U^{(t)}` at the orders `n ≤ 2`, and for Wilson's action `W_{0,0}` (M2 `PertFlow.W 0 0`) at `t = 0` (M3C finding 5).
`WardOn` (Common) is the clause map of the lemma: the sums converge absolutely (`WardAbsConv`); (e.ward); the
products and sums of the gauge variation by `ℳ` and the change of the tadpole; (e.var) for rapidly decaying `ℳ`,
with its two traces. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 → ∀ H : HaarChart N,
    let IsPrJ := IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b) (jointKker K (Fd.Winf 0) X)
      (jointDker K.b X (l := 0) ![]) TKer.one
    (∀ G Nk, IsPair (Fd.Winf 0).toLocalTerms X G Nk → ∀ (i : FLab N) (n : Fin 3),
      tadpole (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X G Nk i n = 0) ∧
    (∀ χ : ℝ → ℝ, IsCutoff χ → ∀ R : ℝ, 2 ≤ R →
      (∀ G Nk, IsPair (Fd.Winf 0).toLocalTerms X G Nk →
        (oneLattice (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X).AbsConv G.labFF Nk.labGF (chiR χ R)) ∧
      ∀ G Nk, IsPrJ G Nk → (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H).AbsConv G.lab Nk.lab (chiR χ R)) ∧
    (∀ n : Fin 3, StationaryGauge (Fd.Winf 0).toLocalTerms X n) ∧
    StationaryGauge (Fd.W 0 0).toLocalTerms X 0 ∧
    WardOn X linkSites ptSites (oneLattice (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X)
      (Kker (Fd.Winf 0).toLocalTerms X) (Dker0 X) (IsPair (Fd.Winf 0).toLocalTerms X) ∧
    WardOn X (jointLinkSites K.b) (finePtSites K.b) (jointSpace K (Fd.Winf 0) X (Fd.Winf 1) H)
      (jointKker K (Fd.Winf 0) X) (jointDker K.b X (l := 0) ![]) IsPrJ

end Ward

namespace Joint

/-- The restriction `φ ↦ φ|_{ℤ⁴}` (B:396) as a kernel from the fine points to the coarse points: the coarse point
`y` is the fine point `by`. -/
def restrZ (b : ℕ) : TKer N (Pt ℤ) (Pt ℤ) := fun n y x => if n = 0 ∧ x = coarseZ b y then 1 else 0

/-- **x.joint** (new node; running text B:396-449). The products below converge absolutely (`MulSummable`, M3C
finding 5). (1) The second derivative of `Φ` on the joint space is the form `⟨A,𝒦_fA⟩ + ‖B - Q'A‖²` (B:398-400);
(2) `Q'𝒟_f = 𝒟_c(·|_{ℤ⁴})` (B:400); (3) `(𝒟∘*𝒟∘)⁻¹` exists (B:406-408); (4) `𝒢∘` exists (B:410-424); (5) an
interpolation `𝓘` exists (B:428); (6) the gap: at `t = 0`, `⟨A,(𝒦_f + Q'*Q')A⟩ ≥ c‖A‖²` on the range of `Π`
(B:412-420), here for `A = ΠA'` with `A'` of finite support, with `c > 0` chosen before `X`; (7) for the gapped part
of joint data: the minimisation property of `Ĩ` in the form `(I - Π)Ĩ = (I - Π)𝓘`, `Π(𝒦_f + Q'*Q')Ĩ = Q'*` (B:432),
the independence of `Ĩ₀` of the extension `𝓘₀` (`𝓘₀ + E` with internal values and exponential decay, B:439), the
symmetries of a pair and the exponential decay in transport frames of `Ξ_f`, `Ξ_c` and `Ĩ₀` (B:418, B:424, B:439-440;
doubt 2 of M3C: from the equivariance of `Q`, the uniqueness of the gapped inverses and `IsInterp`), `Ĩ₀φ`
restricts to `φ` on `ℤ⁴`, `𝒟_fĨ₀ = Ĩ𝒟_c` (B:434-437), and in the adapted coordinates (B:445-449) `Ξ_c*𝒦Ξ_c = 𝒦_c`
(the second derivative of `F_0`, M2's l.fixedfield (ii) with x.reproduction, B:437) and `Ξ_c*𝒦(A∘,0) = 0` for
`A∘ = ΠA`; (8) for valid joint data, (e.minus) and (e.plus) are pairs on the joint space (B:418-420, B:440-449). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∃ cg : ℝ, 0 < cg ∧ ∀ X : Lie N, ‖X‖ = 1 →
    let W0 := Fd.Winf 0
    let Df := Dker0 (fineX K.b X)
    let Dc := Dker0 X
    let Q := QprimeKer K X
    let Kj := jointKker K W0 X
    ((QprimeKer K X).adj.MulSummable Q ∧ Kj = TKer.jblock (KfQ K W0 X) (-Q.adj) (-Q) TKer.one) ∧
    (Q.MulSummable Df ∧ Dc.MulSummable (restrZ K.b) ∧ Q.mul Df = Dc.mul (restrZ K.b)) ∧
    (∃ So, IsGappedLapInv K X So) ∧ (∀ So, IsGappedLapInv K X So → ∃ Go, IsGcirc K W0 X So Go) ∧
    (∃ I, IsInterp K X I) ∧
    (∀ So, IsGappedLapInv K X So → ∀ (A : Link ℤ → Lie N) (s : Finset (Link ℤ)), (∀ e ∉ s, A e = 0) →
      let PA := (PiCirc K X So).apply 0 A
      let KA := (KfQ K W0 X).apply 0 PA
      (∀ e, Summable fun e' => ‖matAct (KfQ K W0 X 0 e e') (PA e')‖) ∧
      Summable (fun e => ‖PA e‖ ^ 2) ∧ Summable (fun e => inner ℝ (PA e) (KA e)) ∧
      cg * ∑' e, ‖PA e‖ ^ 2 ≤ ∑' e, inner ℝ (PA e) (KA e)) ∧
    (∀ J : JointData N, J.ValidGap K W0 X →
      let Pi := PiCirc K X J.So
      let It := J.Itil K X
      let I0 := Itilde0 K X J.So J.Go J.I
      Df.MulSummable (DcircPlus K X J.So) ∧ J.Go.MulSummable Q.adj ∧ (TKer.one - Pi).MulSummable J.I ∧
      (TKer.one - Pi).MulSummable It ∧ (KfQ K W0 X).MulSummable It ∧ Pi.MulSummable ((KfQ K W0 X).mul It) ∧
      Df.MulSummable (IzeroKer K X) ∧ It.MulSummable Dc ∧
      (DcircPlus K X J.So).MulSummable (Df.mul (IzeroKer K X) - It.mul Dc) ∧ Df.MulSummable I0 ∧
      Kj.MulSummable (XiC It) ∧ (XiC It).adj.MulSummable (Kj.mul (XiC It)) ∧
      Kj.MulSummable (TKer.jcol Pi 0) ∧ (XiC It).adj.MulSummable (Kj.mul (TKer.jcol Pi 0)) ∧
      (TKer.one - Pi).mul It = (TKer.one - Pi).mul J.I ∧ Pi.mul ((KfQ K W0 X).mul It) = Q.adj ∧
      (∀ E : TKer N (Pt ℤ) (Pt ℤ), E.ExpDecay X (finePtSites K.b) ptSites →
        (∀ n x y, InCoarseZ K.b x → E n x y = 0) →
        Itilde0Of K X (IzeroKer K X + E) J.So J.Go J.I = I0) ∧
      (XiF K X).PairSymm X (jointLinkSites K.b) (fineLinkSites K.b) ∧
      (XiF K X).ExpDecay X (jointLinkSites K.b) (fineLinkSites K.b) ∧
      (XiC It).PairSymm X (jointLinkSites K.b) linkSites ∧ (XiC It).ExpDecay X (jointLinkSites K.b) linkSites ∧
      I0.PairSymm X (finePtSites K.b) ptSites ∧ I0.ExpDecay X (finePtSites K.b) ptSites ∧
      (∀ (n : Fin 3) (y y' : Pt ℤ), I0 n (coarseZ K.b y) y' = if n = 0 ∧ y = y' then 1 else 0) ∧
      Df.mul I0 = It.mul Dc ∧
      (XiC It).adj.mul (Kj.mul (XiC It)) = Kker W0.toLocalTerms X ∧
      (XiC It).adj.mul (Kj.mul (TKer.jcol Pi 0)) = 0) ∧
    ∀ J : JointData N, J.Valid K W0 X → ∀ R : ℝ, 2 ≤ R →
      let It := J.Itil K X
      (J.Gf K.b (K.b * R)).MulSummable (XiF K X).adj ∧
      (XiF K X).MulSummable ((J.Gf K.b (K.b * R)).mul (XiF K X).adj) ∧
      (J.Gc R).MulSummable (XiC It).adj ∧ (XiC It).MulSummable ((J.Gc R).mul (XiC It).adj) ∧
      (J.Sf K.b (K.b * R)).MulSummable Df.adj ∧ (J.Sc R).MulSummable Dc.adj ∧
      (DcircPlus K X J.So).MulSummable J.I ∧
      (Itilde0 K X J.So J.Go J.I).MulSummable ((J.Sc R).mul Dc.adj) ∧
      IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b) Kj
          (jointDker K.b X (l := 0) ![]) TKer.one (J.pairMinus K X R).1 (J.pairMinus K X R).2 ∧
      IsPairS X (fun _ => True) (jointLinkSites K.b) (finePtSites K.b) Kj
          (jointDker K.b X (l := 0) ![]) TKer.one (J.pairPlus K X R).1 (J.pairPlus K X R).2

end Joint

namespace Slow

/-- **l.slow** (B:451-468): at `t = 0`, for small `k` (coarse units), `Q̂'(k)𝔰 = I + O(|k|²)` (the symbol at a coarse
link of direction `i`, against the constant fine field of direction `i'`: weight `b⁻¹` on the fine links of
direction `i'`), `Ĩ^(k) = 𝔰 + O(|k|²)`, `Ĩ₀^(k) = 1 + O(|k|²)`; so `Q'`, `Ĩ`, `b⁻²Ĩ*` reproduce the affine fields and
`Ĩ₀` the affine functions. The sums of the three symbols converge absolutely (`SymbolSummable`; M3C finding 5). The
proof uses x.joint and M2's l.flowseries (B:463-468). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 →
  ∀ J : JointData N, J.ValidGap K (Fd.Winf 0) X →
    SymbolSummable (QprimeKer K X) (fun _ => 1) ∧ SymbolSummable (J.Itil K X) (fun _ => 1) ∧
    SymbolSummable (Itilde0 K X J.So J.Go J.I) (fun _ => 1) ∧
    EqModK2 (fun k (f : Link ℤ × Dir) => symbolAt linkSites (fineLinkSites K.b) (QprimeKer K X)
        (fun e => if e.2 = f.2 then (K.b : ℝ)⁻¹ else 0) k f.1)
      (fun _ f => if f.1.2 = f.2 then 1 else 0) ∧
    EqModK2 (fun k (p : Link ℤ × Dir) => symbolAt (fineLinkSites K.b) linkSites (J.Itil K X)
        (fun f => if f.2 = p.2 then 1 else 0) k p.1)
      (fun _ p => if p.1.2 = p.2 then ((K.b : ℂ)⁻¹) • (1 : Matrix (LieIdx N) (LieIdx N) ℂ) else 0) ∧
    EqModK2 (fun k x => symbolAt (finePtSites K.b) ptSites (Itilde0 K X J.So J.Go J.I) (fun _ => 1) k x)
      (fun _ _ => 1) ∧
    (QprimeKer K X).ReproducesAffine linkSites.pos (fun _ => 1) Prod.snd (fineLinkSites K.b).pos
      (fun _ => (K.b : ℝ)⁻¹) Prod.snd ∧
    (J.Itil K X).ReproducesAffine (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd linkSites.pos
      (fun _ => 1) Prod.snd ∧
    ((((K.b : ℝ) ^ 2)⁻¹) • (J.Itil K X).adj).ReproducesAffine linkSites.pos (fun _ => 1) Prod.snd
      (fineLinkSites K.b).pos (fun _ => (K.b : ℝ)⁻¹) Prod.snd ∧
    (Itilde0 K X J.So J.Go J.I).ReproducesAffineFun (finePtSites K.b).pos ptSites.pos

end Slow

namespace Compositions

/-- The kernel with the lead of B:480 at the first label: its value in transport frames between `s` and `s'` is
`|s|F_i(x)` at the displacement `x`, `i` the direction of `s` (`none` for a point, `|s| = 1`), from functions `F_i`
of the type of the second label. -/
def leadL (b : ℕ) (X : Lie N) (κ κ' : JSpace)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) :
    TKer N κ.Ty κ'.Ty :=
  TKer.ofFrame X (κ.sites b) (κ'.sites b) fun t s s' =>
    κ.len b s • ∑ j : Fin 3, (t ^ (j : ℕ)) • fun α β =>
      Fl (κ.dir s) R j (κ'.typ b s') α β ((κ.sites b).pos s - (κ'.sites b).pos s')

/-- The kernel with the lead at the second label (B:485, `FJ*`): `|s'|F_{i'}(x)`, `i'` the direction of `s'`, from
functions of the type of the first label. -/
def leadR (b : ℕ) (X : Lie N) (κ' κ : JSpace)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) :
    TKer N κ'.Ty κ.Ty :=
  TKer.ofFrame X (κ'.sites b) (κ.sites b) fun t s' s =>
    κ.len b s • ∑ j : Fin 3, (t ^ (j : ℕ)) • fun α β =>
      Fl (κ.dir s) R j (κ'.typ b s') α β ((κ'.sites b).pos s' - (κ.sites b).pos s)

/-- **The lead functions** (B:480, "a function which does not depend on the type"): for each direction (or none),
`j ≤ 2`, type of the other label and colour indices, one smooth function on `ℝ⁴` with the bounds of `O_a`, uniformly in
`R ≥ 2`: at most `C(1 + log R)^C` on `|x| ≤ 1` and the derivative bounds at `|x| ≥ 1` (M3B finding 2, M3C finding 1:
without the bound near the origin a lead of size `e^R` between the lattice displacements refutes the lemma), and as
a matrix in the colour indices it commutes with `ad_X` at every point (the kernels of B:104 in transport frames; M3C
finding 1). -/
def IsLeadFun (X : Lie N) (a : ℤ)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, ∃ Cq : ℕ → ℝ, ∀ o R j τ, 2 ≤ R →
    (∀ y : Dir → ℝ, Commute (adMat X) (fun α β => Fl o R j τ α β y)) ∧ ∀ α β, ContDiff ℝ ∞ (Fl o R j τ α β) ∧
    (∀ y : Dir → ℝ, enorm4 y ≤ 1 → |Fl o R j τ α β y| ≤ C * (1 + Real.log R) ^ C) ∧
    ∀ (q : ℕ) (y : Dir → ℝ), 1 ≤ enorm4 y → ‖iteratedFDeriv ℝ q (Fl o R j τ α β) y‖ ≤
      Cq q * enorm4 y ^ ((a : ℝ) - 4 + 2 * (j : ℕ) - q) * (1 + Real.log R + Real.log (2 + enorm4 y)) ^ C

/-- The affine field or function `f` on a space of labels (B:404): `|e|(c_i + Σ_k x_k d_{ki})` on a link `e` of the
direction `i` at the position `x`, and `c + Σ_k x_k d_k` on a point (the index `none`). -/
def jAffine (b : ℕ) (κ : JSpace) (c : Option Dir → Lie N) (d : Dir → Option Dir → Lie N) : κ.Ty → Lie N :=
  fun s => κ.len b s • (c (κ.dir s) + ∑ k, (κ.sites b).pos s k • d k (κ.dir s))

/-- **l.compositions** (B:470-486) for `J` from the labels `κ₀` to the labels `κ` (any of the five spaces of
`JSpace`), decaying exponentially in transport frames and with the symmetries of B:104 (magnetic translations by the
coarse vectors, `ad_X`; M3A finding 1). First the closure of B:474 (M3C finding 1), without lead assumptions: for an
`O_a` family `F` the products `JF` and `FJ*` converge absolutely and are `O_a`. Then for `F` an `O_a` family whose
entries are, up to `O_{a-2}`, given by lead functions (`IsLeadFun`, `leadL`): the products converge absolutely;
(i) if `J` annihilates the constant fields (functions) at `t = 0`, `JF` is `O_{a-1}`; if also the affine ones,
`O_{a-2}`; (ii) if `J` reproduces the affine fields (functions) at `t = 0`, `JF` has the same lead up to `O_{a-2}`.
The same for `FJ*` with the lead at the second label of `F` (`leadR`, B:485). The remark of B:485 on coarse first
labels follows from the definition of `O_a`. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (b : ℕ), 1 ≤ b → ∀ X : Lie N, ‖X‖ = 1 → ∀ (κ κ₀ κ' : JSpace) (a : ℤ) (J : TKer N κ.Ty κ₀.Ty),
    J.ExpDecay X (κ.sites b) (κ₀.sites b) → J.CommMagnetic X (κ.sites b) (κ₀.sites b) → J.CommColourX X →
    (∀ F : ℝ → TKer N κ₀.Ty κ'.Ty, IsClassO X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) a F →
      (∀ R : ℝ, 2 ≤ R → J.MulSummable (F R)) ∧
      IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) a (fun R => J.mul (F R))) ∧
    (∀ F : ℝ → TKer N κ'.Ty κ₀.Ty, IsClassO X (κ'.sites b) (κ₀.sites b) (κ'.typ b) (κ₀.typ b) a F →
      (∀ R : ℝ, 2 ≤ R → (F R).MulSummable J.adj) ∧
      IsClassO X (κ'.sites b) (κ.sites b) (κ'.typ b) (κ.typ b) a (fun R => (F R).mul J.adj)) ∧
    (∀ (F : ℝ → TKer N κ₀.Ty κ'.Ty)
        (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ),
      IsLeadFun X a Fl →
      IsClassO X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) a F →
      IsClassO X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) (a - 2) (fun R => F R - leadL b X κ₀ κ' Fl R) →
      (∀ R : ℝ, 2 ≤ R → J.MulSummable (F R)) ∧
      ((∀ c, J.MapsAtZero (jAffine b κ₀ c 0) 0) →
          IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) (a - 1) (fun R => J.mul (F R))) ∧
      ((∀ c d, J.MapsAtZero (jAffine b κ₀ c d) 0) →
          IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) (a - 2) (fun R => J.mul (F R))) ∧
      ((∀ c d, J.MapsAtZero (jAffine b κ₀ c d) (jAffine b κ c d)) →
          IsClassO X (κ.sites b) (κ'.sites b) (κ.typ b) (κ'.typ b) (a - 2)
            (fun R => J.mul (F R) - leadL b X κ κ' Fl R))) ∧
    ∀ (F : ℝ → TKer N κ'.Ty κ₀.Ty)
        (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ),
      IsLeadFun X a Fl →
      IsClassO X (κ'.sites b) (κ₀.sites b) (κ'.typ b) (κ₀.typ b) a F →
      IsClassO X (κ'.sites b) (κ₀.sites b) (κ'.typ b) (κ₀.typ b) (a - 2) (fun R => F R - leadR b X κ' κ₀ Fl R) →
      (∀ R : ℝ, 2 ≤ R → (F R).MulSummable J.adj) ∧
      ((∀ c, J.MapsAtZero (jAffine b κ₀ c 0) 0) →
          IsClassO X (κ'.sites b) (κ.sites b) (κ'.typ b) (κ.typ b) (a - 1) (fun R => (F R).mul J.adj)) ∧
      ((∀ c d, J.MapsAtZero (jAffine b κ₀ c d) 0) →
          IsClassO X (κ'.sites b) (κ.sites b) (κ'.typ b) (κ.typ b) (a - 2) (fun R => (F R).mul J.adj)) ∧
      ((∀ c d, J.MapsAtZero (jAffine b κ₀ c d) (jAffine b κ c d)) →
          IsClassO X (κ'.sites b) (κ.sites b) (κ'.typ b) (κ.typ b) (a - 2)
            (fun R => (F R).mul J.adj - leadR b X κ' κ Fl R))

end Compositions

namespace TwoVertices

/-- The types of the joint sites (`sType`). -/
abbrev STyp : Type := (Bool × Pt ℤ × Dir) ⊕ Pt ℤ

/-- The line of B:526 with the lead at the first label `s` (at the first vertex): `|s|` times a function of the
direction of `s` (`none` for a point), of the type of the other label and of the displacement (transport frames). -/
def lineLead (b : ℕ) (X : Lie N)
    (f : Option Dir → ℝ → Fin 3 → STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) : TKer N JSite JSite :=
  TKer.ofFrame X (jointSiteSites b) (jointSiteSites b) fun t s s' =>
    sLen b s • ∑ j : Fin 3, (t ^ (j : ℕ)) • fun α β =>
      f (sDir s) R j (sType b s') α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s')

/-- The line of B:526 with the lead at the second label `s'` (at the second vertex, for the exchanged form of (ii)). -/
def lineLeadR (b : ℕ) (X : Lie N)
    (f : Option Dir → ℝ → Fin 3 → STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) : TKer N JSite JSite :=
  TKer.ofFrame X (jointSiteSites b) (jointSiteSites b) fun t s s' =>
    sLen b s' • ∑ j : Fin 3, (t ^ (j : ℕ)) • fun α β =>
      f (sDir s') R j (sType b s) α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s')

/-- The line of B:530: `|s||s'|` times a function of the two directions and of the displacement. -/
def lineLead2 (b : ℕ) (X : Lie N)
    (f : Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ) : TKer N JSite JSite :=
  TKer.ofFrame X (jointSiteSites b) (jointSiteSites b) fun t s s' =>
    (sLen b s * sLen b s') • ∑ j : Fin 3, (t ^ (j : ℕ)) • fun α β =>
      f (sDir s) (sDir s') R j α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s')

/-- The summand of `cellSum0` at a configuration. -/
def cellSum0Summand (b : ℕ) {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) (p : (Fin (k + 3) → JSlot N) → ℝ)
    (c : Fin 3 → Option Dir → Lie N) (cfg : Fin (k + 3) → JSlot N) : ℝ :=
  if sCellPt b (cfg 0).1 = 0 then
    p cfg * V cfg 0 * ∏ a : Fin 3, sLen b (cfg (Fin.castLE (by omega) a)).1 *
      inner ℝ (lieBasis N (cfg (Fin.castLE (by omega) a)).2) (c a (sDir (cfg (Fin.castLE (by omega) a)).1))
  else 0

/-- The sum over the configurations in the cell of the cell point `0` (B:527, M3R §Errata) of `p` times the
coefficient at `t = 0` of a vertex whose three line slots are evaluated at the fields with the components `|s|c_{a,i}`
(`i` the direction of the site `s`, `none` for a point). -/
def cellSum0 (b : ℕ) {k : ℕ} (V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ) (p : (Fin (k + 3) → JSlot N) → ℝ)
    (c : Fin 3 → Option Dir → Lie N) : ℝ :=
  ∑' cfg : Fin (k + 3) → JSlot N, cellSum0Summand b V p c cfg

/-- A weight factor depends only on the configuration relative to its cell point (B:523-530; the factor at the
exchanged vertex, M3R §Errata B:523-530). -/
def ShiftInv (b : ℕ) {k : ℕ} (p : (Fin k → JSlot N) → ℝ) : Prop :=
  ∀ (u : Pt ℤ) (cfg : Fin k → JSlot N), p (shiftCfg b u cfg) = p cfg

/-- **l.twovertices** (B:513-532) on the joint space: two vertices, families in `R` (`IsVertex`: covariant,
exponentially decaying in transport frames uniformly in `R`; field and gauge slots; M3C finding 7), three lines of
the sizes `S_a` (`TKer.HasSize` on the joint sites; sizes are nonnegative), a weight at most `Ψ(1+d)^C`, and a
summand which vanishes unless `R - C(1+d) ≤ |x| ≤ 2R + C(1+d)`, `x` the difference of the cell points. The summands
are absolutely summable, and so are the sums `cellSum0` for every factor `p` with a polynomial bound (by the
exponential decay of the vertices; M3C finding 7); (i) `[t²]` of the sum is at most `CΨS₁S₂S₃R⁸(1 + log R)^C`;
(ii) with (a)-(c) at the first vertex the bound gains `R⁻¹`, and the same with the vertices exchanged (the factor `p`
at the second vertex invariant under the coarse translations; M3R §Errata); (iii) with (a), (c) at both vertices and
the lines `|s||s'|f_{ii'}` up to the size `S_aR⁻²` it gains `R⁻²`. The factors `p` and the separated weights may
depend on `R`, with bounds uniform in `R` and the cancellation (c) for each `R` (M3C finding 7). The lead functions are
smooth of the size `S_a` (`HasSizeFun`; M3B finding 3). The paper's `(log R)^C` is written `(1 + log R)^C` (M3B
finding 1). The weights may depend on the colours (the frame argument then expands the slot transports, M3C finding
7). -/
def Stmt (N : ℕ) : Prop :=
  ∀ (b : ℕ), 1 ≤ b → ∀ X : Lie N, ‖X‖ = 1 → ∀ (k₁ k₂ : ℕ) (V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ)
    (V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ), IsVertex b X V₁ → IsVertex b X V₂ →
  ∀ (L : Fin 3 → ℝ → TKer N JSite JSite) (Sz : Fin 3 → ℝ → ℝ) (Ψ : ℝ → ℝ)
    (w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ) (C₀ : ℝ),
    (∀ R, 2 ≤ R → 0 ≤ Ψ R) →
    (∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (L a) (Sz a)) →
    (∀ R c₁ c₂, 2 ≤ R → |w R c₁ c₂| ≤ Ψ R * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ^ C₀) →
    (∀ R n c₁ c₂, 2 ≤ R → twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n (c₁, c₂) ≠ 0 →
      R - C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ≤
          enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ∧
        enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ≤
          2 * R + C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂))) →
    let bound := fun (g : ℝ → ℝ) => ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R →
      |twoVertexSum b (V₁ R) (V₂ R) (fun a => L a R) (w R) 2| ≤
        C * g R * Ψ R * Sz 0 R * Sz 1 R * Sz 2 R * R ^ 8 * (1 + Real.log R) ^ C
    (∀ R : ℝ, 2 ≤ R → ∀ n, Summable fun p => |twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n p|) ∧
    (∀ (p : ℝ → (Fin (k₁ + 3) → JSlot N) → ℝ), (∀ R c₁, 2 ≤ R → |p R c₁| ≤ (1 + cfgDist b c₁) ^ C₀) →
      ∀ R : ℝ, 2 ≤ R → ∀ c, Summable fun cfg => |cellSum0Summand b (V₁ R) (p R) c cfg|) ∧
    (∀ (p : ℝ → (Fin (k₂ + 3) → JSlot N) → ℝ), (∀ R c₂, 2 ≤ R → |p R c₂| ≤ (1 + cfgDist b c₂) ^ C₀) →
      ∀ R : ℝ, 2 ≤ R → ∀ c, Summable fun cfg => |cellSum0Summand b (V₂ R) (p R) c cfg|) ∧
    bound (fun _ => 1) ∧
    (∀ (p : ℝ → (Fin (k₁ + 3) → JSlot N) → ℝ) (w' : ℝ → Pt ℤ → (Fin (k₂ + 3) → JSlot N) → ℝ)
        (f : Fin 3 → Option Dir → ℝ → Fin 3 → STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ),
      (∀ R c₁ c₂, w R c₁ c₂ = p R c₁ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) c₂) →
      (∀ R c₁, 2 ≤ R → |p R c₁| ≤ (1 + cfgDist b c₁) ^ C₀) →
      (∀ R y c₂, 2 ≤ R → |w' R y c₂| ≤ Ψ R * (1 + cfgDist b c₂) ^ C₀) →
      (∀ a o τ α β, HasSizeFun (fun R j => f a o R j τ α β) (Sz a)) →
      (∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
        (fun R => L a R - lineLead b X (f a) R) (fun R => Sz a R * R⁻¹)) →
      (∀ R, 2 ≤ R → ∀ c, cellSum0 b (V₁ R) (p R) c = 0) →
      bound fun R => R⁻¹) ∧
    (∀ (p : ℝ → (Fin (k₂ + 3) → JSlot N) → ℝ) (w' : ℝ → Pt ℤ → (Fin (k₁ + 3) → JSlot N) → ℝ)
        (f : Fin 3 → Option Dir → ℝ → Fin 3 → STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ),
      (∀ R c₁ c₂, w R c₁ c₂ = p R c₂ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) c₁) →
      (∀ R, 2 ≤ R → ShiftInv b (p R)) →
      (∀ R c₂, 2 ≤ R → |p R c₂| ≤ (1 + cfgDist b c₂) ^ C₀) →
      (∀ R y c₁, 2 ≤ R → |w' R y c₁| ≤ Ψ R * (1 + cfgDist b c₁) ^ C₀) →
      (∀ a o τ α β, HasSizeFun (fun R j => f a o R j τ α β) (Sz a)) →
      (∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
        (fun R => L a R - lineLeadR b X (f a) R) (fun R => Sz a R * R⁻¹)) →
      (∀ R, 2 ≤ R → ∀ c, cellSum0 b (V₂ R) (p R) c = 0) →
      bound fun R => R⁻¹) ∧
    ∀ (p₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → ℝ) (p₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → ℝ) (w' : ℝ → Pt ℤ → ℝ)
        (f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ),
      (∀ R c₁ c₂, w R c₁ c₂ = p₁ R c₁ * p₂ R c₂ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) →
      (∀ R, 2 ≤ R → ShiftInv b (p₂ R)) →
      (∀ R c₁, 2 ≤ R → |p₁ R c₁| ≤ (1 + cfgDist b c₁) ^ C₀) →
      (∀ R c₂, 2 ≤ R → |p₂ R c₂| ≤ (1 + cfgDist b c₂) ^ C₀) →
      (∀ R y, 2 ≤ R → |w' R y| ≤ Ψ R) →
      (∀ a o o' α β, HasSizeFun (fun R j => f a o o' R j α β) (Sz a)) →
      (∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
        (fun R => L a R - lineLead2 b X (f a) R) (fun R => Sz a R * R⁻¹ ^ 2)) →
      (∀ R, 2 ≤ R → ∀ c, cellSum0 b (V₁ R) (p₁ R) c = 0) → (∀ R, 2 ≤ R → ∀ c, cellSum0 b (V₂ R) (p₂ R) c = 0) →
      bound fun R => R⁻¹ ^ 2

end TwoVertices

namespace Ends

/-- **l.ends** (B:559-565): for valid joint data (the families of l.kernels on the coarse lattice, at the flux
`b⁻²t` on the fine lattice, the gapped inverses and an interpolation), the sums of `𝒱_R(0)`, `𝒱_R(1)` converge
absolutely (`CalVAbsConv`), `2[t²]𝒱_R(0) = ℰ_{bR} + O(R⁻¹(1 + log R)^C)` and
`2[t²]𝒱_R(1) = a_{∞,2} + ℰ_R + O(R⁻¹(1 + log R)^C)`, `ℰ` the energy of one lattice (e.energy) with the coarse
families. The paper's `O(R⁻¹(log R)^C)` is written with `(1 + log R)^C` (M3B finding 1). The constant comes after the
flow, the cutoff and the joint data (whose families have no fixed bounds), and before the unit vector `X` and the
Haar chart (B:6, CONSTANTS rule 3; M3C finding 7); the joint data are therefore quantified before `X`, for which they
are valid. The proof uses x.reproduction (B:603) and the convergence of the one-lattice energies of l.ward (B:304). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ J : JointData N, ∃ C : ℝ,
    ∀ X : Lie N, ‖X‖ = 1 → J.Valid K (Fd.Winf 0) X → ∀ H : HaarChart N, ∀ R : ℝ, 2 ≤ R →
      J.CalVAbsConv K (Fd.Winf 0) X (Fd.Winf 1) H χ R 0 ∧ J.CalVAbsConv K (Fd.Winf 0) X (Fd.Winf 1) H χ R 1 ∧
      |2 * J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 0 2 -
          energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ J.Gc J.Sc (K.b * R)| ≤ C * R⁻¹ * (1 + Real.log R) ^ C ∧
      |2 * J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 1 2 -
          (Fd.ainf 2 + energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ J.Gc J.Sc R)| ≤ C * R⁻¹ * (1 + Real.log R) ^ C

end Ends

namespace Generator

/-- **l.generator** (B:656-664): `𝒢₋`, `𝒢₊` are `𝕊G̊_R𝕊* + O₀` (`sGsKer`, zero at coincident midpoints), `𝒩₋`, `𝒩₊` are
`O₁`; there is `ℳ₁` (joint fields to gauge parameters, the symmetries of a pair) whose products in the gauge variation
converge absolutely (`𝒟ℳ₁`, `ℳ₁*𝒟*`, `ℳ₁𝒦`; M3C finding 5) with `δ𝒢 = -𝒟ℳ₁ - ℳ₁*𝒟*`, `δ𝒩 = ℳ₁𝒦`
(`δ = (+) - (-)`), `ℳ₁` is `O₁`, and there is an `O₁` kernel `ℳ_c` (joint fields to functions on `ℤ⁴`) with `𝓘₀ℳ_c`
absolutely convergent and `ℳ₁ - 𝓘₀ℳ_c` in `O₀`. Sites and types of `JSpace` (the labels of l.compositions). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 →
  ∀ J : JointData N, J.Valid K (Fd.Winf 0) X →
    let jl := JSpace.joint.sites K.b
    let fp := JSpace.fineP.sites K.b
    let cp := JSpace.coarseP.sites K.b
    let tl := JSpace.joint.typ K.b
    let tf := JSpace.fineP.typ K.b
    let tc := JSpace.coarseP.typ K.b
    let D := jointDker K.b X (l := 0) ![]
    IsClassO X jl jl tl tl 0 (fun R => (J.pairMinus K X R).1 - sGsKer K.b X R) ∧
    IsClassO X jl jl tl tl 0 (fun R => (J.pairPlus K X R).1 - sGsKer K.b X R) ∧
    IsClassO X fp jl tf tl 1 (fun R => (J.pairMinus K X R).2) ∧
    IsClassO X fp jl tf tl 1 (fun R => (J.pairPlus K X R).2) ∧
    ∃ M1 : ℝ → TKer N (Pt ℤ) JLink,
      (∀ R : ℝ, 2 ≤ R → (M1 R).PairSymm X fp jl ∧
        D.MulSummable (M1 R) ∧ (M1 R).adj.MulSummable D.adj ∧ (M1 R).MulSummable (jointKker K (Fd.Winf 0) X) ∧
        (J.pairPlus K X R).1 - (J.pairMinus K X R).1 = -(D.mul (M1 R)) - (M1 R).adj.mul D.adj ∧
        (J.pairPlus K X R).2 - (J.pairMinus K X R).2 = (M1 R).mul (jointKker K (Fd.Winf 0) X)) ∧
      IsClassO X fp jl tf tl 1 M1 ∧
      ∃ Mc : ℝ → TKer N (Pt ℤ) JLink, (∀ R : ℝ, 2 ≤ R → (IzeroKer K X).MulSummable (Mc R)) ∧
        IsClassO X cp jl tc tl 1 Mc ∧ IsClassO X fp jl tf tl 0 (fun R => M1 R - (IzeroKer K X).mul (Mc R))

end Generator

namespace Compare

/-- **l.compare** (B:713-719): for valid joint data the sums of `𝒱_R(ϑ)` converge absolutely for `0 ≤ ϑ ≤ 1`
(`CalVAbsConv`), and `[t²](𝒱_R(1) - 𝒱_R(0)) = O(R⁻¹(1 + log R)^C)` (M3B finding 1). The constant comes after the
flow, the cutoff and the joint data, and before the unit vector `X` and the Haar chart (B:6, CONSTANTS rule 3; M3C
finding 7). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ J : JointData N, ∃ C : ℝ,
    ∀ X : Lie N, ‖X‖ = 1 → J.Valid K (Fd.Winf 0) X → ∀ H : HaarChart N, ∀ R : ℝ, 2 ≤ R →
      (∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ 1 → J.CalVAbsConv K (Fd.Winf 0) X (Fd.Winf 1) H χ R ϑ) ∧
      |J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 1 2 - J.calV K (Fd.Winf 0) X (Fd.Winf 1) H χ R 0 2| ≤
        C * R⁻¹ * (1 + Real.log R) ^ C

end Compare

end YMFlow.M3
