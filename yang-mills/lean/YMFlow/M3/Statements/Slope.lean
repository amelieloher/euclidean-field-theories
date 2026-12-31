module

public import YMFlow.M3.Statements.Common

/-!
# M3 statements II: the derivative in the length, the integral and p.twoloop

Nodes l.polygen (B:778-785), l.planes (B:803-809), l.reduction (B:830-838), l.insert (B:865-868, with the support
clause), l.vertex (B:892-902), l.annulus (B:957-963), l.colour (B:1005-1014), x.table (B:1022-1109; split
into `Table.Point` and `Table.Integral`, M3B finding 5; the rows of the table in `Table.Point`, M3C finding 8) and
p.twoloop (11:467-474). On one lattice with the pair `(𝒢_R,𝒩_R)` of l.kernels (`IsFundSol`, `𝒩_R = 𝒮_R𝒟*`).
Constants come after the flow, the cutoff and the given families without fixed bounds, and before the unit vector
and the Haar chart where the data allow it (B:6, CONSTANTS rule 3; M3C finding 7).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

open scoped ContDiff

namespace YMFlow.M3

variable {N : ℕ} {ε : ℝ}

namespace PolyGen

/-- **l.polygen** (B:778-785): `ℳ̇` (AppBFun `MdotKer`) has the symmetries of a pair; up to `t²`, `ℳ̇𝒦 = 0`; in
transport frames `-𝒟ℳ̇ - ℳ̇*𝒟*` is the polynomial (e.polygen) (`polygenRHS`) at the displacement of the midpoints.
The proof uses the common computation x.spin (e.spin, B:128-146; M3C finding 5). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 →
    (MdotKer X).PairSymm X ptSites linkSites ∧
    (MdotKer X).MulSummable (Kker (Fd.Winf 0).toLocalTerms X) ∧
    (MdotKer X).mul (Kker (Fd.Winf 0).toLocalTerms X) = 0 ∧
    ∀ (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N),
      taylorCoeff j (fun t => (-((Dker0 X).mul (MdotKer X)) - (MdotKer X).adj.mul (Dker0 X).adj).frame X
          linkSites linkSites t e e' α β) =
        taylorCoeff j (fun t => polygenRHS X t e.2 e'.2 (midpt e - midpt e') α β)

end PolyGen

namespace Planes

/-- **l.planes** (B:803-809): with `Σ`, `𝒴` of `(𝒢_R,𝒩_R)` (inside `functionalVar`, (e.var)), the two traces of
(e.var) for the compactly supported variations `χ_R(𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*)`, `χ_R𝒩̇` converge absolutely
(`FunctionalVarAbsConv`; M3C finding 3) and
`[t²](½Tr(Σχ_R(𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*)) + Tr(χ_R𝒩̇𝒴)) = 0` for `R ≥ 2`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ = 1 → ∀ (H : HaarChart N) (χ : ℝ → ℝ),
    IsCutoff χ → ∀ (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)),
    IsFundSol (Fd.Winf 0).toLocalTerms X G S → ∀ R : ℝ, 2 ≤ R →
      let dG := (GdotKer X + (Dker0 X).mul (MdotKer X) + (MdotKer X).adj.mul (Dker0 X).adj).cutoff linkSites
        linkSites (chiR χ R)
      let dN := (NdotKer X).cutoff ptSites linkSites (chiR χ R)
      FunctionalVarAbsConv (oneLattice (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X) (G R).labFF
        (nOf X (S R)).labGF dG.labFF dN.labGF ∧
      functionalVar (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X (G R) (nOf X (S R)) dG dN 2 = 0

end Planes

namespace Reduction

/-- **l.reduction** (B:830-838): the sums of (e.reduction) converge absolutely; `R ↦ [t²]ℱ_R(𝒢_R,𝒩_R)` is
differentiable in `log R` on `[log 2, ∞)` (one-sided at `log 2`: the families are given for `R ≥ 2` only; M3A
finding 3), and up to an error smaller than every power of `R⁻¹` its derivative is `[t²]` of (e.reduction)
`ℱ^{-2χ^{⟨1⟩}}(𝒢_R,𝒩_R) + ∂ℱ^{χ_R}[𝒢̇,𝒩̇] - ∂ℱ¹[χ_R𝒢̇,χ_R𝒩̇] + ∂ℱ¹[𝒢^χ,𝒩^χ]`. The constants `C k` come
after the flow, the cutoff and the families (which have no fixed bounds), and before the unit vector `X` and the Haar
chart (B:6, CONSTANTS rule 3; M3C finding 7); the families are therefore quantified before `X`, for which they are
fundamental solutions. The proof uses the convergence of the cut functional of l.ward (B:304). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ χ : ℝ → ℝ, IsCutoff χ →
    ∀ (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)), ∃ C : ℕ → ℝ,
    ∀ X : Lie N, ‖X‖ = 1 → IsFundSol (Fd.Winf 0).toLocalTerms X G S →
    let W0 := (Fd.Winf 0).toLocalTerms
    let Sp := oneLatticePhi W0 X
    let chiG := fun R => (GdotKer X).cutoff linkSites linkSites (chiR χ R)
    let chiN := fun R => (NdotKer X).cutoff ptSites linkSites (chiR χ R)
    let red := fun R : ℝ =>
      functionalPsi W0 X (fun x => -2 * chiBr χ R 1 x) (G R) (nOf X (S R)) 2 +
        functionalPsiVar W0 X (chiR χ R) (G R) (nOf X (S R)) (GdotKer X) (NdotKer X) 2 -
        functionalPsiVar W0 X (fun _ => 1) (G R) (nOf X (S R)) (chiG R) (chiN R) 2 +
        functionalPsiVar W0 X (fun _ => 1) (G R) (nOf X (S R)) (GchiKer χ X R) (NchiKer W0 χ X R) 2
    (∀ R : ℝ, 2 ≤ R →
      Sp.PsiAbsConv (fun x => -2 * chiBr χ R 1 x) (G R).labFF (nOf X (S R)).labGF ∧
      Sp.PsiVarAbsConv (chiR χ R) (G R).labFF (nOf X (S R)).labGF (GdotKer X).labFF (NdotKer X).labGF ∧
      Sp.PsiVarAbsConv (fun _ => 1) (G R).labFF (nOf X (S R)).labGF (chiG R).labFF (chiN R).labGF ∧
      Sp.PsiVarAbsConv (fun _ => 1) (G R).labFF (nOf X (S R)).labGF (GchiKer χ X R).labFF
        (NchiKer W0 χ X R).labGF) ∧
    ∀ k : ℕ, ∀ H : HaarChart N, ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 2 ≤ R → HasDerivWithinAt (fun r => functionalF W0 (Fd.Winf 1).toLocalTerms H X χ
        (Real.exp r) (G (Real.exp r)) (nOf X (S (Real.exp r))) 2) (D R) (Set.Ici (Real.log 2)) (Real.log R)) ∧
      ∀ R : ℝ, 2 ≤ R → |D R - red R| ≤ C k * R ^ (-(k : ℝ))

end Reduction

namespace Insert

/-- **l.insert** (B:865-868) with the support clause: in transport frames `𝒢^χ - G̊^χ` and
`𝒩^χ - N̊^χ` are the values of smooth functions whose coefficients of `t^j` have derivatives of order `q` at most
`C_qR^{-4+2j-q}`, `C_qR^{-5+2j-q}`; for `|x| ≤ R/2` and `|x| ≥ 3R` the coefficients of `𝒢^χ`, `𝒩^χ` are smaller than
every power of `R⁻¹`; the entries of `𝒟(χ_Rℳ̇) - χ_R(𝒟ℳ̇)` vanish unless `R - 1 < |x| < 2R + 1`. The continuum
lines `G̊^χ`, `N̊^χ` vanish near `0` and enter with their zero extension at `0` (`extZero`, M3C finding 6). The
constants come after the flow and the cutoff and before the unit vector (M3C finding 7). The proof uses x.spin
(M3C finding 5). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ χ : ℝ → ℝ, IsCutoff χ →
  ∃ Cd Cs : ℕ → ℝ, ∀ X : Lie N, ‖X‖ = 1 →
  let W0 := (Fd.Winf 0).toLocalTerms
  ∃ FG : ℝ → Fin 3 → Dir → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ,
  ∃ FN : ℝ → Fin 3 → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ,
    (∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N),
      taylorCoeff j (fun t => ((GchiKer χ X R).frame X linkSites linkSites t e e' -
        extZero (GchiCirc χ X t R e.2 e'.2) (midpt e - midpt e')) α β) = FG R j e.2 e'.2 α β (midpt e - midpt e')) ∧
    (∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) (x : Pt ℤ) (e' : Link ℤ) (α β : LieIdx N),
      taylorCoeff j (fun t => ((NchiKer W0 χ X R).frame X ptSites linkSites t x e' -
        extZero (NchiCirc χ X t R e'.2) (ptR x - midpt e')) α β) = FN R j e'.2 α β (ptR x - midpt e')) ∧
    (∀ R j i i' α β, ContDiff ℝ ∞ (FG R j i i' α β)) ∧
    (∀ R j i' α β, ContDiff ℝ ∞ (FN R j i' α β)) ∧
    (∀ (m : ℕ) (R : ℝ), 2 ≤ R → ∀ (j : Fin 3) i i' α β x,
      ‖iteratedFDeriv ℝ m (FG R j i i' α β) x‖ ≤ Cd m * R ^ (-4 + 2 * (j : ℝ) - m) ∧
      ‖iteratedFDeriv ℝ m (FN R j i' α β) x‖ ≤ Cd m * R ^ (-5 + 2 * (j : ℝ) - m)) ∧
    (∀ (k : ℕ) (R : ℝ), 2 ≤ R → ∀ (j : Fin 3),
      (∀ (e e' : Link ℤ) α β, (enorm4 (midpt e - midpt e') ≤ R / 2 ∨ 3 * R ≤ enorm4 (midpt e - midpt e')) →
        |taylorCoeff j (fun t => (GchiKer χ X R).frame X linkSites linkSites t e e' α β)| ≤ Cs k * R ^ (-(k : ℝ))) ∧
      ∀ (x : Pt ℤ) (e' : Link ℤ) α β, (enorm4 (ptR x - midpt e') ≤ R / 2 ∨ 3 * R ≤ enorm4 (ptR x - midpt e')) →
        |taylorCoeff j (fun t => (NchiKer W0 χ X R).frame X ptSites linkSites t x e' α β)| ≤
          Cs k * R ^ (-(k : ℝ))) ∧
    ∀ R : ℝ, 2 ≤ R → ∀ (n : Fin 3) (e e' : Link ℤ),
      (enorm4 (midpt e - midpt e') ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (midpt e - midpt e')) →
      ((Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) -
        ((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)) n e e' = 0

end Insert

namespace Vertex

/-- **l.vertex** (B:884-902) for `Φ''' ` of `W_{∞,0}` (AppB `Phi3`, `Phi3hat`): (i) at each order in `t` the sums
`Σ_{e₁,e₂} exp(c|m₁-m₀| + c|m₂-m₀|)|Φ'''_{e₀e₁e₂}|` (colour components) are bounded; `Φ̂'''(0,0,0) = 0`; `Φ̂'''` does
not change if one vector is added to `k₀, k₁, k₂`; (ii) at `t = 0` its part linear in `k` (the derivative at `0` along
`k`) is `i Σ_σ sgn σ δ_{i_{σ0}i_{σ2}}(k_{σ0})_{i_{σ1}} 𝔠`. With the running text B:886-889 (M3A finding 5): for every
`t` the sum defining `Φ̂'''` converges absolutely (M3C finding 5), the coefficients of `tʲ` of `Φ̂'''` are the
absolutely convergent sums of the coefficients of the summands; `Φ̂'''` does not depend on `e₀` (given its direction),
and it does not change under a simultaneous permutation of the slots, the directions and the momenta. The constants
`c`, `C` come after the flow and before the unit vector (M3C finding 7). The proof uses M1 DerivNorm, M2 l.flowseries
and l.km and the stationary gauge identity of l.ward (B:911). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : M2.PertFlow K q, ∃ c C : ℝ, 0 < c ∧ ∀ X : Lie N, ‖X‖ = 1 →
  let W0 := (Fd.Winf 0).toLocalTerms
  (∀ (j : Fin 3) (e₀ : Link ℤ) (i₁ i₂ : Dir) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N),
    let e := fun x : Pt ℤ × Pt ℤ => (![e₀, (x.1, i₁), (x.2, i₂)] : Fin 3 → Link ℤ)
    let θ := fun x : Pt ℤ × Pt ℤ => ∑ b, ∑ a, k b a * (midpt (e x b) a - centre3 (e x) a)
    (∀ t : ℝ, Summable (fun x => ‖Phi3 W0 X t (e x) Y‖)) ∧
    Summable (fun x => |taylorCoeff j (fun t => Phi3 W0 X t (e x) Y)|) ∧
    taylorCoeff j (fun t => (Phi3hat W0 X t e₀ i₁ i₂ k Y).re) =
      ∑' x, taylorCoeff j (fun t => Phi3 W0 X t (e x) Y) * Real.cos (θ x) ∧
    taylorCoeff j (fun t => (Phi3hat W0 X t e₀ i₁ i₂ k Y).im) =
      ∑' x, taylorCoeff j (fun t => Phi3 W0 X t (e x) Y) * Real.sin (θ x)) ∧
  (∀ (t : ℝ) (e₀ e₀' : Link ℤ) (i₁ i₂ : Dir) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N), e₀'.2 = e₀.2 →
    Phi3hat W0 X t e₀' i₁ i₂ k Y = Phi3hat W0 X t e₀ i₁ i₂ k Y) ∧
  (∀ (t : ℝ) (e₀ : Link ℤ) (i₁ i₂ : Dir) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N) (σ : Equiv.Perm (Fin 3)),
    let i : Fin 3 → Dir := ![e₀.2, i₁, i₂]
    Phi3hat W0 X t (e₀.1, i (σ 0)) (i (σ 1)) (i (σ 2)) (k ∘ σ) (Y ∘ σ) = Phi3hat W0 X t e₀ i₁ i₂ k Y) ∧
  (∀ (j : Fin 3) (e₀ : Link ℤ) (α : Fin 3 → LieIdx N),
    let f := fun p : Link ℤ × Link ℤ =>
      Real.exp (c * enorm4 (midpt p.1 - midpt e₀) + c * enorm4 (midpt p.2 - midpt e₀)) *
        |taylorCoeff j (fun t => Phi3 W0 X t ![e₀, p.1, p.2] fun b => lieBasis N (α b))|
    Summable f ∧ ∑' p, f p ≤ C) ∧
  (∀ (j : Fin 3) (e₀ : Link ℤ) (i₁ i₂ : Dir) (Y : Fin 3 → Lie N),
    taylorCoeff j (fun t => (Phi3hat W0 X t e₀ i₁ i₂ 0 Y).re) = 0 ∧
    taylorCoeff j (fun t => (Phi3hat W0 X t e₀ i₁ i₂ 0 Y).im) = 0) ∧
  (∀ (t : ℝ) (e₀ : Link ℤ) (i₁ i₂ : Dir) (k : Fin 3 → Dir → ℝ) (v : Dir → ℝ) (Y : Fin 3 → Lie N),
    Phi3hat W0 X t e₀ i₁ i₂ (fun b => k b + v) Y = Phi3hat W0 X t e₀ i₁ i₂ k Y) ∧
  ∀ (e₀ : Link ℤ) (i₁ i₂ : Dir) (k : Fin 3 → Dir → ℝ) (Y : Fin 3 → Lie N),
    let i : Fin 3 → Dir := ![e₀.2, i₁, i₂]
    HasDerivAt (fun s : ℝ => Phi3hat W0 X 0 e₀ i₁ i₂ (s • k) Y)
      (Complex.I * ((∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (if i (σ 0) = i (σ 2) then k (σ 0) (i (σ 1)) else 0) * cfrak (Y 0) (Y 1) (Y 2) : ℝ) : ℂ)) 0

end Vertex

namespace Annulus

/-- **l.annulus** (B:957-963): `𝔄_R` (AppBInt `Aint`) is integrable, `R ↦ [t²]ℱ_R(𝒢_R,𝒩_R)` is differentiable in
`log R` on `[log 2, ∞)` (one-sided at `log 2`, M3A finding 3), and the derivative is `∫𝔄_R + O(R⁻¹(log R)³)` (a free
factor `C` and the fixed power three: no cap at `R = 2`). The constant comes after the flow, the cutoff and the
families, and before the unit vector `X` and the Haar chart (B:6, CONSTANTS rule 3; M3C finding 7). The proof uses
the convergence of the cut functional of l.ward (B:304). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ χ : ℝ → ℝ, IsCutoff χ →
    ∀ (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)), ∃ C : ℝ,
    ∀ X : Lie N, ‖X‖ = 1 → IsFundSol (Fd.Winf 0).toLocalTerms X G S →
    (∀ R : ℝ, 2 ≤ R → Integrable (Aint χ X R)) ∧
    ∀ H : HaarChart N, ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 2 ≤ R → HasDerivWithinAt (fun r => functionalF (Fd.Winf 0).toLocalTerms
        (Fd.Winf 1).toLocalTerms H X χ (Real.exp r) (G (Real.exp r)) (nOf X (S (Real.exp r))) 2) (D R)
        (Set.Ici (Real.log 2)) (Real.log R)) ∧
      ∀ R : ℝ, 2 ≤ R → |D R - ∫ x, Aint χ X R x| ≤ C * R⁻¹ * Real.log R ^ 3

end Annulus

namespace Colour

/-- **l.colour** (B:1005-1014): for `L_b = Σ_n [L_b]_n𝔷ⁿ` (any finite degree: the ghost lines have a term
`𝔷³`), `[t²]⟨𝔠,(L₀⊗L₁⊗L₂)𝔠⟩` is `4N⁴(-[L₀]₂[L₁]₀[L₂]₀ - [L₀]₀[L₁]₂[L₂]₀ - [L₀]₀[L₁]₀[L₂]₂ + ½([L₀]₁[L₁]₁[L₂]₀ +
[L₀]₁[L₁]₀[L₂]₁ + [L₀]₀[L₁]₁[L₂]₁))`, for `N ≥ 2` and `‖X‖ = 1` (`⟨Y,Y'⟩ = -N⁻¹Re tr(YY')`, 11:13). -/
def Stmt (N : ℕ) : Prop :=
  2 ≤ N → ∀ X : Lie N, ‖X‖ = 1 → ∀ (d : ℕ) (l : Fin 3 → ℕ → ℝ),
    taylorCoeff 2 (fun t => cPair (∑ n ∈ Finset.range (d + 3), l 0 n • zfrak X t ^ n)
      (∑ n ∈ Finset.range (d + 3), l 1 n • zfrak X t ^ n) (∑ n ∈ Finset.range (d + 3), l 2 n • zfrak X t ^ n)) =
    4 * (N : ℝ) ^ 4 * (-(l 0 2 * l 1 0 * l 2 0) - l 0 0 * l 1 2 * l 2 0 - l 0 0 * l 1 0 * l 2 2 +
      (1 / 2) * (l 0 1 * l 1 1 * l 2 0 + l 0 1 * l 1 0 * l 2 1 + l 0 0 * l 1 1 * l 2 1))

end Colour

namespace Table

/-- The coefficient of `|x^⊥|²|x|⁻²`-free part at the direction `e₁` of the table (APPBD general-point identity):
`T₁(ς,χ₁,χ₂) = (10ς + 19/6)χ₁ + (4ς + 3/8)χ₂ - 2χ₁(ς² + (31/12)ς - 11/48)`. -/
def T1 (s c1 c2 : ℝ) : ℝ := (10 * s + 19 / 6) * c1 + (4 * s + 3 / 8) * c2 - 2 * c1 * (s ^ 2 + 31 / 12 * s - 11 / 48)

/-- The value at the direction `e₃`: `T₃ = (4ς + 14/3)χ₁ + (5/8)χ₂ - 2χ₁(-ς² + (29/12)ς - 3/16)`. -/
def T3 (s c1 c2 : ℝ) : ℝ := (4 * s + 14 / 3) * c1 + 5 / 8 * c2 - 2 * c1 * (-s ^ 2 + 29 / 12 * s - 3 / 16)

/-- The right side of the pointwise identity of x.table: `(4N⁴)(4π²)⁻³|x|⁻⁴(T₃ + |x^⊥|²|x|⁻²(T₁ - T₃))` with
`ς = log(|x|/R)` and `χ_q = χ^{⟨q⟩}(x)`. -/
def pointForm (N : ℕ) (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  4 * (N : ℝ) ^ 4 / (4 * Real.pi ^ 2) ^ 3 *
    ((esq x ^ 2)⁻¹ * (T3 (varsig R x) (chiBr χ R 1 x) (chiBr χ R 2 x) + esq (perpV x) / esq x *
      (T1 (varsig R x) (chiBr χ R 1 x) (chiBr χ R 2 x) - T3 (varsig R x) (chiBr χ R 1 x) (chiBr χ R 2 x))))

/-- The summand of the permutation `σ` in (e.vgraph) (B:933-937): `-½sgn(σ)Σ_{i,j,i',j'}[t²]⟨𝔠,(L₀⊗L₁⊗L₂)𝔠⟩`, so
that `Vgraph X x G` (AppBInt) is the sum over `σ`; the cubic graph of the word `σ(0)σ(1)σ(2)` of the table (B:1036). -/
def vgraphPerm (X : Lie N) (x : Dir → ℝ) (G : Fin 3 → MatLine N) (σ : Equiv.Perm (Fin 3)) : ℝ :=
  -(1 / 2) * ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i : Dir, ∑ j : Dir, ∑ i' : Dir, ∑ j' : Dir, taylorCoeff 2 fun t =>
      cPair (vgraphFactor X (G 0) 0 σ i j i' j' t x) (vgraphFactor X (G 1) 1 σ i j i' j' t x)
        (vgraphFactor X (G 2) 2 σ i j i' j' t x)

/-- The normalisation of the table (B:1038): the three lines of a graph multiplied by `4π²`, the graph divided by
`4N⁴`. -/
def tableNorm (N : ℕ) : ℝ := (4 * Real.pi ^ 2) ^ 3 / (4 * (N : ℝ) ^ 4)

/-- `𝔪` of the cubic graph `σ` at `x` (B:1036): the unchanged graph `𝔙` with the lines `G̊_R`, normalised. -/
def cubicM (X : Lie N) (R : ℝ) (x : Dir → ℝ) (σ : Equiv.Perm (Fin 3)) : ℝ :=
  tableNorm N * vgraphPerm X x (fun _ t => Gcirc X t R) σ

/-- `𝔪^χ` of the cubic graph `σ` at `x` (B:1036): the sum of the three graphs with one line replaced by `G̊^χ_x`, as
in (e.integrand), normalised. -/
def cubicMchi (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) (σ : Equiv.Perm (Fin 3)) : ℝ :=
  let G : MatLine N := fun t => Gcirc X t R
  let Gx : MatLine N := fun t => GchiLine χ X t R x
  tableNorm N * (vgraphPerm X x ![Gx, G, G] σ + vgraphPerm X x ![G, Gx, G] σ + vgraphPerm X x ![G, G, Gx] σ)

/-- `𝔪` of the ghost graph at `x` (B:1036): `𝔑_x(N̊_R^*,G̊_R,N̊_R)`, normalised. -/
def ghostM (X : Lie N) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  tableNorm N * Ngraph x (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R)

/-- `𝔪^χ` of the ghost graph at `x` (B:1036): the three ghost graphs with one varied line of (e.integrand),
normalised. -/
def ghostMchi (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  let G : MatLine N := fun t => Gcirc X t R
  let Nst : VecLine N := fun t => NcircStar X t R
  let Nr : VecLine N := fun t => Ncirc X t R
  tableNorm N * (Ngraph x (fun t => NchiStar χ X t R) G Nr + Ngraph x Nst (fun t => GchiCirc χ X t R) Nr +
    Ngraph x Nst G (fun t => NchiCirc χ X t R))

/-- **The rows of the table** (B:1049-1064) for the cubic graph of the word `w = σ(0)σ(1)σ(2)`, at `e₁`
(`top = true`) and at `e₃`: the values of `𝔪`, `𝔪^χ_1`, `𝔪^χ_2`, `𝔪^χ_3` as polynomials in `ς`. The words `120`
and `201` have the same values (the last branch). -/
def cubicRow (w : Fin 3 × Fin 3 × Fin 3) (top : Bool) (s : ℝ) : Fin 4 → ℝ :=
  if w = (0, 1, 2) then
    if top then ![4 * s, 6 * s + 20 / 3, 10 * s + 13 / 6, 2 * s + 1 / 6]
    else ![2 * s + 4 / 3, 6 * s + 16 / 3, 2 * s + 11 / 6, 1 / 6]
  else if w = (0, 2, 1) then
    if top then ![s ^ 2 - 3 / 2 * s - 1 / 2, -4 * s - 83 / 12, -10 * s - 67 / 24, -2 * s - 1 / 6]
    else ![-(s ^ 2) - 3 / 2 * s - 2 / 3, -6 * s - 31 / 12, -2 * s - 29 / 24, -(1 / 6)]
  else if w = (1, 0, 2) then
    if top then ![1 / 24 * s + 15 / 32, 4 * s + 25 / 12, 2 * s + 5 / 6, 0]
    else ![-(1 / 24) * s - 1 / 96, 2 * s + 23 / 12, 1 / 3, 0]
  else if w = (2, 1, 0) then
    if top then ![13 / 6 * s + 17 / 24, 1 / 3, -(5 / 3), 0]
    else ![11 / 6 * s - 7 / 8, -(1 / 3), 1 / 3, 0]
  else
    if top then ![-(25 / 24) * s - 7 / 32, -s - 7 / 12, 2 / 3, 0]
    else ![1 / 24 * s + 1 / 96, s + 1 / 12, -(1 / 3), 0]

/-- The rows of the table (B:1049-1050) for the ghost graph. -/
def ghostRow (top : Bool) (s : ℝ) : Fin 4 → ℝ :=
  if top then ![-(1 / 24) * s - 15 / 32, 6 * s + 13 / 6, 2 * s + 1 / 2, 0] else ![1 / 24 * s + 1 / 96, 1 / 6, 0, 0]

/-- The points of the table: `e₁` (`top = true`, `|x^⊥| = 1`) and `e₃` (`x^⊥ = 0`) (B:1040). -/
def tablePt (top : Bool) : Dir → ℝ := if top then Pi.single 0 1 else Pi.single 2 1

/-- A row `r` holds for the values `m`, `mχ` at `x`: `m = r₀` and `mχ = Σ_q r_qχ^{⟨q⟩}(x)` (B:1040). -/
def RowHolds (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) (r : Fin 4 → ℝ) (m mχ : ℝ) : Prop :=
  m = r 0 ∧ mχ = r 1 * chiBr χ R 1 x + r 2 * chiBr χ R 2 x + r 3 * chiBr χ R 3 x

namespace Point

/-- **x.table, the pointwise identity and the rows** (B:1022-1096; M3B finding 5, M3C finding 8): for every `x ≠ 0`,
`𝔄_R(x)` (AppBInt `Aint`) is `pointForm`, and at `e₁` and `e₃` each of the seven graphs (the ghost graph and the six
words of (e.vgraph)) has its row of the table: `𝔪` and `𝔪^χ = Σ_q 𝔪^χ_qχ^{⟨q⟩}`, with the lines multiplied by `4π²`
and the graphs divided by `4N⁴` (B:1038). The proof is the bridge from the certificate of `M3/Table` (`check_true`
and the 26 literal pieces, whose values at `e₁`, `e₃` are these rows: `scripts/tools/check_rows.py`) to `Aint`:
evaluation, jets, the model lines, the colour factor and the 26 pieces. -/
def Stmt (N : ℕ) : Prop :=
  2 ≤ N → ∀ X : Lie N, ‖X‖ = 1 → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ R : ℝ, 0 < R →
    (∀ x : Dir → ℝ, x ≠ 0 → Aint χ X R x = pointForm N χ R x) ∧
    ∀ top : Bool,
      RowHolds χ R (tablePt top) (ghostRow top (varsig R (tablePt top))) (ghostM X R (tablePt top))
        (ghostMchi χ X R (tablePt top)) ∧
      ∀ σ : Equiv.Perm (Fin 3), RowHolds χ R (tablePt top) (cubicRow (σ 0, σ 1, σ 2) top (varsig R (tablePt top)))
        (cubicM X R (tablePt top) σ) (cubicMchi χ X R (tablePt top) σ)

end Point

namespace Integral

/-- **x.table, the integral** (B:1097-1109; M3B finding 5): `𝔄_R` is integrable and `∫𝔄_R = -17N⁴/(96π⁴)`: the
radial integral of `½(T₁ + T₃)` (with `u = r²/R²`, `½[(log u + 13/3)χ' + (log u + ½)uχ'']` integrates to `-17/12`) over
the sphere of area `2π²`. Proved from `Table.Point`. -/
def Stmt (N : ℕ) : Prop :=
  2 ≤ N → ∀ X : Lie N, ‖X‖ = 1 → ∀ χ : ℝ → ℝ, IsCutoff χ → ∀ R : ℝ, 0 < R →
    Integrable (Aint χ X R) ∧ ∫ x, Aint χ X R x = -(17 * (N : ℝ) ^ 4 / (96 * Real.pi ^ 4))

end Integral

end Table

namespace TwoLoop

/-- **p.twoloop** (11:467-474): for the pair `(W_{∞,0},W_{∞,1})` of every flow of order `q ≥ 2`, every unit `X`, Haar
chart, smooth cutoff and families of l.kernels, the energy `ℰ_R` (e.energy) satisfies `ℰ_{bR} = a_{∞,2} + ℰ_R + o(1)`
and `RdℰR/dR = -(51/121)κ² + O(R^{-1/2})`; consequently `a_{∞,2} = -(51/121)κ² log b`. The proof uses, besides the
M3 nodes, M2 p.perturbative and M1 `Facts.Haar.ChartStmt` (a unit vector and a Haar chart exist; M3C finding 8). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q,
    (∀ X : Lie N, ‖X‖ = 1 → ∀ (H : HaarChart N) (χ : ℝ → ℝ), IsCutoff χ →
      ∀ (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)),
      IsFundSol (Fd.Winf 0).toLocalTerms X G S →
      let E := energyFn (Fd.Winf 0) (Fd.Winf 1) H X χ G S
      Tendsto (fun R => E (K.b * R) - Fd.ainf 2 - E R) atTop (𝓝 0) ∧
      ∃ E' : ℝ → ℝ, (∀ R : ℝ, 2 < R → HasDerivAt E (E' R) R) ∧
        ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |R * E' R + 51 / 121 * kappa N ^ 2| ≤ C * R ^ (-(1 / 2 : ℝ))) ∧
    Fd.ainf 2 = -(51 / 121 * kappa N ^ 2 * Real.log K.b)

end TwoLoop

end YMFlow.M3
