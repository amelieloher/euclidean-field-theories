module

public import YMFlow.M456.Statements.Common

/-!
# M6, Section 13.3 (s.cubelocal, 13:146-298): filters, the filtered linear solution, the tree gauge on a cube,
three comparisons, moments in a common gauge

`YMFlow.M456.Filters.Stmt` (x.filters, 13:162-178), `LinearSolution.Stmt` (x.linearsolution, 13:180-193),
`Sixth.Stmt` (x.sixth, 13:195-217), `RootComparisons.Stmt` (x.rootcomparisons, 13:219-240),
`MovingMoments.Stmt` (l.movingmoments, 13:242-252). The last three are θ-nodes in the setting of c.exit (13:148,
`ExitLevels`); the first two are statements about the linear model at every level `m`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace M456

/-! ## x.filters -/

namespace Filters

/-- A Lie field on `ℤ⁴` with entries bounded by `B` which vanish outside the links within distance `B` of the
point `z` (13:176, "Let a field … have entries bounded by~$C$ which vanish outside the links within distance~$C$
of a point~$z$"). -/
def IsLocalField (B : ℝ) (z : Pt ℤ) (g : Field ℤ (Lie N)) : Prop :=
  ∀ e, ‖g e‖ ≤ B ∧ (g e ≠ 0 → (pdist e.1 z : ℝ) ≤ B)

/-- The same for a matrix indexed by pairs of links and basis elements: the initial points of both links within
distance `B` of `z`. -/
def IsLocalMat (B : ℝ) (z : Pt ℤ) (q : LMat N) : Prop :=
  ∀ x y, |q x y| ≤ B ∧ (q x y ≠ 0 → (pdist x.1.1 z : ℝ) ≤ B ∧ (pdist y.1.1 z : ℝ) ≤ B)

/-- The polynomial claims of x.filters (13:164-175) for `λ_* > 0` and the constant `C`: for every `j ≥ 2`,
`χ_j(0) = 1` and `χ_j(λ_* sin²(t/2)) = (sin(jt/2)/(j sin(t/2)))⁶` for `0 < t ≤ π` (the paper's definition
(e.filter) of `chiPoly`), `λψ_j = 1 - χ_j` (`psiPoly`), both have degree at most `3j` and
coefficients of absolute sum at most `C^j`, and (e.filterdecay): `0 ≤ χ_j(λ) ≤ C(1 + j²λ)^{-3}`,
`0 ≤ ψ_j(λ) ≤ Cj²` for `0 ≤ λ ≤ λ_*`. -/
def PolyClaims (lamStar C : ℝ) : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    (chiPoly lamStar j).eval 0 = 1 ∧
    (∀ t : ℝ, 0 < t → t ≤ Real.pi →
      (chiPoly lamStar j).eval (lamStar * Real.sin (t / 2) ^ 2) =
        (Real.sin (j * t / 2) / (j * Real.sin (t / 2))) ^ 6) ∧
    X * psiPoly lamStar j = 1 - chiPoly lamStar j ∧
    (chiPoly lamStar j).natDegree ≤ 3 * j ∧ (psiPoly lamStar j).natDegree ≤ 3 * j ∧
    ∑ i ∈ (chiPoly lamStar j).support, |(chiPoly lamStar j).coeff i| ≤ C ^ j ∧
    ∑ i ∈ (psiPoly lamStar j).support, |(psiPoly lamStar j).coeff i| ≤ C ^ j ∧
    ∀ l : ℝ, 0 ≤ l → l ≤ lamStar →
      0 ≤ (chiPoly lamStar j).eval l ∧
      (chiPoly lamStar j).eval l ≤ C * (1 + (j : ℝ) ^ 2 * l) ^ (-3 : ℤ) ∧
      0 ≤ (psiPoly lamStar j).eval l ∧ (psiPoly lamStar j).eval l ≤ C * (j : ℝ) ^ 2

/-- **x.filters** (13:162-178). Clause map:
* "Let $\lambda_*$ be twice the supremum over~$m$ of the operator norm of~$K_m$ …, which is finite by Lemma
  l.km(ii)" → `lamStarE K.params ≠ ⊤` and `λ_* > 0` (so that (e.filter) is defined);
* (e.filter), "So $\chi_j$ and~$\psi_j$ are polynomials … of degree at most~$3j$, and the absolute values of
  their coefficients add up to at most~$C^j$", (e.filterdecay) → `PolyClaims` with a constant `C`;
* "Then $K_m\psi_j(K_m)=1-\chi_j(K_m)$, and the same holds for~$\mathcal K$" (13:178), "Let a field, or such a
  matrix, have entries bounded by~$C$ which vanish outside the links within distance~$C$ of a point~$z$. Its
  image under $\psi_j(K_m)$ or~$\psi_j(\mathcal K)$ has $\ell^2$ norm at most $Cj^2$ … The sum of the absolute
  entries of the image, weighted by $\exp(\nu'\max_i|x_i-z|)$, … is at most~$C^j$" → for every bound `B` a
  constant `C_B` and the rate `ν' > 0` (the paper's `ν/2`), for every level `m`, `j ≥ 2`, point `z` and local
  field (`IsLocalField`) or matrix (`IsLocalMat`): the identity, the `ℓ²` (Hilbert–Schmidt) bound and the
  weighted `ℓ¹` bound, for `ψ_j(K_m)` on fields (`polyKern`) and `ψ_j(𝒦)` on matrices (`polyCalK`);
* "We fix an integer $j_0\ge1$ … For $j=\lfloor r/j_0\rfloor$, the sum of the absolute entries at links with
  $\max_i|x_i-z|\ge r/2$, even with the weight $(1+\max_i|x_i-z|)^{12}$, is then at most $Ce^{-cr}$" → `∃ j₀ ≥ 1`
  and `c > 0` with this tail bound for every `r` with `⌊r/j₀⌋ ≥ 2`.
Sums of absolute values are in `ℝ≥0∞`. Omitted: "$\mathcal K$ is symmetric … and $0\le\mathcal K\le\lambda_*$"
(13:178), which no proof of M6 reads through this node (l.quadapprox reads the symbols of l.km). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  lamStarE K.params ≠ ⊤ ∧ 0 < (lamStarE K.params).toReal ∧
  (∃ C : ℝ, PolyClaims (lamStarE K.params).toReal C) ∧
  ∃ (ν' c : ℝ) (j₀ : ℕ), 0 < ν' ∧ 0 < c ∧ 1 ≤ j₀ ∧
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ (m j : ℕ), 2 ≤ j → ∀ z : Pt ℤ,
    (∀ g : Field ℤ (Lie N), IsLocalField B z g →
      (Kseq K.params m).act (polyKern (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) g) =
          g - polyKern (Kseq K.params m) (chiPoly (lamStarE K.params).toReal j) g ∧
      ∑' e, ENNReal.ofReal
          (‖polyKern (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) g e‖ ^ 2) ≤
        ENNReal.ofReal ((C * (j : ℝ) ^ 2) ^ 2) ∧
      ∑' e, ENNReal.ofReal (Real.exp (ν' * pdist e.1 z) *
          ‖polyKern (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) g e‖) ≤
        ENNReal.ofReal (C ^ j) ∧
      ∀ r : ℕ, j = r / j₀ →
        ∑' e, (if (r : ℝ) / 2 ≤ pdist e.1 z then ENNReal.ofReal ((1 + (pdist e.1 z : ℝ)) ^ 12 *
            ‖polyKern (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) g e‖) else 0) ≤
          ENNReal.ofReal (C * Real.exp (-(c * r)))) ∧
    ∀ q : LMat N, IsLocalMat B z q →
      calK (Kseq K.params m) (polyCalK (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) q) =
          q - polyCalK (Kseq K.params m) (chiPoly (lamStarE K.params).toReal j) q ∧
      (polyCalK (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) q).hsNorm ≤
        ENNReal.ofReal (C * (j : ℝ) ^ 2) ∧
      ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N), ENNReal.ofReal
          (Real.exp (ν' * max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z)) *
            |polyCalK (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) q xy.1 xy.2|) ≤
        ENNReal.ofReal (C ^ j) ∧
      ∀ r : ℕ, j = r / j₀ →
        ∑' xy : (Link ℤ × LieIdx N) × (Link ℤ × LieIdx N),
          (if (r : ℝ) / 2 ≤ max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) then ENNReal.ofReal
            ((1 + (max (pdist xy.1.1.1 z) (pdist xy.2.1.1 z) : ℝ)) ^ 12 *
              |polyCalK (Kseq K.params m) (psiPoly (lamStarE K.params).toReal j) q xy.1 xy.2|) else 0) ≤
          ENNReal.ofReal (C * Real.exp (-(c * r)))

end Filters

/-! ## x.linearsolution -/

namespace LinearSolution

/-- `f̃_{p,ξ}`: the restriction of `ψ_j(K_m)f_{p,ξ}` to the internal links of `Y_r`, `j = ⌊r/j₀⌋` (13:180). -/
def ftilde (K : Construction N ε) (j₀ m r : ℕ) (q : Plaq ℤ) (ξ : Lie N) : Field ℤ (Lie N) :=
  restrictBox r (polyKern (Kseq K.params m) (psiPoly (lamStarE K.params).toReal (r / j₀)) (testField q ξ))

/-- **x.linearsolution** (13:180-193), the filtered linear solution. Clause map:
* "$j_0\ge1$, depending only on~$N$" (13:176) → `∃ j₀ ≥ 1` (every large `j₀` serves; x.filters fixes one);
* "Let $r\ge2j_0$, let $p$ be a plaquette with vertices in $Y_{\lfloor r/2\rfloor}$, and let $\xi$ be in the
  basis" → `∀ m r q a`, `2j₀ ≤ r`, `PlaqWithin (InCube 0 ⌊r/2⌋) q`, `ξ = u_a`;
* "Let $\tilde f_{p,\xi}$ be the restriction of $\psi_j(K_m)f_{p,\xi}$ to the internal links of~$Y_r$" →
  `ftilde`;
* "Then for every plaquette~$p'$ and every~$\xi'$ in the basis" (e.linearresidual), (e.lineartransfer) → the two
  bounds with `C r^{-4}`, `C_m` being `Cm` (the transverse inverse of `K_m`), `⟨·,·⟩` = `lieInner`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ (j₀ : ℕ) (C : ℝ), 1 ≤ j₀ ∧ ∀ (m r : ℕ), 2 * j₀ ≤ r → ∀ (q : Plaq ℤ), PlaqWithin (InCube 0 (r / 2)) q →
    ∀ a : LieIdx N,
      lieInner (testField q (lieBasis N a)) ((Cm K.params m).act (testField q (lieBasis N a))) -
          2 * lieInner (testField q (lieBasis N a)) (ftilde K j₀ m r q (lieBasis N a)) +
          lieInner (ftilde K j₀ m r q (lieBasis N a))
            ((Kseq K.params m).act (ftilde K j₀ m r q (lieBasis N a))) ≤
        C * (r : ℝ) ^ (-4 : ℤ) ∧
      ∀ (q' : Plaq ℤ) (a' : LieIdx N),
        |lieInner (testField q' (lieBasis N a'))
            (ftilde K j₀ m r q (lieBasis N a) - (Cm K.params m).act (testField q (lieBasis N a)))| ≤
          C * (r : ℝ) ^ (-4 : ℤ)

end LinearSolution

/-! ## x.sixth -/

namespace Sixth

/-- The claims of x.sixth on the tree gauge of a cube (13:189-214), on a torus of side `L > 4r`, for the cube
`Y_r` around the root `z`, its links and plaquettes in the coordinates of `ℤ⁴` (`linkAt`, `plaqAt`; M1 `InBox`,
`InCube`):
* "A gauge transformation~$g$ conjugates all of them by~$g(0)$" (13:203) → `Z_e`, `Z_p` (`rootedLink`,
  `rootedPlaq`) at `gU` are `Ad_{g(z)}` of those at `U`;
* "they do not depend on~$r$ as long as $Y_r$ contains the link or the plaquette" → for `r ≤ r'`;
* "$|Z_p|\le\alpha^{\nf12}|U(p)|$" (13:203) → for `α ≥ 0`;
* the decomposition "$U^\natural_e=\prod_{s=1}^{n_e}U^\natural(p_s)^{\eps_s}$, $n_e\le3r$, $\eps_s\in\{1,-1\}$,
  with plaquettes $p_s$ of~$Y_r$" (13:207-209) → for `rootDecomp`, in the order of the list;
* "$(\mathcal W_0A)_e=\sum_s\eps_s(\curl A)(p_s)$" (13:211) → on `ℤ⁴` with the root `0`, the coefficient of
  `W0Kern` is the signed sum of the `curlTest` of the plaquettes of `rootSteps`. -/
def TreeClaims (N : ℕ) : Prop :=
  (∀ (L : ℕ+) (z : Pt (Torus L)) (r : ℕ), 1 ≤ r → 4 * r < (L : ℕ) →
    (∀ (α : ℝ) (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) (e : Link ℤ), InBox r e →
      rootedLink α z r (gaugeAct g U) (linkAt z e) = adSU (g z) (rootedLink α z r U (linkAt z e))) ∧
    (∀ (α : ℝ) (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) (q : Plaq ℤ),
      PlaqWithin (InCube 0 r) q →
      rootedPlaq α z r (gaugeAct g U) (plaqAt z q) = adSU (g z) (rootedPlaq α z r U (plaqAt z q))) ∧
    (∀ (r' : ℕ) (α : ℝ) (U : Field (Torus L) (SU N)), r ≤ r' → 4 * r' < (L : ℕ) →
      (∀ e : Link ℤ, InBox r e → rootedLink α z r' U (linkAt z e) = rootedLink α z r U (linkAt z e)) ∧
      ∀ q : Plaq ℤ, PlaqWithin (InCube 0 r) q →
        rootedPlaq α z r' U (plaqAt z q) = rootedPlaq α z r U (plaqAt z q)) ∧
    (∀ (α : ℝ), 0 ≤ α → ∀ (U : Field (Torus L) (SU N)) (q : Plaq ℤ), PlaqWithin (InCube 0 r) q →
      ‖rootedPlaq α z r U (plaqAt z q)‖ ≤ Real.sqrt α * absSU (hol U (plaqAt z q))) ∧
    ∀ e : Link ℤ, InBox r e →
      (rootDecomp z e.1 e.2).length ≤ 3 * r ∧
      (∀ s ∈ rootDecomp z e.1 e.2, PlaqWithin (InCubeT z r) s.1 ∧ (s.2 = 1 ∨ s.2 = -1)) ∧
      ∀ U : Field (Torus L) (SU N),
        rootedField z r U (linkAt z e) =
          ((rootDecomp z e.1 e.2).map fun s => hol (rootedField z r U) s.1 ^ s.2).prod) ∧
  ∀ e e' : Link ℤ,
    W0Kern e e' = ((rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2).map fun s => (s.2 : ℝ) * curlTest s.1 e').sum

/-- The bounds of x.sixth at a level `m` of the flow `Fl` with the constant `C` (13:215-217): (e.sixth)
`‖|U_m(p)|‖_{L⁶(μ_m)} ≤ Cα^{-1/2}` for every plaquette, and for every root `z` and `r ≥ 1` with `L/ℓ_m > 4r`, every
internal link `e` and plaquette `p` of `Y_r`: `‖|U^♮_e|‖₆ ≤ Crα^{-1/2}`, `‖|Z_e|‖₆ ≤ Cr`, `‖|Z_p|‖₆ ≤ C`;
`α = β_m`. -/
def Bounds {K : Construction N ε} (Fl : Flow K) (m : ℕ) (hm : Fl.Def m) (C : ℝ) : Prop :=
  (∀ p : Plaq (Torus (Fl.side m)),
    LpLe (Fl.law m hm) 6 (fun U => absSU (hol U p)) (C * Fl.βs m ^ (-(1 / 2 : ℝ)))) ∧
  ∀ (z : Pt (Torus (Fl.side m))) (r : ℕ), 1 ≤ r → 4 * r < ((Fl.side m : ℕ+) : ℕ) →
    (∀ e : Link ℤ, InBox r e →
      LpLe (Fl.law m hm) 6 (fun U => absSU (rootedField z r U (linkAt z e)))
          (C * r * Fl.βs m ^ (-(1 / 2 : ℝ))) ∧
        LpLe (Fl.law m hm) 6 (fun U => ‖rootedLink (Fl.βs m) z r U (linkAt z e)‖) (C * r)) ∧
    ∀ q : Plaq ℤ, PlaqWithin (InCube 0 r) q →
      LpLe (Fl.law m hm) 6 (fun U => ‖rootedPlaq (Fl.βs m) z r U (plaqAt z q)‖) C

/-- **x.sixth** (13:195-217), the tree gauge on a cube and (e.sixth). Clause map: the deterministic claims →
`TreeClaims`; "In this subsection and the next, $m\le M$ in the setting of Corollary c.exit. All thresholds …
none of them depends on $\delta$ or~$\beta_{**}$" (13:148) → for every two-loop number `θ` and constant `C_x`
of c.exit one `C`, then every floor and exit data (`ExitLevels`); (e.sixth) and the link bounds → `Bounds`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  TreeClaims N ∧
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ Cx : ℝ, 0 < Cx → ∃ C : ℝ, 0 < C ∧ ∀ βss : ℝ,
    ExitLevels K θ Cx βss fun Fl m hm => Bounds Fl m hm C

end Sixth

/-! ## x.rootcomparisons -/

namespace RootComparisons

/-- **x.rootcomparisons** (13:219-240), three comparisons, a θ-node (13:148). For every two-loop number `θ`
and constant `C_x > 0` of c.exit there is `C` such that at every level `m ≤ M` of the setting of c.exit, for
every root `z` and `r ≥ 1` with `L/ℓ_m > 20r` ("Let in addition $L/\ell_m>20r$"), internal links `e, e'` and
plaquettes `p` of `Y_r` and `ξ = u_a` in the basis, `α = β_m`:
* (e.rootcurl) `‖Z_e - Σ_s ε_sZ_{p_s}‖₃ ≤ Cr²α^{-1/2}`, the `p_s`, `ε_s` of `rootDecomp`;
* (e.rootderivative) `‖∂_{e'}F_{p,ξ}(U^♮) - f_{p,ξ}(e')‖₃ ≤ C(1+r)α^{-1/2}`, the derivative of the whole
  function `F_{p,ξ}` (`Fpxi`, with the gauge) at `U^♮` (M1 `lieGrad`), `f_{p,ξ}(e') = (curl*1_p)(e')ξ`;
* (e.rootmatrix) `‖|α^{-1}cgm_m(U^♮)(e,e') - K_m(e,e')|‖₂ ≤ C(1+r)α^{-1/2}`, the block norm of the matrix of
  `cgm_m` (`formMat`, `Flow.cgm`) against `K_m(e,e')` times the identity, `K_m` the kernel on `ℤ⁴`
  ("In~\eqref{e.rootmatrix} the links of~$Y_r$ are regarded as links of~$\Z^4$"). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ Cx : ℝ, 0 < Cx → ∃ C : ℝ, 0 < C ∧ ∀ βss : ℝ,
    ExitLevels K θ Cx βss fun Fl m hm =>
      ∀ (z : Pt (Torus (Fl.side m))) (r : ℕ), 1 ≤ r → 20 * r < ((Fl.side m : ℕ+) : ℕ) →
        (∀ e : Link ℤ, InBox r e →
          LpLe (Fl.law m hm) 3
            (fun U => ‖rootedLink (Fl.βs m) z r U (linkAt z e) -
              ((rootDecomp z e.1 e.2).map fun s => (s.2 : ℝ) • rootedPlaq (Fl.βs m) z r U s.1).sum‖)
            (C * (r : ℝ) ^ 2 * Fl.βs m ^ (-(1 / 2 : ℝ)))) ∧
        (∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox r e' → PlaqWithin (InCube 0 r) q →
          LpLe (Fl.law m hm) 3
            (fun U => ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U) (linkAt z e') -
              curlTest q e' • lieBasis N a‖)
            (C * (1 + r) * Fl.βs m ^ (-(1 / 2 : ℝ)))) ∧
        ∀ e e' : Link ℤ, InBox r e → InBox r e' →
          LpLe (Fl.law m hm) 2
            (fun U => matOpNorm (blockOf ((Fl.βs m)⁻¹ • formMat (Fl.cgm m hm (rootedField z r U)))
                (linkAt z e) (linkAt z e') - Kseq K.params m e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)))
            (C * (1 + r) * Fl.βs m ^ (-(1 / 2 : ℝ)))

end RootComparisons

/-! ## l.movingmoments -/

namespace MovingMoments

/-- **Lemma 13.3 (l.movingmoments)** (13:242-252), moments in a common gauge, a θ-node (13:148). Clause map:
* "Let $\alpha\ge C$, and use the tree gauge rooted at a point~$z$" → `C ≤ β_m`, `∀ z`; in (i) the tree gauge of
  any cube `Y_r` around `z` with `L/ℓ_m > 4r` which contains the plaquettes (by x.sixth the variables do not
  depend on `r`); in (ii) that of the cube of radius `R`;
* "$\E_{\rm G}$", the expectation of "the centred Gaussian field on~$\Z^4$ … whose components in this basis are
  independent with covariance~$C_m$" (13:150) → every realisation `A` on a probability space (M1
  `IsCentredGaussianField` with `scalarCov (Cm K.params m)`);
* (i) "$l\in\{2,4\}$, … plaquettes with vertices within distance~$\alpha^{\theta_0}$ of~$z$, … $\xi_i$ in the
  basis" → `|E_m[Π Z_{p_i}·ξ_i] - E_G[Π⟨f_{p_i,ξ_i},A⟩]| ≤ Cα^{-θ₀}`, `θ₀ = 1/36` (`theta0`);
* (ii) "$1\le R\le\alpha^{\theta_0}$, … internal links of the cube of radius~$R$ around~$z$" →
  `|E_m[(Z_e·ξ)(Z_{e'}·ξ')] - E_G[((𝒲₀A)_e·ξ)((𝒲₀A)_{e'}·ξ')]| ≤ C(1+R)³α^{-θ₀}`, `𝒲₀` by `W0Kern`.
The integrands are integrable (asserted, so that neither expectation is Mathlib's value `0`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ Cx : ℝ, 0 < Cx → ∃ C : ℝ, 0 < C ∧ ∀ βss : ℝ,
    ExitLevels K θ Cx βss fun Fl m hm => C ≤ Fl.βs m →
      ∀ (z : Pt (Torus (Fl.side m))) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀)
        (A : Ω₀ → Field ℤ (Lie N)), IsProbabilityMeasure P →
        IsCentredGaussianField P A (scalarCov (Cm K.params m)) →
        (∀ (l : ℕ), (l = 2 ∨ l = 4) → ∀ (r : ℕ) (qs : Fin l → Plaq ℤ) (as : Fin l → LieIdx N),
          1 ≤ r → 4 * r < ((Fl.side m : ℕ+) : ℕ) → (∀ i, PlaqWithin (InCube 0 r) (qs i)) →
          (∀ i, PlaqWithin (fun x : Pt ℤ => ∀ k, ((|x k| : ℤ) : ℝ) ≤ Fl.βs m ^ theta0) (qs i)) →
          Integrable (fun U => ∏ i, inner ℝ (rootedPlaq (Fl.βs m) z r U (plaqAt z (qs i))) (lieBasis N (as i)))
            (Fl.law m hm) ∧
          Integrable (fun ω => ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω)) P ∧
          |∫ U, ∏ i, inner ℝ (rootedPlaq (Fl.βs m) z r U (plaqAt z (qs i))) (lieBasis N (as i)) ∂(Fl.law m hm) -
              ∫ ω, ∏ i, lieInner (testField (qs i) (lieBasis N (as i))) (A ω) ∂P| ≤
            C * Fl.βs m ^ (-theta0)) ∧
        ∀ (R : ℕ) (e e' : Link ℤ) (a a' : LieIdx N), 1 ≤ R → (R : ℝ) ≤ Fl.βs m ^ theta0 →
          InBox R e → InBox R e' →
          Integrable (fun U => inner ℝ (rootedLink (Fl.βs m) z R U (linkAt z e)) (lieBasis N a) *
              inner ℝ (rootedLink (Fl.βs m) z R U (linkAt z e')) (lieBasis N a')) (Fl.law m hm) ∧
          Integrable (fun ω => inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
              inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a')) P ∧
          |∫ U, inner ℝ (rootedLink (Fl.βs m) z R U (linkAt z e)) (lieBasis N a) *
                inner ℝ (rootedLink (Fl.βs m) z R U (linkAt z e')) (lieBasis N a') ∂(Fl.law m hm) -
              ∫ ω, inner ℝ (∑' f, W0Kern e f • A ω f) (lieBasis N a) *
                inner ℝ (∑' f, W0Kern e' f • A ω f) (lieBasis N a') ∂P| ≤
            C * (1 + R) ^ 3 * Fl.βs m ^ (-theta0)

end MovingMoments

end M456

end YMFlow
