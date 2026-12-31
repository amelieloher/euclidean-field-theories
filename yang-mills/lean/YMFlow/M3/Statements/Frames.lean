module

public import YMFlow.M3.Statements.Common

/-!
# M3 statements III: scaling, line frames, singular symbols, reproduction and spin (jobs M3R, M3R2)

New nodes:
x.scaling (B:418, B:616, B:632), x.lineframe (B:535-540, e.lineframe; B:980),
x.extension (B:217-228), x.reproduction (B:33-53, from `IsLaplaceCoeffs` of `Paper/Defs/S11Crit`)
and x.spin ((e.kd), (e.spin), B:128-146).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

open scoped ContDiff

namespace YMFlow.M3

variable {N : ℕ} {ε : ℝ}

namespace Scaling

/-- **x.scaling** (new node; B:418 "with the length `bR` in fine units", B:616, B:632;
M3C finding 6): every object of s.kernels at `U^{(t)}` depends on `t` and `X` through `tX`. So (i) the families of
l.kernels for `X`, at the flux `b⁻²t` (`TKer.fluxScale`), are families of l.kernels for `X/b²` (`fineX`): the fine
families of `JointData` are those of l.kernels; (ii) the kernels of the continuum scale: `G̊` and `S̊` for `X/b²` at
the length `bR` and the displacement `bx` are `b⁻²` times those for `X` at `R` and `x`, and `N̊` is `b⁻³` times
(`x ≠ 0`, `R > 0`, all `t`); (iii) in coarse units (the fine sites of `JSpace.fineL`, `JSpace.fineP`) the fine families
at the fine length `bR` are `𝒢_f = 𝔰G̊_R𝔰* + O₀` and `𝒩_f = 𝒮_f𝒟_f* = b⁻³N̊_R + O₋₁`, with `|e| = b⁻¹` for the fine
links (B:632), the continuum lines with their zero extension at `0` (`extZero`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ X : Lie N, ‖X‖ ≤ 1 → ∀ b : ℕ, 1 ≤ b →
    (∀ (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)),
      IsFundSol (Fd.Winf 0).toLocalTerms X G S →
      IsFundSol (Fd.Winf 0).toLocalTerms (fineX b X) (fun R => (G R).fluxScale b) (fun R => (S R).fluxScale b) ∧
      IsClassO X (JSpace.fineL.sites b) (JSpace.fineL.sites b) (JSpace.fineL.typ b) (JSpace.fineL.typ b) 0
        (fun R => (G (b * R)).fluxScale b - TKer.ofFrame X (fineLinkSites b) (fineLinkSites b) fun t e e' =>
          ((b : ℝ) ^ 2)⁻¹ • extZero (Gcirc X t R e.2 e'.2) ((fineLinkSites b).pos e - (fineLinkSites b).pos e')) ∧
      IsClassO X (JSpace.fineP.sites b) (JSpace.fineL.sites b) (JSpace.fineP.typ b) (JSpace.fineL.typ b) (-1)
        (fun R => ((S (b * R)).fluxScale b).mul (Dker0 (fineX b X)).adj -
          TKer.ofFrame X (finePtSites b) (fineLinkSites b) fun t x e' =>
            ((b : ℝ) ^ 3)⁻¹ • extZero (Ncirc X t R e'.2) ((finePtSites b).pos x - (fineLinkSites b).pos e'))) ∧
    ∀ (t R : ℝ) (x : Dir → ℝ), 0 < R → x ≠ 0 →
      (∀ i j : Dir, Gcirc (fineX b X) t (b * R) i j ((b : ℝ) • x) = ((b : ℝ) ^ 2)⁻¹ • Gcirc X t R i j x) ∧
      Scirc (fineX b X) t (b * R) ((b : ℝ) • x) = ((b : ℝ) ^ 2)⁻¹ • Scirc X t R x ∧
      ∀ i : Dir, Ncirc (fineX b X) t (b * R) i ((b : ℝ) • x) = ((b : ℝ) ^ 3)⁻¹ • Ncirc X t R i x

end Scaling

namespace LineFrame

/-- The Euclidean inner product on `ℝ⁴`. -/
def dot4 (u v : Dir → ℝ) : ℝ := ∑ i, u i * v i

/-- **The shift `e^{u·D⁽¹⁾}`** (B:538): `(e^{u·D⁽¹⁾}F)(x) = exp(-(𝔷/2)u·x^⊥)F(x + u)`, the transport exponential
and the translation (`D⁽¹⁾ = ∂ - ½𝔷x^⊥`; the two parts of `u·D⁽¹⁾` commute since `u·u^⊥ = 0`). -/
def shift1 (X : Lie N) (t : ℝ) (u : Dir → ℝ) (F : (Dir → ℝ) → LieEnd N) (x : Dir → ℝ) : LieEnd N :=
  NormedSpace.exp ((-(1 / 2 : ℝ) * dot4 u (perpV x)) • zfrak X t) * F (x + u)

/-- **The shift `e^{u'·D⁽²⁾}`** (B:538): `(e^{u'·D⁽²⁾}F)(x) = exp(-(𝔷/2)u'·x^⊥)F(x - u')` (`D⁽²⁾ = -∂ - ½𝔷x^⊥`). -/
def shift2 (X : Lie N) (t : ℝ) (u : Dir → ℝ) (F : (Dir → ℝ) → LieEnd N) (x : Dir → ℝ) : LieEnd N :=
  NormedSpace.exp ((-(1 / 2 : ℝ) * dot4 u (perpV x)) • zfrak X t) * F (x - u)

/-- `u·D⁽¹⁾` on matrix lines (AppB `Dop1`). -/
def uD1 (X : Lie N) (t : ℝ) (u : Dir → ℝ) (F : (Dir → ℝ) → LieEnd N) : (Dir → ℝ) → LieEnd N :=
  fun x => ∑ i, u i • Dop1 X t F i x

/-- `u·D⁽²⁾` on matrix lines (AppB `Dop2`). -/
def uD2 (X : Lie N) (t : ℝ) (u : Dir → ℝ) (F : (Dir → ℝ) → LieEnd N) : (Dir → ℝ) → LieEnd N :=
  fun x => ∑ i, u i • Dop2 X t F i x

/-- **x.lineframe** (new node; (e.lineframe) B:535-540, (e.area), B:980): (i) the
transports compose as `Υ(x₀,x₀+u)Υ(x₀+u,x₀'+u')Υ(x₀'+u',x₀') = Υ(x₀,x₀')exp((𝔷/2)(u·u'^⊥ - (u+u')·x^⊥))`,
`x = x₀ - x₀'`; (ii) a line `Υ(y,y')F(y - y')` whose transport-frame function `F` commutes with `ad_X` (the kernels
of B:104), from the label `x₀ + u` to the label `x₀' + u'` and composed with the transports from the cell points,
is `Υ(x₀,x₀')(e^{u·D⁽¹⁾}e^{u'·D⁽²⁾}F)(x)` (`shift1`, `shift2`); (iii) for smooth `F` the derivatives of order
`(n,n')` of the shifts in the offsets at `0` are `((u·D⁽¹⁾)ⁿ(u'·D⁽²⁾)^{n'}F)(x)` (`Dop1`, `Dop2`), entrywise: the
Taylor expansion of B:980. -/
def Stmt (N : ℕ) : Prop :=
  (∀ (X : Lie N) (t : ℝ) (x₀ x₀' u u' : Dir → ℝ),
    Upsilon X t x₀ (x₀ + u) * Upsilon X t (x₀ + u) (x₀' + u') * Upsilon X t (x₀' + u') x₀' =
      Upsilon X t x₀ x₀' *
        NormedSpace.exp (((1 / 2 : ℝ) * (dot4 u (perpV u') - dot4 (u + u') (perpV (x₀ - x₀')))) • zfrak X t)) ∧
  (∀ (X : Lie N) (t : ℝ) (F : (Dir → ℝ) → LieEnd N), (∀ z, Commute (adMat X) (F z)) →
    ∀ x₀ x₀' u u' : Dir → ℝ,
      Upsilon X t x₀ (x₀ + u) * (Upsilon X t (x₀ + u) (x₀' + u') * F ((x₀ + u) - (x₀' + u'))) *
          Upsilon X t (x₀' + u') x₀' =
        Upsilon X t x₀ x₀' * shift1 X t u (shift2 X t u' F) (x₀ - x₀')) ∧
  ∀ (X : Lie N) (t : ℝ) (F : (Dir → ℝ) → LieEnd N), (∀ α β, ContDiff ℝ ∞ fun z => F z α β) →
    ∀ (u u' x : Dir → ℝ) (n n' : ℕ) (α β : LieIdx N),
      iteratedDeriv n (fun s : ℝ =>
          iteratedDeriv n' (fun s' : ℝ => shift1 X t (s • u) (shift2 X t (s' • u') F) x α β) 0) 0 =
        (uD1 X t u)^[n] ((uD2 X t u')^[n'] F) x α β

end LineFrame

namespace Extension

/-- `k·x` on `ℝ⁴`. -/
def kdot (k x : Dir → ℝ) : ℝ := ∑ i, k i * x i

/-- The integrand of `fourierExt`: `f(k)(e^{ik·x} - χ(4|k|²)[a ≥ 4]Σ_{d ≤ a-4}(ik·x)^d/d!)`. -/
def extIntegrand (χ : ℝ → ℝ) (a : ℕ) (f : (Dir → ℝ) → ℂ) (x k : Dir → ℝ) : ℂ :=
  f k * (Complex.exp (Complex.I * (kdot k x : ℂ)) -
    if 4 ≤ a then (χ (4 * esq k) : ℂ) *
      ∑ d ∈ Finset.range (a - 3), (Complex.I * (kdot k x : ℂ)) ^ d / (d.factorial : ℂ) else 0)

/-- **The extension of a singular symbol** (B:217-219) and its inverse Fourier transform: for a symbol `f` supported in
`|k| ≤ 1` with a singularity `|k|^{-a}` at `0`, `a ≤ 5`, the function
`(2π)⁻⁴∫ f(k)(e^{ik·x} - χ(4|k|²)[a ≥ 4]Σ_{d ≤ a-4}(ik·x)^d/d!) dk`, the pairing of the extension ("the test function
minus `χ_{1/2}` times its Taylor polynomial of degree `a - 4`") with `e^{ik·x}`. A Lebesgue integral: the bracket
vanishes to the order `a - 3` at `k = 0` when `a ≥ 4`, and `|k|^{-a}` is integrable on the unit ball when `a < 4`. -/
def fourierExt (χ : ℝ → ℝ) (a : ℕ) (f : (Dir → ℝ) → ℂ) (x : Dir → ℝ) : ℂ :=
  (((2 * Real.pi) ^ 4)⁻¹ : ℝ) • ∫ k : Dir → ℝ, extIntegrand χ a f x k

/-- **x.extension** (new node; B:217-228): let `0 ≤ a ≤ 5` and `χ` the cutoff; let `f_R`
(`R ≥ 2`) be symbols, smooth on `k ≠ 0`, zero for `|k| ≥ 1`, with
`|∂^qf_R(k)| ≤ C_q|k|^{-a-q}(log R + |log|k|| + 1)^C` for `0 < |k| ≤ 1`, uniformly in `R`. Then for every `x` the
integrand of `fourierExt` is integrable, the inverse transforms of the extensions are smooth and, for `|x| ≥ 1`,
`|∂^qf̌_R(x)| ≤ C'_q|x|^{a-4-q}(1 + log R + log(2+|x|))^{max(C,0)+1}`, uniformly in `R`. (The paper states the case
without `R`, with the factor `log(2+|x|)`; l.kernels uses it with `a = 2j`, `C = 0` and `R = 2`, where the exponent
`1` gives the single logarithm of `IsFundSolBound`; l.generator and l.ends with `log R`.) -/
def Stmt : Prop :=
  ∀ (χ : ℝ → ℝ), IsCutoff χ → ∀ (a : ℕ), a ≤ 5 → ∀ (f : ℝ → (Dir → ℝ) → ℂ) (C : ℝ) (Cq : ℕ → ℝ),
    (∀ R : ℝ, 2 ≤ R →
      ContDiffOn ℝ ∞ (f R) {k | k ≠ 0} ∧ (∀ k, 1 ≤ enorm4 k → f R k = 0) ∧
      ∀ (q : ℕ) (k : Dir → ℝ), k ≠ 0 → enorm4 k ≤ 1 →
        ‖iteratedFDeriv ℝ q (f R) k‖ ≤
          Cq q * enorm4 k ^ (-(a : ℝ) - q) * (Real.log R + |Real.log (enorm4 k)| + 1) ^ C) →
    ∃ Cq' : ℕ → ℝ, ∀ R : ℝ, 2 ≤ R →
      (∀ x : Dir → ℝ, Integrable (extIntegrand χ a (f R) x)) ∧
      ContDiff ℝ ∞ (fourierExt χ a (f R)) ∧
      ∀ (q : ℕ) (x : Dir → ℝ), 1 ≤ enorm4 x →
        ‖iteratedFDeriv ℝ q (fourierExt χ a (f R)) x‖ ≤
          Cq' q * enorm4 x ^ ((a : ℝ) - 4 - q) * (1 + Real.log R + Real.log (2 + enorm4 x)) ^ (max C 0 + 1)

end Extension

namespace Reproduction

/-- **x.reproduction** (new node; B:33-53, (e.reproduction)), from the predicate
`IsLaplaceCoeffs` (`Paper/Defs/S11Crit`) of the coefficients `F₀, …, F₃` of Laplace's expansion at a coarse field
for the actions `W_{∞,0}, W_{∞,1}, W_{∞,2}` of the flow: (i) on every coarse torus such coefficients exist; (ii) their
first derivatives at the flat field vanish (by the gauge invariance; the `F_h` are determined near the flat field up
to constants); (iii) along every sequence of tori whose sides tend to infinity, the derivatives of order `l` at the
flat field (`V = exp(β^{-1/2}B)`, `B = 0`) at the projected links tend to those of (e.reproduction):
`D^lF_h(1) = D^l(W_{∞,h} + [h ≥ 1]a_{∞,h}W_{∞,0})(1)` for `2 ≤ l` and `l + 2h ≤ 6` (`l ≤ 6`, `l' ≤ 4` and the
second derivative of `F₂`, B:47-53), as the cover forms (M1 `coverForm`) of the actions. The identification of the
expansion in the gauge coordinates with the intrinsic integral belongs to the proof. Used by l.fieldenergy, x.joint
and l.ends (B:437, B:603). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (Fd : M2.PertFlow K q),
    let W : Fin 3 → LocalAction N Fd.c Fd.Cj := fun h => Fd.Winf ⟨h, by omega⟩
    (∀ L : ℕ+, ∃ F, IsLaplaceCoeffs K W L F) ∧
    (∀ (L : ℕ+) (F : Fin 4 → Field (Torus L) (SU N) → ℝ), IsLaplaceCoeffs K W L F →
      ∀ (h : Fin 4) (f : Link (Torus L)) (Y : Lie N), dirDeriv (fun B => F h (expField B)) 0 ![f] ![Y] = 0) ∧
    ∀ (Ls : ℕ → ℕ+) (F : (m : ℕ) → Fin 4 → Field (Torus (Ls m)) (SU N) → ℝ),
      Tendsto (fun m => (Ls m : ℕ)) atTop atTop →
      (∀ m, IsLaplaceCoeffs K W (Ls m) (F m)) →
      ∀ (h : Fin 3) (l : ℕ) (hl : 2 ≤ l), l + 2 * (h : ℕ) ≤ 6 →
        ∀ (es : Fin l → Link ℤ) (Ys : Fin l → Lie N),
          Tendsto (fun m => dirDeriv (fun B => F m (Fin.castLE (by omega) h) (expField B)) 0
              (fun r => projLink (Ls m) (es r)) Ys) atTop
            (𝓝 (coverForm (W h).a l (by omega) es Ys +
              if h = 0 then 0 else Fd.ainf h * coverForm (W 0).a l (by omega) es Ys))

end Reproduction

namespace Spin

/-- **x.spin** (new node; (e.kd), (e.spin), B:128-146; M3C finding 5): for `𝒦` the second derivative of `W_{∞,0}` at
`U^{(t)}` in transport coordinates and `𝒫 = 𝒦 + 𝒟𝒟*` on one lattice: the products converge absolutely and `𝒦𝒟 = 0`
(e.kd); the coefficients of `t^j` of `𝒫` in transport frames are absolutely summable over the second link; and the
symbols in transport frames (`frameSymbol`, the second links of the direction `i'`) satisfy (e.spin):
`𝒫̂^{[0]}(k) = |k|²I + O(|k|⁴)`, `𝒫̂^{[1]}(k) = -2Ω ad_X + O(|k|²)` (`t𝒫̂^{[1]} = -2𝔷Ω + O(t|k|²)`) and
`𝒫̂^{[2]}(k) = O(1)`, for `|k| ≤ 1`, where each derivative in `k` of an error term lowers its power by one, down to
zero (the natural subtraction `p - m`). Uniform in `‖X‖ ≤ 1` (the constants come after the flow, M3C finding 7).
Used by l.kernels, l.polygen and l.insert. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ Fd : M2.PertFlow K q, ∃ C : ℕ → ℝ, ∀ X : Lie N, ‖X‖ ≤ 1 →
    let Kk := Kker (Fd.Winf 0).toLocalTerms X
    let D := Dker0 X
    let P := Kk + D.mul D.adj
    let w := fun (i' : Dir) (e' : Link ℤ) => if e'.2 = i' then (1 : ℝ) else 0
    Kk.MulSummable D ∧ D.MulSummable D.adj ∧ Kk.mul D = 0 ∧
    (∀ (j : Fin 3) (e : Link ℤ) (α β : LieIdx N),
      Summable fun e' : Link ℤ => |taylorCoeff j (fun t => P.frame X linkSites linkSites t e e' α β)|) ∧
    ∀ (e : Link ℤ) (i' : Dir) (α β : LieIdx N) (m : ℕ) (k : Dir → ℝ), enorm4 k ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun k => frameSymbol X linkSites linkSites P (w i') 0 k e α β -
          if e.2 = i' ∧ α = β then (esq k : ℂ) else 0) k‖ ≤ C m * enorm4 k ^ (4 - m) ∧
      ‖iteratedFDeriv ℝ m (fun k => frameSymbol X linkSites linkSites P (w i') 1 k e α β -
          ((-2 * OmegaM e.2 i' * adMat X α β : ℝ) : ℂ)) k‖ ≤ C m * enorm4 k ^ (2 - m) ∧
      ‖iteratedFDeriv ℝ m (fun k => frameSymbol X linkSites linkSites P (w i') 2 k e α β) k‖ ≤ C m

end Spin

end YMFlow.M3
