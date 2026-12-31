module

/-!
# M3 x.table: the computational core

Exact symbolic evaluation of the integrand `𝔄_R` of (e.integrand) (the paper, B-twoloop.tex:947-955)
at a **general** point `x ≠ 0` of `ℝ⁴`, by forward-mode jets of order two over a differential polynomial
ring with rational coefficients. Everything here is computable and is evaluated by the kernel
(`decide +kernel`); nothing here is trusted: the soundness theorems relate it to the
definitions of `YMFlow.Paper.Defs.AppB`, `AppBInt`.

Variables (index in the exponent vector): `0..3` the coordinates `x₁..x₄` of the point, `4` `w = |x|⁻²`,
`5` `s = ς = log(|x|/R)`, `6..8` `k_q = R^{-2q}χ^{(q)}(|x|²/R²)` for `q = 1,2,3` (so `χ^{⟨q⟩} = |x|^{2q}k_q`).
The derivations: `∂_i x_j = δ_ij`, `∂_i w = -2x_i w²`, `∂_i s = x_i w`, `∂_i k_q = 2x_i k_{q+1}`, and the
difference `e₀ = χ_R(y) - χ_R(x)` (value `0` at `y = x`) has `∂_i e₀ = 2y_i k_1`.
All lines are multiplied by `4π²` and all graphs divided by `4N⁴` (B:1038), as in `two-loop-table.py`.
-/

@[expose] public section

namespace YMFlow.M3.Table

/-! ## Sparse polynomials -/

/-- A monomial, encoded by its Gödel number `∏_v p_v^{e_v}` (`p_v` the `v`-th prime: `2,3,5,7,11,13,17,19,23`
for the variables `0..8`); the product of monomials is the product of the numbers (unique factorisation). -/
abbrev Mono := Nat

/-- A polynomial: a list of monomials with nonzero rational coefficients, sorted by the monomial number. -/
abbrev Poly := List (Mono × Rat)

/-- The product of two monomials. -/
def monoMul (m m' : Mono) : Mono := m * m'

/-- Comparison of monomial numbers. -/
def monoCmp (m m' : Mono) : Ordering := if m < m' then .lt else if m' < m then .gt else .eq

/-- Insert a term into a sorted polynomial, combining equal monomials and dropping zeros. -/
def insT (m : Mono) (c : Rat) : Poly → Poly
  | [] => [(m, c)]
  | (m', c') :: t =>
    match monoCmp m m' with
    | .lt => (m, c) :: (m', c') :: t
    | .eq => if c + c' == 0 then t else (m, c + c') :: t
    | .gt => (m', c') :: insT m c t

/-- Insert a term unless its coefficient is zero. -/
def ins (m : Mono) (c : Rat) (p : Poly) : Poly := if c == 0 then p else insT m c p

def padd (p q : Poly) : Poly := q.foldl (fun acc t => ins t.1 t.2 acc) p

def psmul (c : Rat) (p : Poly) : Poly := if c == 0 then [] else p.map fun t => (t.1, c * t.2)

def pneg (p : Poly) : Poly := psmul (-1) p

def pmul (p q : Poly) : Poly :=
  p.foldl (fun acc t => q.foldl (fun acc' t' => ins (monoMul t.1 t'.1) (t.2 * t'.2) acc') acc) []

def zeroM : Mono := 1

def pconst (c : Rat) : Poly := if c == 0 then [] else [(zeroM, c)]

/-- The monomial of one variable: its prime. -/
def unitM : Nat → Mono
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | _ => 23

def pvar (v : Nat) : Poly := [(unitM v, 1)]

/-! ## Jets of order two: value, `∂_u`, `∂_v`, `∂_u∂_v` -/

structure Jet where
  a : Poly
  u : Poly
  v : Poly
  uv : Poly

def Jet.add (f g : Jet) : Jet := ⟨padd f.a g.a, padd f.u g.u, padd f.v g.v, padd f.uv g.uv⟩

def Jet.mul (f g : Jet) : Jet :=
  ⟨pmul f.a g.a, padd (pmul f.u g.a) (pmul f.a g.u), padd (pmul f.v g.a) (pmul f.a g.v),
    padd (padd (pmul f.uv g.a) (pmul f.u g.v)) (padd (pmul f.v g.u) (pmul f.a g.uv))⟩

def Jet.smul (c : Rat) (f : Jet) : Jet := ⟨psmul c f.a, psmul c f.u, psmul c f.v, psmul c f.uv⟩

def Jet.zero : Jet := ⟨[], [], [], []⟩

def Jet.const (c : Rat) : Jet := ⟨pconst c, [], [], []⟩

instance : Add Jet := ⟨Jet.add⟩
instance : Mul Jet := ⟨Jet.mul⟩

/-- `δ_{ij}` as a rational. -/
def dl (i j : Nat) : Rat := if i == j then 1 else 0

/-- The indicator of an optional direction. -/
def dOpt (d : Option Nat) (a : Nat) : Rat := match d with
  | some i => dl i a
  | none => 0

/-- The coordinate `x_a` of the point, as a polynomial. -/
def xP (a : Nat) : Poly := pvar a

/-- `x_d` for an optional direction (zero if absent). -/
def xO (d : Option Nat) : Poly := match d with
  | some i => xP i
  | none => []

/-- `δ_{ik}` for two optional directions. -/
def dd (i k : Option Nat) : Rat := match i, k with
  | some i, some k => dl i k
  | _, _ => 0

/-- The jets of the generators at the point in the directions `u = e_i`, `v = e_k`. -/
def jY (i k : Option Nat) (a : Nat) : Jet := ⟨xP a, pconst (dOpt i a), pconst (dOpt k a), []⟩

def jW (i k : Option Nat) : Jet :=
  let w := pvar 4
  let w2 := pmul w w
  ⟨w, psmul (-2) (pmul (xO i) w2), psmul (-2) (pmul (xO k) w2),
    padd (psmul 8 (pmul (pmul (xO i) (xO k)) (pmul w2 w))) (psmul (-2 * dd i k) w2)⟩

def jS (i k : Option Nat) : Jet :=
  let w := pvar 4
  ⟨pvar 5, pmul (xO i) w, pmul (xO k) w,
    padd (psmul (-2) (pmul (pmul (xO i) (xO k)) (pmul w w))) (psmul (dd i k) w)⟩

/-- `k_1` (`base = some 6`) or `e₀ = χ_R(y) - χ_R(x)` (`base = none`, value `0`, derivatives through `k_1`). -/
def jK (i k : Option Nat) (base : Option Nat) : Jet :=
  let q1 := match base with | some _ => pvar 7 | none => pvar 6
  let q2 := match base with | some _ => pvar 8 | none => pvar 7
  ⟨(match base with | some v => pvar v | none => []), psmul 2 (pmul (xO i) q1), psmul 2 (pmul (xO k) q1),
    padd (psmul 4 (pmul (pmul (xO i) (xO k)) q2)) (psmul (2 * dd i k) q1)⟩

/-! ## The lines (times `4π²`) as vectors of jets in the powers `𝔷⁰, 𝔷¹, 𝔷²` -/

structure ZV where
  z0 : Jet
  z1 : Jet
  z2 : Jet

/-- `Ω_{ab}` (paper indices `1,2` are `0,1`). -/
def om (a b : Nat) : Rat := if a == 0 && b == 1 then 1 else if a == 1 && b == 0 then -1 else 0

/-- `(Ω²)_{ab}`. -/
def om2 (a b : Nat) : Rat := if a == b && a < 2 then -1 else 0

/-- The data of the lines at the point for the directions `i`, `k`. -/
structure Lines where
  S : ZV
  G : Nat → Nat → ZV
  Gx : Nat → Nat → ZV
  Gchi : Nat → Nat → ZV

def perpJ (i k : Option Nat) (a : Nat) : Jet :=
  match a with
  | 0 => jY i k 1
  | 1 => Jet.smul (-1) (jY i k 0)
  | _ => Jet.zero

def lines (i k : Option Nat) : Lines :=
  let y := jY i k
  let w := jW i k
  let s := jS i k
  let k1 := jK i k (some 6)
  let e0 := jK i k none
  let r2 := y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3
  let q := y 0 * y 0 + y 1 * y 1 + Jet.smul (-1) (y 2 * y 2 + y 3 * y 3)
  let wp := Jet.smul (1 / 64) r2 + Jet.smul (1 / 48) (q * s)
  let r2s := r2 * s
  let G : Nat → Nat → ZV := fun a b =>
    ⟨Jet.smul (dl a b) w, Jet.smul (-om a b) s,
      Jet.smul (-dl a b) wp + Jet.smul (om2 a b / 4) r2s + Jet.smul (-om2 a b / 6) r2 +
        Jet.smul (1 / 12) (perpJ i k a * perpJ i k b)⟩
  let Gdot : Nat → Nat → ZV := fun a b =>
    ⟨Jet.zero, Jet.const (om a b), Jet.smul (dl a b / 48) q + Jet.smul (-om2 a b / 4) r2⟩
  let Gchi : Nat → Nat → ZV := fun a b =>
    ⟨Jet.zero, k1 * (y a * perpJ i k b + Jet.smul (-1) (perpJ i k a * y b)),
      Jet.smul (-1 / 12) (k1 * r2 * y a * y b)⟩
  let Gx : Nat → Nat → ZV := fun a b =>
    ⟨(Gchi a b).z0 + Jet.smul (-1) (e0 * (Gdot a b).z0), (Gchi a b).z1 + Jet.smul (-1) (e0 * (Gdot a b).z1),
      (Gchi a b).z2 + Jet.smul (-1) (e0 * (Gdot a b).z2)⟩
  ⟨⟨w, Jet.zero, Jet.smul (-1) wp⟩, G, Gx, Gchi⟩

/-! ## Values of the operators `D^{(1)}`, `D^{(2)}` at the point -/

/-- A `𝔷`-vector of polynomials (values at the point). -/
structure ZP where
  p0 : Poly
  p1 : Poly
  p2 : Poly

/-- `x^⊥_a` at the point. -/
def perpP (a : Nat) : Poly := match a with
  | 0 => xP 1
  | 1 => pneg (xP 0)
  | _ => []

def val (f : ZV) : ZP := ⟨f.z0.a, f.z1.a, f.z2.a⟩

/-- `D^{(1)}_i f` at the point from the jet in the direction `u = e_i`: `∂_i f_n - ½x^⊥_i f_{n-1}`. -/
def d1 (i : Nat) (f : ZV) : ZP :=
  ⟨f.z0.u, padd f.z1.u (psmul (-1 / 2) (pmul (perpP i) f.z0.a)),
    padd f.z2.u (psmul (-1 / 2) (pmul (perpP i) f.z1.a))⟩

/-- `D^{(2)}_k f = -∂_k f_n - ½x^⊥_k f_{n-1}` at the point (direction `v = e_k`). -/
def d2 (k : Nat) (f : ZV) : ZP :=
  ⟨pneg f.z0.v, padd (pneg f.z1.v) (psmul (-1 / 2) (pmul (perpP k) f.z0.a)),
    padd (pneg f.z2.v) (psmul (-1 / 2) (pmul (perpP k) f.z1.a))⟩

/-- `D^{(1)}_i D^{(2)}_k f` at the point, from the jet in the directions `u = e_i`, `v = e_k`:
with `g = D^{(2)}_k f`, `g_n = -f_{n,v} - ½x^⊥_k f_{n-1}` and
`∂_i g_n = -f_{n,uv} - ½(Ω_{ki}f_{n-1} + x^⊥_k ∂_i f_{n-1})`. -/
def d12 (i k : Nat) (f : ZV) : ZP :=
  let g := d2 k f
  let gu0 := pneg f.z0.uv
  let gu1 := padd (pneg f.z1.uv) (psmul (-1 / 2) (padd (psmul (om k i) f.z0.a) (pmul (perpP k) f.z0.u)))
  let gu2 := padd (pneg f.z2.uv) (psmul (-1 / 2) (padd (psmul (om k i) f.z1.a) (pmul (perpP k) f.z1.u)))
  ⟨gu0, padd gu1 (psmul (-1 / 2) (pmul (perpP i) g.p0)), padd gu2 (psmul (-1 / 2) (pmul (perpP i) g.p1))⟩

/-! ## Colour sums and graphs -/

/-- Lemma l.colour divided by `4N⁴` (B:1003-1010). -/
def colour (a b c : ZP) : Poly :=
  padd (pneg (padd (pmul (pmul a.p2 b.p0) c.p0) (padd (pmul (pmul a.p0 b.p2) c.p0) (pmul (pmul a.p0 b.p0) c.p2))))
    (psmul (1 / 2) (padd (pmul (pmul a.p1 b.p1) c.p0) (padd (pmul (pmul a.p1 b.p0) c.p1) (pmul (pmul a.p0 b.p1) c.p1))))

/-- The six permutations of `{0,1,2}` (words `σ(0)σ(1)σ(2)`) with their signs. -/
def perms : List ((Nat → Nat) × Rat) :=
  [(fun b => [0, 1, 2].getD b 0, 1), (fun b => [0, 2, 1].getD b 0, -1), (fun b => [1, 0, 2].getD b 0, -1),
   (fun b => [1, 2, 0].getD b 0, 1), (fun b => [2, 0, 1].getD b 0, 1), (fun b => [2, 1, 0].getD b 0, -1)]

def idx4 : List Nat := [0, 1, 2, 3]

/-- The factor `L_b` of (e.vgraph): entry `(ℓ_b, ℓ'_{σ(b)})` of the line, with `D^{(1)}_i` if `b = 0` and
`D^{(2)}_{i'}` if `σ(b) = 0`; `varied` says whether line `b` is the varied line `G̊^χ_x`. -/
def vfactor (σ : Nat → Nat) (b : Nat) (varied : Bool) (i j i' j' : Nat) : ZP :=
  let l := [j, i, j].getD b 0
  let l' := [j', i', j'].getD (σ b) 0
  let d1? := b == 0
  let d2? := σ b == 0
  let L := lines (if d1? then some i else none) (if d2? then some i' else none)
  let f := if varied then L.Gx l l' else L.G l l'
  if d1? then (if d2? then d12 i i' f else d1 i f) else (if d2? then d2 i' f else val f)

/-- `𝔙` for one permutation with the line `var` varied (`none`: unchanged), divided by `4N⁴`, lines
times `4π²`. -/
def vgraph (σ : Nat → Nat) (sg : Rat) (var : Option Nat) : Poly :=
  let isV := fun b => var == some b
  psmul (-sg / 2) <| idx4.foldl (fun acc i => idx4.foldl (fun acc j => idx4.foldl (fun acc i' => idx4.foldl
    (fun acc j' => padd acc (colour (vfactor σ 0 (isV 0) i j i' j') (vfactor σ 1 (isV 1) i j i' j')
      (vfactor σ 2 (isV 2) i j i' j'))) acc) acc) acc) []

/-! ## The ghost graph -/

/-- `N̊_R^* = D^{(1)}S̊_R` and `N̊_R = D^{(2)}S̊_R` at the point, component `i`. -/
def nStar (i : Nat) : ZP := d1 i (lines (some i) none).S
def nRow (i : Nat) : ZP := d2 i (lines none (some i)).S

/-- `r2` at the point. -/
def r2P : Poly := padd (padd (pmul (xP 0) (xP 0)) (pmul (xP 1) (xP 1))) (padd (pmul (xP 2) (xP 2)) (pmul (xP 3) (xP 3)))

/-- `|x^⊥|²` at the point. -/
def pp : Poly := padd (pmul (xP 0) (xP 0)) (pmul (xP 1) (xP 1))

/-- `4π²N̊^χ` (e.insert, B:861) at the point: `|x|⁻²χ^{⟨q⟩} = |x|^{2q-2}k_q`; `sign = -1`: the row, `+1`: the
column `(N̊^χ)*`. -/
def nChi (sign : Rat) (i : Nat) : ZP :=
  ⟨[], pmul (padd (psmul 6 (pvar 6)) (psmul 2 (pmul r2P (pvar 7)))) (perpP i),
    psmul (sign / 2) (pmul (pmul (pvar 6) pp) (xP i))⟩

def gVal (a b : Nat) : ZP := val ((lines none none).G a b)
def gChiVal (a b : Nat) : ZP := val ((lines none none).Gchi a b)

def ghost (col : Nat → ZP) (mat : Nat → Nat → ZP) (row : Nat → ZP) : Poly :=
  psmul (-1 / 2) <| idx4.foldl (fun acc i => idx4.foldl
    (fun acc i' => padd acc (colour (col i) (mat i i') (row i'))) acc) []

def ghostUnchanged : Poly := ghost nStar gVal nRow

def ghostVaried : Poly :=
  padd (padd (ghost (nChi 1) gVal nRow) (ghost nStar gChiVal nRow)) (ghost nStar gVal (nChi (-1)))

/-! ## The integrand at a general point, from its 26 pieces -/

def s012 : Nat → Nat := fun b => [0, 1, 2].getD b 0
def s021 : Nat → Nat := fun b => [0, 2, 1].getD b 0
def s102 : Nat → Nat := fun b => [1, 0, 2].getD b 0
def s120 : Nat → Nat := fun b => [1, 2, 0].getD b 0
def s201 : Nat → Nat := fun b => [2, 0, 1].getD b 0
def s210 : Nat → Nat := fun b => [2, 1, 0].getD b 0

/-- The 26 pieces: for each permutation (with its sign) the unchanged graph and the three graphs with one line
varied, then the unchanged and the varied ghost graphs. -/
def pieces : List Poly :=
  [vgraph s012 1 none, vgraph s012 1 (some 0), vgraph s012 1 (some 1), vgraph s012 1 (some 2),
   vgraph s021 (-1) none, vgraph s021 (-1) (some 0), vgraph s021 (-1) (some 1), vgraph s021 (-1) (some 2),
   vgraph s102 (-1) none, vgraph s102 (-1) (some 0), vgraph s102 (-1) (some 1), vgraph s102 (-1) (some 2),
   vgraph s120 1 none, vgraph s120 1 (some 0), vgraph s120 1 (some 1), vgraph s120 1 (some 2),
   vgraph s201 1 none, vgraph s201 1 (some 0), vgraph s201 1 (some 1), vgraph s201 1 (some 2),
   vgraph s210 (-1) none, vgraph s210 (-1) (some 0), vgraph s210 (-1) (some 1), vgraph s210 (-1) (some 2),
   ghostUnchanged, ghostVaried]

/-- The sum of the pieces with the indices `k` (`k % 4 = 0`: unchanged cubic graphs, `24`: unchanged ghost). -/
def sumIdx (ps : List Poly) (ks : List Nat) : Poly := ks.foldl (fun acc k => padd acc (ps.getD k [])) []

def unchangedIdx : List Nat := [0, 4, 8, 12, 16, 20, 24]
def variedIdx : List Nat := [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25]

/-- `(4π²)³(4N⁴)⁻¹𝔄_R(x)` in the generators: varied graphs minus `2χ^{⟨1⟩}` times the unchanged graphs,
`χ^{⟨1⟩} = |x|²k_1`. -/
def integrandOf (ps : List Poly) : Poly :=
  padd (sumIdx ps variedIdx) (psmul (-2) (pmul (pmul r2P (pvar 6)) (sumIdx ps unchangedIdx)))

def integrand : Poly := integrandOf pieces

/-! ## The claimed form and the reduction modulo `w|x|² = 1` -/

/-- `c₀ + c₁s + c₂s²`. -/
def polyS (c0 c1 c2 : Rat) : Poly := padd (pconst c0) (padd (psmul c1 (pvar 5)) (psmul c2 (pmul (pvar 5) (pvar 5))))

/-- The rows `e₁` and `e₃` of the table (B:1062-1063) combined as in the integrand, in the generators:
`T(e₁) = (10ς+19/6)χ₁ + (4ς+3/8)χ₂ - 2χ₁(ς²+31/12ς-11/48)`, `T(e₃) = (4ς+14/3)χ₁ + 5/8χ₂ - 2χ₁(-ς²+29/12ς-3/16)`. -/
def chi1 : Poly := pmul r2P (pvar 6)
def chi2 : Poly := pmul (pmul r2P r2P) (pvar 7)
def rowE1 : Poly := padd (padd (pmul chi1 (polyS (19 / 6) 10 0)) (pmul chi2 (polyS (3 / 8) 4 0)))
  (psmul (-2) (pmul chi1 (polyS (-11 / 48) (31 / 12) 1)))
def rowE3 : Poly := padd (padd (pmul chi1 (polyS (14 / 3) 4 0)) (pmul chi2 (polyS (5 / 8) 0 0)))
  (psmul (-2) (pmul chi1 (polyS (-3 / 16) (29 / 12) (-1))))

/-- The claim: `|x|⁻⁴(T(e₃) + |x^⊥|²|x|⁻²(T(e₁) - T(e₃)))`. -/
def target : Poly := pmul (pmul (pvar 4) (pvar 4)) (padd rowE3 (pmul (pmul pp (pvar 4)) (padd rowE1 (pneg rowE3))))

/-- The power of `w` (the prime `11`) in a monomial number, and the monomial without it (`fuel` bounds the
power). -/
def wSplit : Nat → Mono → Nat × Mono
  | 0, m => (0, m)
  | f + 1, m => if m % 11 == 0 then let r := wSplit f (m / 11); (r.1 + 1, r.2) else (0, m)

def wPow (m : Mono) : Nat := (wSplit 16 m).1
def dropW (m : Mono) : Mono := (wSplit 16 m).2

def ppow (p : Poly) : Nat → Poly
  | 0 => pconst 1
  | n + 1 => pmul p (ppow p n)

/-- Multiply a monomial with `w^m` by `|x|^{2(M-m)}` and drop `w` (`M ≥ m`). -/
def clearW (M : Nat) (p : Poly) : Poly :=
  p.foldl (fun acc t => padd acc (pmul [(dropW t.1, t.2)] (ppow r2P (M - wPow t.1)))) []

/-- The check of a difference `d`: every power of `w` is at most `4` (so that `clearW 4` multiplies each monomial
with `w^m` by `|x|^{2(4-m)}` and the truncated subtraction `4 - m` is exact; M3B finding 5: without this test
`clearW 4 (w⁵ - w⁴) = []`), and `d` vanishes modulo `w|x|² = 1`. -/
def checkDiff (d : Poly) : Bool := d.all (fun t => wPow t.1 ≤ 4) && clearW 4 d == []

/-- **The check** on given pieces: the integrand minus the claim vanishes modulo `w|x|² = 1`, every power of `w`
being at most `4` (`checkDiff`). -/
def checkOf (ps : List Poly) : Bool := checkDiff (padd (integrandOf ps) (pneg target))

def check : Bool := checkOf pieces

end YMFlow.M3.Table
