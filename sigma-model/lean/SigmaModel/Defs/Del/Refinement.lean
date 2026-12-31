module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Defs.Del.Path
public import SigmaModel.Defs.JoinCont.Path

/-!
# u.del.refineRadius, u.del.refineCompact, u.del.energyLimit, u.del.sampleJoin
P2:L4400–4478, P2:L4509–4519; replacement proof D1–D4.
Use actual sample sequences and a literal affine interpolant, with the true cuts.
-/

@[expose] public section

namespace SigmaModel.Del

open Compact Stiff MeasureTheory

noncomputable section

/-- The radii `l_j` of the change sets: `l_0 = b₁`, and
`l_j = l_{j-1} + C L^{-(j-1)} (1 + j + |log η| + log (2 + l_{j-1}))`. P2:L4408–4412. -/
def refineRadius (L : ℕ) (η C : ℝ) (b₁ : ℕ) : ℕ → ℝ
  | 0 => b₁
  | j+1 => let l := refineRadius L η C b₁ j
    l + C*(L : ℝ)^(-(j : ℤ))*(1+(j+1 : ℕ)+|Real.log η|+Real.log (2+l))

/-- The tolerance sequence of P2:L4404. -/
def reverseTolerance (η : ℝ) (j : ℕ) : ℝ := η*(2 : ℝ)^(-(j : ℤ))/32

/-- The accuracy `t'_j = min(t₀, τ₀² L^{-3j})`. P2:L4404. -/
def reverseAccuracy (L : ℕ) (τzero t₀ : ℝ) (j : ℕ) : ℝ :=
  min t₀ (τzero^2*(L : ℝ)^(-(3*(j : ℤ))))

/-- The width `w = ⌈C₀ (1 + log ((2 + |A|)/(ε t)))⌉` of the neighbourhood in which the reverse
draws may differ. P2:L3745. -/
def reverseWidth {X : Type*} (C₀ eps t : ℝ) (A : Finset X) : ℕ :=
  Nat.ceil (C₀*(1+Real.log ((2+(A.card : ℝ))/(eps*t))))

/-- The fixed child of the block `o`: its lower left fine site. P2:L4003–4006, L4401. -/
def refineCorner (g : Grid) (o : g.Y) : g.X :=
  ((axisStart g.L g.remainder o.1.val : ZMod g.fine),
   (axisStart g.L g.remainder o.2.val : ZMod g.fine))

variable {s : Schedule} {hs : s.Valid}

/-- One configuration on every level `0, …, J` of the actual grids. P2:L4415. -/
abbrev SpinTower (s : Schedule) := ∀ i : Fin (s.J+1), Config (s.LevelSite false i) s.n
/-- One site on every level `0, …, J` of the actual grids. P2:L4400. -/
abbrev SiteTower (s : Schedule) := ∀ i : Fin (s.J+1), s.LevelSite false i

/-- Common radius recursion, actual output domains, and accuracy in a fixed
physical window. The witness Sstar is a regular minimum, not the cutoff centre. -/
def RefinedPair (D : Chain s hs) (φ : ℝ → ℝ) (t : Tests)
    (b₁ : ℕ) (η C₀ C_radius τzero t₀ window : ℝ)
    (i : Fin (s.J+1)) (k : ℕ) (o : SiteTower s) (u v : SpinTower s) : Prop :=
  k ≤ i.val ∧
  (∀ l : Fin (s.J+1), i.val-k ≤ l.val → l.val ≤ i.val →
    letI := s.levelNeZero hs false l
    Ecut t.rate (u l) < 8*t.T ∧ Ecut t.rate (v l) < 8*t.T) ∧
  (letI := s.levelNeZero hs false i
   agreesOff (neighbourhood {o i} b₁) (u i) (v i)) ∧
  ∀ l : Fin s.J, i.val-k ≤ l.val → l.val < i.val →
    let g := s.grid hs false l
    letI : NeZero (s.sideAt false l.succ) := s.levelNeZero hs false l.succ
    let j := i.val-l.val
    let eps := reverseTolerance η j
    let acc := reverseAccuracy s.L τzero t₀ j
    let A := ball (o l.succ) (Nat.ceil
      (refineRadius s.L η C_radius b₁ (j-1)*(s.L : ℝ)^(j-1)))
    let W := ball (o l.succ) (Nat.ceil (window*(s.L : ℝ)^(j-1)))
    o l.castSucc = refineCorner g (o l.succ) ∧
    (∀ x, g.index x ∉ neighbourhood A (reverseWidth C₀ eps acc A) →
      u l.castSucc x = v l.castSucc x) ∧
    ∃ Sstar, g.MinimumFamily φ (D.b l.val) t.τ (D.incoming false l) Sstar ∧
      ∀ x, g.index x ∈ W →
        dist (u l.castSucc x) (Sstar (u l.succ) x) ≤ acc ∧
        dist (v l.castSucc x) (Sstar (v l.succ) x) ≤ acc

/-- The point `h (x - o)` of the plane at which `affineField h o` takes the value at the site `x`,
with `x - o` in its shortest representative. P2:L4401. -/
def nodePoint {R : ℕ} [NeZero R] (h : ℝ) (o x : Site R R) : E2 :=
  h • WithLp.toLp 2 ![((x.1-o.1).valMinAbs : ℝ), ((x.2-o.2).valMinAbs : ℝ)]

/-- Local affine interpolant of actual torus nodal samples at spacing `h`, centred on the integer
site `o`. It is affine on the two triangles of each lattice square and is not normalised. The torus
reduction is only in nodal evaluation; the local estimates require an injective buffered lift.
P2:L4401, L4430, L4461. -/
def affineField {R : ℕ} [NeZero R] (h : ℝ) (o : Site R R)
    (q : Spins R 3) (z : E2) : Amb 3 :=
  let a := z 0 / h
  let b := z 1 / h
  let m := Int.floor a
  let n := Int.floor b
  let x := a-m
  let y := b-n
  let p := o + ((m : ZMod R), (n : ZMod R))
  let q₀ : Amb 3 := q p
  let q₁ : Amb 3 := q (p+(1,0))
  let q₂ : Amb 3 := q (p+(0,1))
  let q₃ : Amb 3 := q (p+(1,1))
  if x+y ≤ 1 then (1-x-y) • q₀ + x • q₁ + y • q₂
  else (x+y-1) • q₃ + (1-y) • q₁ + (1-x) • q₂

/-- A mollifier: `C³`, nonnegative, zero outside the open unit disk, of integral one. It is used
for the mollifications of P2:L4493. -/
def SmoothMollifier (ρ : E2 → ℝ) : Prop :=
  ContDiff ℝ 3 ρ ∧ (∀ x, 0 ≤ ρ x) ∧
    (∀ x, 1 ≤ ‖x‖ → ρ x = 0) ∧ (∫ x, ρ x) = 1

/-- The average of `q` at length `h` with weight `ρ`, normalised to unit length. P2:L4493–4495. -/
def mollifiedField (ρ : E2 → ℝ) (h : ℝ) (q : JoinContField) : JoinContField :=
  fun z => hat (∫ x, ρ x • q (z-h • x))

/-- The squared `L²` norm of the difference of the gradients on the disk of radius `r`, without a
factor `1/2`. P2:L4463. -/
def gradDistanceSq (r : ℝ) (u v : JoinContField) : ℝ :=
  ∫ z in joinContDisk r, ∑ a : Fin 2,
    ‖(fderiv ℝ u z - fderiv ℝ v z) (EuclideanSpace.single a 1)‖^2

/-- All chords with first end in a square window are at most `bound`. -/
def chordWindow {R : ℕ} [NeZero R] (o : Site R R) (radius : ℕ) (bound : ℝ)
    (q : Spins R 3) : Prop :=
  ∀ e : Bond R, e.1 ∈ ball o radius → chord q e ≤ bound

/-- The unit lattice step in the direction `a`. P2:L4457. -/
def latticeStep {R : ℕ} (a : Fin 2) : Site R R := if a = 0 then (1,0) else (0,1)

/-- The counting norm squared of all second differences in a square window
(P2:L4455–4459). -/
def secondDifferenceSq {R : ℕ} [NeZero R] (o : Site R R) (radius : ℕ) (q : Spins R 3) : ℝ :=
  ∑ x ∈ ball o radius, ∑ a : Fin 2, ∑ b : Fin 2,
    ‖(q (x+latticeStep a+latticeStep b) : Amb 3) - q (x+latticeStep a) -
      q (x+latticeStep b) + q x‖^2

/-- Uniform slope energy on the disks of radius two, without a factor `1/2`, for fields which need
not have unit length. -/
def SlopeBound (R G : ℝ) (v : JoinContField) : Prop :=
  ∀ z ∈ joinContDisk R,
    ∫ y in Metric.closedBall z 2, ∑ a : Fin 2,
      ‖fderiv ℝ v y (EuclideanSpace.single a 1)‖^2 ≤ G

/-- Bounds for the derivative and its Lipschitz constant on the buffered region. -/
def DerivativeBound (R B : ℝ) (v : JoinContField) : Prop :=
  (∀ x ∈ joinContRegion R, ‖fderiv ℝ v x‖ ≤ B) ∧
  ∀ x ∈ joinContRegion R, ∀ y ∈ joinContRegion R,
    ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ B*‖x-y‖

end
end SigmaModel.Del
