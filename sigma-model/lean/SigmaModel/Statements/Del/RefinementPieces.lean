module

public import SigmaModel.Statements.Del.Refinement

/-!
# The pieces of u.del.refineCompact and u.del.sampleJoin (P2:L4400–4519)
DelRefinementMollification is the composition of the estimates for the actual samples
and of the mollification of one lattice sample. DelRefinedPaths is the composition of
DelRefinementMollification and of the joining of two samples which are close to
regular fields. The assemblies are in RefinementAssembly.
-/

@[expose] public section

namespace SigmaModel

open Compact Stiff Del MeasureTheory
open scoped ContDiff

/-- D1, first part, P2:L4414–4466. The actual samples of a refined pair at the fine
depth k and at the depth j of the mollification: change region, chords, second
differences, unit energy, and the closeness of the two depths (the summed increments).
The energy bound G precedes the radius. -/
def DelRefinementEstimates.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid →
    ∀ (a η C₀ t₀ C_radius : ℝ) (b₁ : ℕ), 0 < a → 0 < η → η < 1/10 →
    0 < C₀ → 0 < t₀ → 0 < C_radius → r.moveRadius ≤ b₁ →
    ∃ lstar G : ℝ, 0 < lstar ∧ 1 ≤ G ∧
      (∀ j, 2*refineRadius L η C_radius b₁ j ≤ lstar) ∧
    ∀ rad : ℝ, lstar+2 < rad →
    ∃ (C_R : ℝ) (jmin : ℕ), 0 < C_R ∧ 1 ≤ jmin ∧
    ∀ j ≥ jmin, ∀ k ≥ j,
    ∃ window H₀ : ℝ, rad+4 < window ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    ∀ hs : (r.schedule H β R).Valid, ∀ D : Chain (r.schedule H β R) hs,
      r.ChainValid D →
    ∀ (i : Fin ((r.schedule H β R).J+1)), k ≤ i.val →
    ∀ (o : SiteTower (r.schedule H β R)) (u v : SpinTower (r.schedule H β R)),
      RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o u v →
    let fine : Fin ((r.schedule H β R).J+1) := ⟨i.val-k, by omega⟩
    let mid : Fin ((r.schedule H β R).J+1) := ⟨i.val-j, by omega⟩
    letI := (r.schedule H β R).levelNeZero hs false fine
    letI := (r.schedule H β R).levelNeZero hs false mid
    let h := (L : ℝ)^(-(k : ℤ))
    let g := (L : ℝ)^(-(j : ℤ))
    let uf := affineField h (o fine) (u fine)
    let vf := affineField h (o fine) (v fine)
    let um := affineField g (o mid) (u mid)
    let vm := affineField g (o mid) (v mid)
    agreesOff (ball (o fine) (Nat.ceil ((lstar+1)/h))) (u fine) (v fine) ∧
    1000*(rad+10)/h < (r.schedule H β R).sideAt false fine ∧
    1000*(rad+10)/g < (r.schedule H β R).sideAt false mid ∧
    chordWindow (o fine) (Nat.ceil (100*(rad+10)/h)) (C_R*h^(9/10 : ℝ)) (u fine) ∧
    chordWindow (o fine) (Nat.ceil (100*(rad+10)/h)) (C_R*h^(9/10 : ℝ)) (v fine) ∧
    chordWindow (o mid) (Nat.ceil (100*(rad+10)/g)) (C_R*g^(9/10 : ℝ)) (u mid) ∧
    chordWindow (o mid) (Nat.ceil (100*(rad+10)/g)) (C_R*g^(9/10 : ℝ)) (v mid) ∧
    secondDifferenceSq (o mid) (Nat.ceil (100*(rad+10)/g)) (u mid) ≤ C_R*g^(4/5 : ℝ) ∧
    secondDifferenceSq (o mid) (Nat.ceil (100*(rad+10)/g)) (v mid) ≤ C_R*g^(4/5 : ℝ) ∧
    SlopeBound (rad+1) G um ∧ SlopeBound (rad+1) G vm ∧
    Set.EqOn um vm (joinContRegion (rad+1) \ joinContDisk lstar) ∧
    gradDistanceSq (rad+1) uf um ≤ C_R*g^(3/10 : ℝ) ∧
    gradDistanceSq (rad+1) vf vm ≤ C_R*g^(3/10 : ℝ) ∧
    ∀ z ∈ joinContDisk (rad+1),
      ‖uf z - um z‖ ≤ C_R*g^(9/10 : ℝ) ∧ ‖vf z - vm z‖ ≤ C_R*g^(9/10 : ℝ)

/-- D1, second part, P2:L4461–4474. One lattice sample with small chords and second
differences has a regular mollification at its own spacing. The last clause carries
the closeness of any other sampled field over to the mollification. -/
def DelSampleMollification.Stmt : Prop :=
  ∀ L : ℕ, 10 ≤ L → ∀ ρ, SmoothMollifier ρ → ∀ G : ℝ, 1 ≤ G →
    ∃ G' : ℝ, 1 ≤ G' ∧ ∀ rad : ℝ, 1 ≤ rad → ∀ C : ℝ, 0 < C →
    ∃ (C' : ℝ) (jmin : ℕ), 0 < C' ∧ 1 ≤ jmin ∧
    ∀ j ≥ jmin,
    let g := (L : ℝ)^(-(j : ℤ))
    ∃ B : ℝ, 0 < B ∧
    ∀ (R : ℕ) [NeZero R], 1000*(rad+10)/g < R →
    ∀ (o : Site R R) (q : Spins R 3),
      chordWindow o (Nat.ceil (100*(rad+10)/g)) (C*g^(9/10 : ℝ)) q →
      secondDifferenceSq o (Nat.ceil (100*(rad+10)/g)) q ≤ C*g^(4/5 : ℝ) →
      SlopeBound (rad+1) G (affineField g o q) →
    let U := mollifiedField ρ g (affineField g o q)
    JoinContRegular rad U ∧ JoinContDensityBound rad G' U ∧ DerivativeBound rad B U ∧
    ∀ (R' : ℕ) [NeZero R'] (h : ℝ) (o' : Site R' R') (q' : Spins R' 3), 0 < h →
      let w := affineField h o' q'
      gradDistanceSq (rad+1) w (affineField g o q) ≤ C*g^(3/10 : ℝ) →
      (∀ z ∈ joinContDisk (rad+1), ‖w z - affineField g o q z‖ ≤ C*g^(9/10 : ℝ)) →
      gradDistanceSq (rad+1) w U ≤ C'*g^(3/10 : ℝ) ∧
        ∀ z ∈ joinContDisk (rad+1), ‖w z - U z‖ ≤ C'*g^(9/10 : ℝ)

/-- D3–D4 and P2:L4509–4519. Two configurations on one level, of spacing L^(-k),
which are close to regular fields with a fixed energy and derivative bound are joined
by a path. The compactness is over the fields, at fixed j and B; the finitely many
templates come from JoinContinuum, the lattice transfer from DelLocalIncrement and
DelSmoothIncrement, and the jumps become `profileJump`. -/
def DelSampleJoin.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid → ∀ a : ℝ, 0 < a →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∀ eps lstar G : ℝ, 0 < eps → 0 < lstar → 1 ≤ G →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ rad : ℝ, lstar+2 < rad ∧ ∀ C_R : ℝ, 0 < C_R →
    ∃ jmin : ℕ, 1 ≤ jmin ∧ ∀ j ≥ jmin, ∀ B : ℝ, 0 < B →
    ∃ (length : ℝ) (kmin : ℕ), 0 < length ∧ 1 ≤ kmin ∧
    ∀ k ≥ kmin, ∃ (N : ℕ) (δ H₀ : ℝ), 0 < δ ∧ scale^2 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    ∀ hs : (r.schedule H β R).Valid, ∀ D : Chain (r.schedule H β R) hs,
      r.ChainValid D →
    ∀ i : Fin ((r.schedule H β R).J+1),
    letI := (r.schedule H β R).levelNeZero hs false i
    let h := (L : ℝ)^(-(k : ℤ))
    let g := (L : ℝ)^(-(j : ℤ))
    ∀ (o : (r.schedule H β R).LevelSite false i)
      (q q' : Config ((r.schedule H β R).LevelSite false i) 3),
      Ecut r.t.rate q < 8*r.t.T → Ecut r.t.rate q' < 8*r.t.T →
      agreesOff (ball o (Nat.ceil ((lstar+1)/h))) q q' →
      1000*(rad+10)/h < (r.schedule H β R).sideAt false i →
      chordWindow o (Nat.ceil (100*(rad+10)/h)) (C_R*h^(9/10 : ℝ)) q →
      chordWindow o (Nat.ceil (100*(rad+10)/h)) (C_R*h^(9/10 : ℝ)) q' →
    ∀ U V : JoinContField,
      JoinContRegular rad U → JoinContRegular rad V →
      JoinContDensityBound rad G U → JoinContDensityBound rad G V →
      DerivativeBound rad B U → DerivativeBound rad B V →
      Set.EqOn U V (joinContDisk (lstar+1))ᶜ →
      gradDistanceSq (rad+1) (affineField h o q) U ≤ C_R*g^(3/10 : ℝ) →
      gradDistanceSq (rad+1) (affineField h o q') V ≤ C_R*g^(3/10 : ℝ) →
      (∀ z ∈ joinContDisk (rad+1),
        ‖affineField h o q z - U z‖ + ‖affineField h o q' z - V z‖ ≤
          C_R*g^(9/10 : ℝ)) →
    let P := ball o (Nat.ceil (rad*(L : ℝ)^k))
    let faces := Finset.univ.filter (fun p => testSquare ratio scale p ⊆ P)
    BallPath r.t P faces ((D.laws false).U i) ψ ratio scale frame
      eps (2*δ) (length*(1+k)) N q q'

end SigmaModel
