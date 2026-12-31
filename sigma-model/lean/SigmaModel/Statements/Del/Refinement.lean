module

public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Statements.JoinCont.Continuum

/-!
# u.del.refineRadius, u.del.refineCompact, u.del.energyLimit, u.del.sampleJoin
P2:L4400–4519 with replacement D1–D4 and referee repairs.
The smooth approximation uses actual finite samples; no weak limit selection.
-/

@[expose] public section

namespace SigmaModel

open Compact Stiff Del MeasureTheory
open scoped ContDiff

def DelRefineRadius.Stmt : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ (η C : ℝ) (b₁ : ℕ), 0 < η → 0 < C →
    ∃ lstar : ℝ, 0 < lstar ∧ ∀ j, refineRadius L η C b₁ j ≤ lstar

/-- D1, P2:L4432–4474. Unit-disk energy bound precedes the joining radius.
The gradient proximity is squared, with rate h_j^(3/10). The mollified fields are
identified only on the buffered joining region; outside it the two fields can be
made exactly equal. `C_radius` is given: the user takes it large, so that the reverse
draws stay in the squares of `refineRadius` (P2:L4400–4411). The derivative bound B
depends on the depth j of the mollification and not on k: it gives the compactness
at fixed spacing. The last clauses of the data describe the fine sample. -/
def DelRefinementMollification.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid →
    ∀ (a η C₀ t₀ C_radius : ℝ) (b₁ : ℕ), 0 < a → 0 < η → η < 1/10 →
    0 < C₀ → 0 < t₀ → 0 < C_radius → r.moveRadius ≤ b₁ →
    ∀ ρ, SmoothMollifier ρ →
    ∃ lstar G : ℝ, 0 < lstar ∧ 1 ≤ G ∧
      (∀ j, 2*refineRadius L η C_radius b₁ j ≤ lstar) ∧
    ∀ rad : ℝ, lstar+2 < rad →
    ∃ (C_R : ℝ) (jmin : ℕ), 0 < C_R ∧ 1 ≤ jmin ∧
    ∀ j ≥ jmin, ∃ B : ℝ, 0 < B ∧ ∀ k ≥ j,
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
    agreesOff (ball (o fine) (Nat.ceil ((lstar+1)/h))) (u fine) (v fine) ∧
    1000*(rad+10)/h < (r.schedule H β R).sideAt false fine ∧
    chordWindow (o fine) (Nat.ceil (100*(rad+10)/h)) (C_R*h^(9/10 : ℝ)) (u fine) ∧
    chordWindow (o fine) (Nat.ceil (100*(rad+10)/h)) (C_R*h^(9/10 : ℝ)) (v fine) ∧
    ∃ U V : JoinContField,
      Set.EqOn U (mollifiedField ρ g (affineField g (o mid) (u mid))) (joinContRegion rad) ∧
      Set.EqOn V (mollifiedField ρ g (affineField g (o mid) (v mid))) (joinContRegion rad) ∧
      JoinContRegular rad U ∧ JoinContRegular rad V ∧
      JoinContDensityBound rad G U ∧ JoinContDensityBound rad G V ∧
      DerivativeBound rad B U ∧ DerivativeBound rad B V ∧
      Set.EqOn U V (joinContDisk (lstar+1))ᶜ ∧
      gradDistanceSq (rad+1) (affineField h (o fine) (u fine)) U ≤ C_R*g^(3/10 : ℝ) ∧
      gradDistanceSq (rad+1) (affineField h (o fine) (v fine)) V ≤ C_R*g^(3/10 : ℝ) ∧
      ∀ z ∈ joinContDisk (rad+1),
        ‖affineField h (o fine) (u fine) z - U z‖ +
          ‖affineField h (o fine) (v fine) z - V z‖ ≤ C_R*g^(9/10 : ℝ)

/-- D2, localized quadratic increment. The gradient distance is used in norm
and the quartic remainder uses P2:L4478. All bond stars meeting the change
region lie in the buffered disk. -/
def DelLocalIncrement.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid →
    ∀ rad B : ℝ, 1 ≤ rad → 1 ≤ B →
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
    ∀ (H β : ℝ) (R : ℕ), ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (100000*(rad+5)/h < (r.schedule H β R).sideAt false i) →
      ∀ o : (r.schedule H β R).LevelSite false i,
      ∀ q q' : Config ((r.schedule H β R).LevelSite false i) 3,
        q ∈ chart r.t.τ → q' ∈ chart r.t.τ →
        agreesOff (ball o (Nat.ceil (rad/h))) q q' →
      let v := affineField h o q
      let w := affineField h o q'
      (∀ e : Bond ((r.schedule H β R).sideAt false i),
        e.1 ∈ ball o (Nat.ceil (100*(rad+10)/h)) →
        chord q e ≤ B*h^(9/10 : ℝ) ∧ chord q' e ≤ B*h^(9/10 : ℝ)) →
      joinContEnergy v (joinContDisk (2*rad+6)) ≤ B →
      joinContEnergy w (joinContDisk (2*rad+6)) ≤ B →
      |spinEnergy r.t ((D.laws false).U i) q' - spinEnergy r.t ((D.laws false).U i) q| ≤
        C*(Real.sqrt (gradDistanceSq (2*rad+6) v w) + h^(3/5 : ℝ))

/-- D4, uniform local sampling of finitely many smooth path templates.
The common first-derivative modulus suffices for Riemann convergence;
outside the buffered sampling region the actual fields can be rough. -/
def DelSmoothIncrement.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid →
    ∀ rad B : ℝ, 1 ≤ rad → 1 ≤ B →
    ∀ modulus : ℝ → ℝ, (∀ a, 0 ≤ modulus a) →
      Filter.Tendsto modulus (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
    ∀ eps : ℝ, 0 < eps →
    ∃ h₀ b₀ : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧
    ∀ (H β : ℝ) (R : ℕ), ∀ hs : (r.schedule H β R).Valid,
      ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      b₀ ≤ D.b i.val →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      100000*(rad+5)/h < (r.schedule H β R).sideAt false i →
      ∀ o : (r.schedule H β R).LevelSite false i,
      ∀ v w : JoinContField, JoinContRegular (200*(rad+10)) v →
        JoinContRegular (200*(rad+10)) w →
      Set.EqOn v w (joinContDisk rad)ᶜ →
      (∀ z ∈ joinContRegion (200*(rad+10)),
        ‖fderiv ℝ v z‖ ≤ B ∧ ‖fderiv ℝ w z‖ ≤ B) →
      (∀ x ∈ joinContRegion (200*(rad+10)), ∀ y ∈ joinContRegion (200*(rad+10)),
        ‖fderiv ℝ v x-fderiv ℝ v y‖ +
          ‖fderiv ℝ w x-fderiv ℝ w y‖ ≤ modulus ‖x-y‖) →
      ∀ q q' : Config ((r.schedule H β R).LevelSite false i) 3,
        q ∈ chart r.t.τ → q' ∈ chart r.t.τ →
        agreesOff (ball o (Nat.ceil (rad/h))) q q' →
      (∀ x ∈ ball o (Nat.ceil (100*(rad+10)/h)),
        (q x : Amb 3) = v (nodePoint h o x) ∧ (q' x : Amb 3) = w (nodePoint h o x)) →
      |spinEnergy r.t ((D.laws false).U i) q' - spinEnergy r.t ((D.laws false).U i) q -
        (joinContEnergy w (joinContDisk (2*rad+6)) -
          joinContEnergy v (joinContDisk (2*rad+6)))| ≤ eps

/-- D3–D4 and P2:L4509–4519. Uniformity is eventual in k, with H's
threshold chosen afterwards. Finitely many path templates control lengths,
minimum jump scales and strict margins; no choice of paths is required
measurably. The larger radius contains every test square. `C_radius` is given,
as in DelRefinementMollification. -/
def DelRefinedPaths.Stmt : Prop :=
  ∀ L : ℕ, ∀ r : Rules 3 L, r.Valid →
    ∀ (a η C₀ t₀ C_radius : ℝ) (b₁ : ℕ), 0 < a → 0 < η → η < 1/10 →
      0 < C₀ → 0 < t₀ → 0 < C_radius → r.moveRadius ≤ b₁ →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ (rad length : ℝ) (kmin : ℕ),
      0 < rad ∧ 0 < length ∧ 1 ≤ kmin ∧
    ∀ k ≥ kmin, ∃ (N : ℕ) (δ window H₀ : ℝ),
      0 < δ ∧ rad+4 < window ∧ scale^2 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    ∀ hs : (r.schedule H β R).Valid, ∀ D : Chain (r.schedule H β R) hs,
      r.ChainValid D →
    ∀ (i : Fin ((r.schedule H β R).J+1)), k ≤ i.val →
    ∀ (o : SiteTower (r.schedule H β R)) (u v : SpinTower (r.schedule H β R)),
      RefinedPair D r.φ r.t b₁ η C₀ C_radius r.τzero t₀ window i k o u v →
    let j : Fin ((r.schedule H β R).J+1) := ⟨i.val-k, by omega⟩
    letI := (r.schedule H β R).levelNeZero hs false j
    let P := ball (o j) (Nat.ceil (rad*(L : ℝ)^k))
    let faces := Finset.univ.filter (fun p => testSquare ratio scale p ⊆ P)
    BallPath r.t P faces ((D.laws false).U j) ψ ratio scale frame
      (η/2000) (2*δ) (length*(1+k)) N (u j) (v j)

end SigmaModel
