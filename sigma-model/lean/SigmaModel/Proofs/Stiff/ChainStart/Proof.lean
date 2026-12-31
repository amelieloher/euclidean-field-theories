module

public import SigmaModel.Statements.Stiff.ClockSupply
import SigmaModel.Proofs.Stiff.ChainStart.Filler
import SigmaModel.Defs.Stiff.Expansion
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Pred.ShortestLift.Geometry

/-!
# `ChainStart`: a chain with the first stage of `Starts`

Target `ChainStart.Stmt` (t.grad.scales, P2:L2817, L2890–2901, L2993). The first stage, the
energies of level zero, the kernels and the reference kernel are those given by `r.Starts` on the
tori of the sides of level zero. All other stages are filler, and every strength is β. The field
`lift` of `Chain.Reached` follows from the definition of `referenceLift` and the translation
invariance of the reference kernel.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped Matrix

namespace SigmaModel.ChainStart

/-- A folded convolution is translation invariant. -/
private theorem planeFold_convKer_translate {S : ℕ} [NeZero S] (κ : Lattice → ℝ)
    (x y z : Site S S) :
    planeFold S (convKer κ) (x + z) (y + z) = planeFold S (convKer κ) x y := by
  simp only [planeFold, LiftChartBounds.fold_conv_displacement]
  exact congrArg (fun a : Site S S =>
      ∑' k : {k : Lattice // (Periods.square S S).proj k = a}, κ k.val)
    (add_sub_add_right_eq_sub y x z)

/-- The plane lift of the correction to `W` of a translation invariant matrix: the kernel
`referenceLift S W K'` is the sum of `W` and the shortest lift, as matrices on the plane. -/
private theorem referenceLift_sub {S : ℕ} [NeZero S] (hS : 3 ≤ S) (W κ : Lattice → ℝ)
    (K' : Matrix (Site S S) (Site S S) ℝ) (hK : K' = planeFold S (convKer κ))
    (x y : Lattice) :
    referenceLift S W K' (y - x) = convKer W x y +
      shortestLift S (fun u v => K' u v - planeFold S (convKer W) u v) x y := by
  have ht : ∀ u v z : Site S S,
      K' (u + z) (v + z) - planeFold S (convKer W) (u + z) (v + z) =
        K' u v - planeFold S (convKer W) u v := by
    intro u v z
    rw [hK, planeFold_convKer_translate, planeFold_convKer_translate]
  have h := (CutShortestLift.proof S hS (K' - planeFold S (convKer W))).2.2.2.2.2.2.1 ht x y
  exact congrArg (W (y - x) + ·) h.symm

variable {s : Schedule} {hs : s.Valid}

/-- The first stage on both grids from one on each. -/
private def pair {P : Bool → Sort*} (actual : P false) (reference : P true) : ∀ ref, P ref
  | false => actual
  | true => reference

/-- The chain with the given data at level zero, the strength β and the reference kernel κ.
All other stages are filler. -/
private noncomputable def startChain (hs : s.Valid) (β : ℝ) (e : Sph s.n)
    (N : ∀ ref, MarkedStage (s.LevelSite ref 0) Empty (s.LevelSite ref 0)
      (InitialLabel (s.sideAt ref 0)) s.n)
    (K : ∀ ref, Matrix (s.LevelSite ref 0) (s.LevelSite ref 0) ℝ)
    (κ : Lattice → ℝ) : Chain s hs where
  b := fun _ => β
  laws ref :=
    letI : NeZero (s.sideAt ref 0) := s.levelNeZero hs ref 0
    letI : NeZero (s.sideAt ref ((0 : Fin (s.J+1)) : ℕ)) := s.levelNeZero hs ref 0
    { U := Fin.cases (motive := fun i => Config (s.LevelSite ref i) s.n → ℝ)
        (initialEnergy β (endZ (N ref))) (fun _ _ => 0)
      Zinitial := endZ (N ref)
      Zstep := fun _ _ => 0
      centres := fun _ _ _ => e
      Zterminal := fun _ => 0 }
  K ref := Fin.cases (motive := fun i => Matrix (s.LevelSite ref i) (s.LevelSite ref i) ℝ)
    (K ref) (fun _ => 0)
  κ := fun _ => κ
  initial := N
  steps _ _ := fillerStage _ _ _ _ _
  allocation _ _ := ⟨0, 0, 0, 0⟩
  terminal ref :=
    letI := s.levelNeZero hs ref (Fin.last s.J)
    fillerStage _ _ _ _ _

end SigmaModel.ChainStart

namespace SigmaModel

open SigmaModel.ChainStart in
theorem ChainStart.proof : ChainStart.Stmt := by
  intro d _ r _ _ hStarts
  obtain ⟨b₀, B₀, m, hb₀, hB₀, hStarts⟩ := hStarts
  refine ⟨b₀, B₀, m, hb₀, hB₀, fun D₀ H β R hs hβ room => ?_⟩
  set s := r.schedule D₀ H β R with hsdef
  have : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
  have : NeZero (s.sideAt true 0) := s.levelNeZero hs true 0
  have hF3 : 3 ≤ s.sideAt false 0 := hs.2.2.2.2.2.2.2.2.1 false 0 (Nat.zero_le _)
  have hT3 : 3 ≤ s.sideAt true 0 := hs.2.2.2.2.2.2.2.2.1 true 0 (Nat.zero_le _)
  obtain ⟨N, N', K, K', hN, hN', htr, hpos, hpos', hL⟩ :=
    hStarts (s.sideAt false 0) (s.sideAt true 0) hF3 (room.larger 0 (Nat.zero_le _)).1 β hβ
      room.start
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos (hb₀.trans hβ)
  let D : Chain s hs := startChain hs β (poleSpin d)
    (pair N N') (pair K K') (referenceLift _ laplaceForm K')
  refine ⟨D, ?_⟩
  exact
    { start := ⟨rfl, rfl⟩
      ratio := ⟨fun _ _ => hβ0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      initial := fun ref => by
        cases ref
        · exact ⟨fun q hq => ⟨hpos q hq, rfl⟩,
            hN.rules.1, hN.rules.2, hN.inputs, hN.step, hN.strength, rfl⟩
        · exact ⟨fun q hq => ⟨hpos' q hq, rfl⟩,
            hN'.rules.1, hN'.rules.2, hN'.inputs, hN'.step, hN'.strength, rfl⟩
      steps := fun _ i hi => absurd hi (Nat.not_lt_zero i.val)
      levels := by
        intro i hi
        obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
        refine ⟨?_, ⟨hL.symmetry, hL.pair⟩, hL.bound, hL.kernel, hL.strip,
          fun h => absurd h (Nat.lt_irrefl 0)⟩
        intro ref
        cases ref
        · exact hL.actual
        · exact hL.reference
      jets := by
        intro i hi
        obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
        exact hL.jets
      first := hL.first rfl
      symmetry := ⟨htr, fun i hi => absurd hi (Nat.not_lt_zero i.val)⟩
      lift := referenceLift_sub hT3 laplaceForm _ K' hL.kernel }

end SigmaModel
