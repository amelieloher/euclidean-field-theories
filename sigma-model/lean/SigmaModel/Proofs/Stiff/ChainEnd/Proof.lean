module

public import SigmaModel.Proofs.Stiff.ChainEnd.Levels

/-!
# `ChainEnd`: the terminal stage and all fields of `Chain.Complete`
P2:L1463–1469, L4573–4582, L5819–5834. Only the terminal stage and the terminal partition
function of a chain which reaches the last level are new. The terminal rules come from `Ends` at
every level, the precision and the sparse defect from `Predictions`, the guards from `LocalTests`
and the room of the schedule, and the rest from `Chain.Reached`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal Matrix

namespace SigmaModel.ChainEnd

/-- A side which suffices for the terminal guard, for `100 s₀` and for a legal grid. -/
private def minSide {d : ℕ} (r : ClockRules d) : ℕ :=
  2000 * (10 * r.t.mesh + r.s₀ + 1) + 100 * r.s₀ + (r.L * r.L + 3 * r.L) + 3

variable {d : ℕ} {r : ClockRules d} {D₀ H β : ℝ} {R : ℕ}
  {hs : (r.schedule D₀ H β R).Valid}

/-- Terminal rules on all levels of both grids. -/
private abbrev TerminalStages (s : Schedule) :=
  ∀ (ref : Bool) (i : Fin (s.J+1)),
    MarkedStage (s.LevelSite ref i) Empty (s.LevelSite ref i) (Bond (s.sideAt ref i)) s.n

/-- The chain with the terminal rules of the last level. -/
private noncomputable def finished (D : Chain (r.schedule D₀ H β R) hs)
    (A : TerminalStages (r.schedule D₀ H β R)) : Chain (r.schedule D₀ H β R) hs :=
  { D with
    terminal := fun ref => A ref (Fin.last _)
    laws := fun ref =>
      { D.laws ref with
        Zterminal :=
          letI := (r.schedule D₀ H β R).levelNeZero hs ref (Fin.last _)
          endZ (A ref (Fin.last _)) } }

private theorem finished_complete (hd : 2 ≤ d) (hS : r.Sizes) (hL : r.LocalTests)
    {D : Chain (r.schedule D₀ H β R) hs} (hR : D.Reached r (r.schedule D₀ H β R).J)
    (hroom : ∀ ref (i : Fin (r.schedule D₀ H β R).J),
      ((r.schedule D₀ H β R).grid hs ref i).Legal)
    {b₁ : ℝ} (hb : ∀ i : Fin ((r.schedule D₀ H β R).J+1), b₁ ≤ D.b i.val)
    (hn : ∀ ref (i : Fin ((r.schedule D₀ H β R).J+1)),
      minSide r ≤ (r.schedule D₀ H β R).sideAt ref i)
    (hP : ∀ b ≥ b₁, ∀ g : Grid, g.Legal → g.L = r.L →
      ∀ (k : ℕ) (κ : Lattice → ℝ) (K : Matrix g.X g.X ℝ),
        ReferenceBound r.F r.h r.CL b κ (r.κ₀ k) → K.transpose = K → (∀ x, ∑ y, K x y = 0) →
        StripBound r.L r.α r.A r.E r.cK K (planeFold g.fine (convKer κ)) →
        IsQuadratic r.c r.B r.csp K ∧
        IsQuadratic r.c r.B r.csp (planeFold g.fine (convKer κ)) ∧
        SparseDefect r.ε r.csp K (planeFold g.fine (convKer κ)) ∧
        (g.A r.φ K).transpose = g.A r.φ K ∧
        (∀ f, r.c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤ quadratic (g.A r.φ K) f) ∧
        (∀ x, ∑ y, |g.A r.φ K x y| * (siteDist x y : ℝ)^2 *
          Real.exp (r.aPred * siteDist x y / g.L) ≤ r.B) ∧
        g.A r.φ K * g.P r.φ K = (g.Q r.φ).transpose ∧
        g.PredictionBound r.φ K r.aPred r.B ∧ (∀ x, ∑ Y, g.P r.φ K x Y = 1) ∧
        ∀ x y, |g.C r.φ K x y| ≤
          r.B * (g.L : ℝ)^2 * Real.exp (-r.aPred * siteDist x y / g.L))
    {A : TerminalStages (r.schedule D₀ H β R)}
    (hlast : ∀ ref i, letI := (r.schedule D₀ H β R).levelNeZero hs ref i
      r.Last (D.b i.val) ((D.laws ref).U i) (A ref i))
    (hmatch :
      letI := (r.schedule D₀ H β R).levelNeZero hs false (Fin.last _)
      letI := (r.schedule D₀ H β R).levelNeZero hs true (Fin.last _)
      r.LastMatched (D.b (r.schedule D₀ H β R).J) (A false (Fin.last _))
        (A true (Fin.last _))) :
    (finished D A).Complete r.toClockData := by
  have (ref : Bool) (i : Fin ((r.schedule D₀ H β R).J+1)) :
      NeZero ((r.schedule D₀ H β R).sideAt ref i) :=
    (r.schedule D₀ H β R).levelNeZero hs ref i
  have h3 (ref : Bool) (i : Fin ((r.schedule D₀ H β R).J+1)) :
      3 ≤ (r.schedule D₀ H β R).sideAt ref i :=
    hs.2.2.2.2.2.2.2.2.1 ref i (Nat.le_of_lt_succ i.isLt)
  have hplane (ref : Bool) (i : Fin ((r.schedule D₀ H β R).J+1)) :=
    plane hd hS hL hR (b₁ := b₁)
      (fun b hb g hg hgL k κ K h1 h2 h3 h4 =>
        have h := hP b hb g hg hgL k κ K h1 h2 h3 h4
        ⟨h.1, h.2.2.1⟩)
      ref i (hb i) ((show r.L * r.L + 3 * r.L ≤ minSide r by unfold minSide; omega).trans
        (hn ref i))
  refine
    { equations := ?equations
      inputs := ?inputs
      levels := fun i => hR.levels i (Nat.le_of_lt_succ i.isLt)
      schur := ?schur
      observations := ?observations
      guards := ?guards
      reserved := hL.reserved
      terminalGuard := ?terminalGuard
      symmetries := ?symmetries
      matched := hmatch
      appended := ?appended
      sparse := fun i => (hplane false i).2
      lift := hR.lift }
  case equations =>
    intro ref
    refine ⟨⟨⟨hR.start.1, hR.start.2, hR.ratio.1, hR.ratio.2⟩, (hR.initial ref).1,
      fun i V hV => (hR.steps ref i i.isLt).2.2.2.2.2.2.2.1 V hV⟩, ?_, fun i => ?_, ?_⟩
    · obtain ⟨h1, h2, -, h4, h5, h6⟩ := (hR.initial ref).2
      exact ⟨h1, h2, h4, h5, h6⟩
    · obtain ⟨h1, h2, -, h4, h5, h6, h7, -⟩ := hR.steps ref i i.isLt
      exact ⟨h1, h2, h4, h5, h6, h7⟩
    · have h := hlast ref (Fin.last _)
      exact ⟨h.rules.1, h.rules.2, h.step, h.strength, rfl⟩
  case inputs =>
    intro ref
    exact ⟨(hR.initial ref).2.2.2.1, fun i => (hR.steps ref i i.isLt).2.2.1,
      (hlast ref (Fin.last _)).inputs⟩
  case schur =>
    intro ref i
    exact (hR.steps ref i i.isLt).2.2.2.2.2.2.2.2.2.2
  case observations =>
    intro ref i
    have := (r.schedule D₀ H β R).levelNeZero hs ref i.castSucc
    have hsym := kernel_symm hd hL hR ref i.castSucc
    have hbound := (hR.levels i.castSucc (Nat.le_of_lt_succ i.castSucc.isLt)).2.2.1
    obtain ⟨hq, -, -, -, h5, h6, h7, h8, h9, h10⟩ :=
      hP (D.b i.val) (hb i.castSucc) ((r.schedule D₀ H β R).grid hs ref i) (hroom ref i) rfl
        i.val (D.κ i.castSucc) (D.K ref i.castSucc) hbound hsym.1 hsym.2
        (strip hS hR ref i.castSucc)
    obtain ⟨-, -, -, -, -, -, -, -, hcentres, hreference, -⟩ := hR.steps ref i i.isLt
    exact ⟨hroom ref i, hq, h5, h6, h7, h8, h9, h10, hcentres, hreference⟩
  case guards =>
    intro ref i
    have := (r.schedule D₀ H β R).levelNeZero hs ref i
    exact ⟨hL.guards _ (h3 ref i), (hplane ref i).1,
      (show 100 * r.s₀ ≤ minSide r by unfold minSide; omega).trans (hn ref i)⟩
  case terminalGuard =>
    refine ⟨hL.mesh, fun ref i => ?_⟩
    have := (r.schedule D₀ H β R).levelNeZero hs ref i
    exact ⟨(show 2000 * (10 * r.t.mesh + r.s₀ + 1) < minSide r by unfold minSide; omega).trans_le
      (hn ref i), fun q hq => hL.small _ (h3 ref i) q hq⟩
  case symmetries =>
    refine ⟨fun ref j => ?_, fun ref i j => ?_, fun ref j => ?_,
      hR.symmetry.1, fun i => hR.symmetry.2 i i.isLt⟩
    · have : NeZero ((r.schedule D₀ H β R).sideAt ref 0) :=
        (r.schedule D₀ H β R).levelNeZero hs ref 0
      let := (D.initial ref).order
      exact (hR.initial ref).2.2.2.1.rotation j
    · let := (D.steps ref i).order
      exact (hR.steps ref i i.isLt).2.2.1.rotation j
    · let := (A ref (Fin.last _)).order
      exact (hlast ref (Fin.last _)).inputs.rotation j
  case appended =>
    intro ref
    refine ⟨A ref, rfl, fun i => ?_⟩
    have h := hlast ref i
    exact ⟨h.rules.1, h.rules.2, h.inputs, h.step, h.strength⟩

end SigmaModel.ChainEnd

namespace SigmaModel

open ChainEnd

/-- The chain which reaches the last level has a completion with the same strengths.
P2:L1463–1469, L4573–4582, L5819–5834. -/
theorem ChainEnd.proof : ChainEnd.Stmt := by
  intro d hd r hS hL hP hE
  obtain ⟨b₁, hb₁, hP⟩ := hP
  obtain ⟨b₂, B₂, m, -, hB₂, hE⟩ := hE
  refine ⟨max b₁ b₂, max B₂ (minSide r), 1, m, le_max_of_le_left hb₁, lt_max_of_lt_left hB₂,
    one_pos, ?_⟩
  intro D₀ H β C' R hs hH hC' hroom D hR hlow hup
  have hb (i : Fin ((r.schedule D₀ H β R).J+1)) : max b₁ b₂ ≤ D.b i.val :=
    hH.trans (hlow i.val (Nat.le_of_lt_succ i.isLt))
  have hroomSide (i : Fin ((r.schedule D₀ H β R).J+1)) :
      B₂ * (1 + Real.log (D.b i.val))^m ≤ (r.schedule D₀ H β R).sideAt false i ∧
        ∀ ref, minSide r ≤ (r.schedule D₀ H β R).sideAt ref i := by
    have hi : i.val ≤ (r.schedule D₀ H β R).J := Nat.le_of_lt_succ i.isLt
    have h1 : 1 ≤ D.b i.val := (hb₁.trans (le_max_left _ _)).trans (hb i)
    have hpow : 1 ≤ (1 + Real.log (D.b i.val))^m :=
      one_le_pow₀ (by have := Real.log_nonneg h1; linarith)
    have h := (hroom.side i.val hi (D.b i.val) h1 ((hup i.val hi).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC'.le))).1
    have hmin : minSide r ≤ (r.schedule D₀ H β R).sideAt false i := by
      have : (minSide r : ℝ) ≤ (r.schedule D₀ H β R).sideAt false i :=
        ((le_max_right B₂ _).trans (le_mul_of_one_le_right
          (le_max_of_le_left hB₂.le) hpow)).trans h
      exact_mod_cast this
    refine ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hpow)).trans h,
      fun ref => ?_⟩
    cases ref
    · exact hmin
    · have := (hroom.larger i.val hi).1
      omega
  have ends (i : Fin ((r.schedule D₀ H β R).J+1)) :
      letI := (r.schedule D₀ H β R).levelNeZero hs false i
      letI := (r.schedule D₀ H β R).levelNeZero hs true i
      ∃ (N : MarkedStage ((r.schedule D₀ H β R).LevelSite false i) Empty
            ((r.schedule D₀ H β R).LevelSite false i)
            (Bond ((r.schedule D₀ H β R).sideAt false i)) (d+1))
        (N' : MarkedStage ((r.schedule D₀ H β R).LevelSite true i) Empty
            ((r.schedule D₀ H β R).LevelSite true i)
            (Bond ((r.schedule D₀ H β R).sideAt true i)) (d+1)),
        r.Last (D.b i.val) ((D.laws false).U i) N ∧
        r.Last (D.b i.val) ((D.laws true).U i) N' ∧ r.LastMatched (D.b i.val) N N' := by
    have := (r.schedule D₀ H β R).levelNeZero hs false i
    have := (r.schedule D₀ H β R).levelNeZero hs true i
    have hi : i.val ≤ (r.schedule D₀ H β R).J := Nat.le_of_lt_succ i.isLt
    exact hE _ _ (hs.2.2.2.2.2.2.2.2.1 false i hi) (hroom.larger i.val hi).1
      (hroom.larger i.val hi).2 (D.b i.val) ((le_max_right _ _).trans (hb i)) (hroomSide i).1
      i.val _ _ _ _ _ (level hR i)
  choose N N' hN using ends
  let A : TerminalStages (r.schedule D₀ H β R) := fun ref => match ref with
    | false => N
    | true => N'
  refine ⟨finished D A, rfl, finished_complete hd hS hL hR hroom.legal (b₁ := b₁)
    (fun i => (le_max_left _ _).trans (hb i)) (fun ref i => (hroomSide i).2 ref) hP
    (A := A) (fun ref i => ?_) (hN (Fin.last _)).2.2⟩
  cases ref
  · exact (hN i).1
  · exact (hN i).2.1

end SigmaModel
