module

public import SigmaModel.Defs.Tilt.Replay
public import SigmaModel.Defs.Tilt.Profile
public import SigmaModel.Statements.Geom.ShortRotation

/-!
# x.tilt.paths (P2:L5668–5743)
The replay kernels, the coupled descent of two runs from a fine level to a coarse level, and
the event that a failure component larger than the cutoff meets one of the path squares.

Indices are those of `Cal`: forward `i` is the paper's reversed level `J-i`, and the step
`l : Fin s.J` goes from the fine level `l.castSucc` to the coarse level `l.succ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.Tilt

noncomputable section

variable {s : Schedule} {hs : s.Valid}

/-- The two spin fields of the coupled runs at one level. -/
abbrev FieldPair (s : Schedule) (k : Fin (s.J+1)) :=
  Cal.Level s true k × Cal.Level s true k

/-- The two inputs of one step, on the grid of the step. -/
abbrev StepInput (s : Schedule) (hs : s.Valid) (l : Fin s.J) :=
  Config (s.grid hs true l).X s.n × Config (s.grid hs true l).X s.n

/-- The draws of one step: both observations and words, and the margins. -/
abbrev StepDraw (D : Chain s hs) (l : Fin s.J) :=
  letI := (D.steps true l).order
  PairedDraw (D.steps true l).data

/-- The conclusions of u.tilt.component and u.tilt.marginmoment for the kernel of one step
(P2:L5668–5693): the two forward draws are its marginals, the margin of every connected set of
labels has fractional moments given the inputs, the noise is rotated, and the chord recursion
holds with the sum over connected sets of failed labels. -/
def IsReplayKernel (r : Cal.Rules) (D : Chain s hs) (l : Fin s.J) (C : ℝ) (P : ℕ)
    (Cs : ℝ → ℝ) (κ : Kernel (StepInput s hs l) (StepDraw D l)) : Prop :=
  let g := s.grid hs true l
  letI := (D.steps true l).order
  let d := (D.steps true l).data
  IsMarkovKernel κ ∧
  ∀ v v', v ∈ Cal.levelSupport D r.t true l.castSucc →
    v' ∈ Cal.levelSupport D r.t true l.castSucc →
    let μ := κ (v,v')
    Bg.IsCoupling (forwardDraw d r.φ r.t v) (forwardDraw d r.φ r.t v')
      (μ.map Prod.fst) ∧
    (∀ A : Finset g.TestLabel, Hist.connected d.rules A →
      ∀ a : ℝ, 0 < a → a < 1 →
      (∫⁻ z, (z.2 A)^a ∂μ) ≤
        ENNReal.ofReal (Cs a * (1+Real.log d.b)^P * A.card)) ∧
    ∀ᵐ z ∂μ,
      (∀ y, ∃ (u u' : Sph s.n) (O : Amb s.n →L[ℝ] Amb s.n),
        (u : Amb s.n) = hat (g.mean r.φ v y) ∧
        (u' : Amb s.n) = hat (g.mean r.φ v' y) ∧
        (∀ w, ‖O w‖ = ‖w‖) ∧ O u = (u' : Amb s.n) ∧
        ‖O - ContinuousLinearMap.id ℝ (Amb s.n)‖ = dist u u' ∧
        (-1 < inner ℝ (u : Amb s.n) (u' : Amb s.n) →
          O = Bg.shortestRotation u u') ∧
        O (z.1.1.1 y) = (z.1.2.1 y : Amb s.n)) ∧
      ∀ y : g.Y,
        let w := runState (v,z.1.1.1) z.1.1.2.attempts
        let w' := runState (v',z.1.2.1) z.1.2.2.attempts
        edist (w.2 y) (w'.2 y) ≤
          ENNReal.ofReal (Real.sqrt (gain g r.φ v y * gain g r.φ v' y)) *
            (∑ x, ENNReal.ofReal (g.Q r.φ y x) * edist (v x) (v' x)) +
          ∑ A ∈ connectedTouching d y,
            if A ⊆ drawFailures d z then
              ENNReal.ofReal (C^A.card*d.b^P) * z.2 A *
                ∑ x ∈ componentChildren d A, edist (v x) (v' x)
            else 0

/-- A sample of the coupled runs: both fields at every level and the draws of every step. -/
abbrev DescentSample (D : Chain s hs) :=
  ((k : Fin (s.J+1)) → FieldPair s k) × ((l : Fin s.J) → StepDraw D l)

/-- Everything before the step `l`: the fields down to its input and the earlier draws. -/
abbrev DescentPast (D : Chain s hs) (l : Fin s.J) :=
  ((k : {k : Fin (s.J+1) // k ≤ l.castSucc}) → FieldPair s k.val) ×
  ((m : {m : Fin s.J // m < l}) → StepDraw D m.val)

def descentPast (D : Chain s hs) (l : Fin s.J) (ω : DescentSample D) : DescentPast D l :=
  (fun k => ω.1 k.val, fun m => ω.2 m.val)

def pastInput (D : Chain s hs) (l : Fin s.J) (p : DescentPast D l) : StepInput s hs l :=
  p.1 ⟨l.castSucc, le_rfl⟩

theorem measurable_pastInput (D : Chain s hs) (l : Fin s.J) : Measurable (pastInput D l) := by
  unfold pastInput
  exact (measurable_pi_apply
    (X := fun k : {k : Fin (s.J+1) // k ≤ l.castSucc} => FieldPair s k.val)
    ⟨l.castSucc, le_rfl⟩).comp measurable_fst

/-- The two outputs of a step from its inputs and draws. -/
def stepOutput (D : Chain s hs) (l : Fin s.J) (v : StepInput s hs l) (z : StepDraw D l) :
    FieldPair s l.succ :=
  letI := (D.steps true l).order
  ((runState (v.1,z.1.1.1) z.1.1.2.attempts).2,
    (runState (v.2,z.1.2.1) z.1.2.2.attempts).2)

/-- `Q` is a coupled descent from level `lo` to level `hi`: the fields at `lo` have law `π`,
each later step is drawn from its kernel given everything before it, and its outputs are the
fields at the next level (P2:L5615–5621, L5668–5675). -/
def IsDescent (D : Chain s hs) (lo hi : Fin (s.J+1))
    (κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l))
    (π : Measure (FieldPair s lo)) (Q : Measure (DescentSample D)) : Prop :=
  IsProbabilityMeasure Q ∧ Q.map (fun ω => ω.1 lo) = π ∧
  ∀ l : Fin s.J, lo ≤ l.castSucc → l.succ ≤ hi →
    Q.map (fun ω => (descentPast D l ω, ω.2 l)) =
      (Q.map (descentPast D l)) ⊗ₘ (κ l).comap (pastInput D l) (measurable_pastInput D l) ∧
    ∀ᵐ ω ∂Q, ω.1 l.succ = stepOutput D l (ω.1 l.castSucc) (ω.2 l)

/-- The offsets of sup norm at most `N`. -/
def offsetBox (N : ℕ) : Finset (Site 0 0) :=
  (Finset.Icc (-(N:ℤ)) (N:ℤ) ×ˢ Finset.Icc (-(N:ℤ)) (N:ℤ) : Finset (ℤ × ℤ))

/-- The sup norm radius of a finite set of offsets. -/
def offsetRadius (A : Finset (Site 0 0)) : ℕ :=
  A.sup fun a => max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs

/-- The radii d_k of the path squares (P2:L5698–5703): d_j = d₀ and
d_{k+1} = L (d_k + ρ m + 1), where ρ bounds the length of an exceptional step per label. -/
def pathRadius (L ρ m d₀ j : ℕ) (k : ℕ) : ℕ :=
  Nat.rec d₀ (fun _ d => L * (d + ρ*m + 1)) (k-j)

/-- The event G_m (P2:L5706–5711): at some step of the descent a connected set of more than
`m` failed labels has a label touching the path square of the anchor `x`. -/
def largeBad (D : Chain s hs) (lo hi : Fin (s.J+1)) (ρ m d₀ j : ℕ)
    (x : s.LevelSite true (Fin.last s.J)) : Set (DescentSample D) :=
  {ω | ∃ l : Fin s.J, lo ≤ l.castSucc ∧ l.succ ≤ hi ∧
    letI := (D.steps true l).order
    let d := (D.steps true l).data
    ∃ A : Finset (s.grid hs true l).TestLabel, Hist.connected d.rules A ∧
      A ⊆ drawFailures d (ω.2 l) ∧ m < A.card ∧
      ∃ lab ∈ A, ∃ y ∈ (d.rules lab).patch,
        ∃ a ∈ offsetBox (pathRadius s.L ρ m d₀ j (s.J - l.succ.val)),
          y = placed s.L (s.J - l.succ.val) x a}

end

end SigmaModel.Tilt
