module

public import SigmaModel.Defs.Stiff.Disk

/-!
# p.grad.grids: one conditional step on two grids, P2:L2760–2796
The hypotheses on a pair of steps, and the four endpoint potentials on the common graph.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred
open scoped ContDiff

namespace SigmaModel.Stiff

noncomputable section

variable {g g' : Grid} {d : ℕ}

/-- The two conditional steps compared in p.grad.grids: common strength and tests, equal grids or
the four times larger reference, and the matching of the energies, centres and histories.
P2:L968–978, L2746–2757, L2800–2817. -/
def ConditionalPair (φ : ℝ → ℝ) (tests : Tests) (trunc : PassProfile (1/32) (1/16)) (L : ℕ)
    (c B a csp M' p Cc ac Ch ch vh η : ℝ) (M Ader : ℕ → ℝ) (j s₀ : ℕ) (same : Bool)
    (D : ConditionalData g d) (D' : ConditionalData g' d) : Prop :=
  g.L = L ∧ g'.L = L ∧ 100*s₀ ≤ min g.coarse g'.coarse ∧
  D.φ = φ ∧ D'.φ = φ ∧ D.tests = tests ∧ D'.tests = tests ∧
  D.trunc = trunc ∧ D'.trunc = trunc ∧ D.b = D'.b ∧
  D.Input c B a csp M' p Cc ac Ch ch vh M Ader j ∧
  D'.Input c B a csp M' p Cc ac Ch ch vh M Ader j ∧
  (same = true → g.fine = g'.fine ∧ g.coarse = g'.coarse) ∧
  (same = false → 4*g.fine ≤ g'.fine ∧ 4*g.coarse ≤ g'.coarse ∧ g'.remainder = 0) ∧
  IncrementMatch same tests.τ 1 η s₀ D.incoming.U D'.incoming.U ∧
  CentreAgreement D D' same (s₀/100) ∧ HistoryIncrement D D' same Ch ch vh

variable {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ} {m : Match A A' s}

/-- The two changes of a match: fields before (`false`) and after (`true`). P2:L968–972. -/
def MatchedFields (τ : ℝ) (m : Match A A' s) (V : Bool → Config g.Y (d+1))
    (V' : Bool → Config g'.Y (d+1)) : Prop :=
  (∀ t, V t ∈ chart τ ∧ V' t ∈ chart τ ∧ m.agree (V t) (V' t)) ∧
  (∀ Y ∉ A, V false Y = V true Y) ∧ ∀ Y ∉ A', V' false Y = V' true Y

variable (P : RulePatchMap g.index id g'.index id m)

instance : Fintype (Glued P) := by
  classical
  haveI : Finite (Glued P) := Quotient.finite _
  exact Fintype.ofFinite _

instance : DecidableEq (Glued P) := Classical.decEq _

/-- Frames which depend on the centre only, so that equal centres have equal frames.
P2:L2786–2787. -/
def IsSpinFrame (fr : Amb (d+1) → Amb d → Amb (d+1)) : Prop :=
  ∀ T, ‖T‖ = 1 → (∃ e : Amb d →ₗᵢ[ℝ] Amb (d+1), fr T = e) ∧ ∀ a, inner ℝ T (fr T a) = 0

/-- The four endpoint potentials without the common site terms, P2:L2788–2796. The first
argument is the endpoint, the second one the grid (`true` for the second). -/
def gluedPotential (D : ConditionalData g d) (D' : ConditionalData g' d)
    (V : Bool → Config g.Y (d+1)) (V' : Bool → Config g'.Y (d+1))
    (fr : Amb (d+1) → Amb d → Amb (d+1)) (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P)
    (t grid : Bool) : EuclidCoords (Glued P) d → ℝ :=
  if grid then diskBase D' (V' t) (fun x => fr (D'.centres (V' t) x)) i'
  else diskBase D (V t) (fun x => fr (D.centres (V t) x)) i

/-- The two grids inside the common graph. -/
def IsGluing (i : g.X ↪ Glued P) (i' : g'.X ↪ Glued P) : Prop :=
  (∀ t x, i x = glue P (.inl (t,x))) ∧ ∀ t x, i' x = glue P (.inr (t,x))

/-- The set B of P2:L2829: the fine sites in blocks where the centre or the noise can change. The
range j of `Grid.LocalCentres` is that of a coordinate square, hence 2j in graph distance. -/
def gluedChange (j : ℕ) : Finset (Glued P) := by
  classical
  exact (Finset.univ.filter fun x : g.X => g.index x ∈ neighbourhood A (2*j+1)).image
    fun x => glue P (.inl (false,x))

end
end SigmaModel.Stiff
