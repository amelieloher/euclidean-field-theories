module

public import SigmaModel.Defs.Stiff.Steps
public import SigmaModel.Statements.Moves.Matching

/-!
# t.grad.scales: the order of the local constants, P2:L980–988, L2345–2350, L2945–2947

`ForLocalTests` is the order of choice of the tests and of the centres; every constant may be
decreased (or increased, for sides and radii) after all earlier ones. Hence two properties which
hold in this order hold together, and the stages can be treated separately. The constants of the
moves come last: by `RuleRaise` they may be raised for all stages together (`ForMoves`).
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Pred SigmaModel.Hist
open scoped ENNReal Matrix

namespace SigmaModel.Stiff

noncomputable section

variable {d : ℕ}

/-- The numerical conditions on the rules, without the thresholds. P2:L2345–2350, L2372–2383. -/
structure ClockRules.Sizes (r : ClockRules d) : Prop where
  bump : IsBump r.φ
  width : 0 < r.h ∧ r.h ≤ r.F.rate/8 ∧ 0 < r.h₁ ∧ r.h₁ ≤ r.h
  entry : 0 < r.cK ∧ r.cK < r.h/4
  space : 0 < r.csp ∧ 8*r.csp < r.cK
  increment : 0 < r.η
  history : 0 < r.α ∧ r.α < r.cK/8 ∧ r.α < r.η/100 ∧ r.α ≤ r.csp/2 ∧ r.α ≤ 1/2
  strip : 0 < r.A ∧ 0 < r.E ∧ 0 < r.CL ∧ 0 < r.ε
  precision : 0 < r.c ∧ 0 < r.B ∧ 0 < r.aPred
  side : 1000000 < r.L ∧ IsDyadic r.L ∧ 8 ≤ r.L*min r.cK (min r.csp r.η)
  errors : ∀ m, 1 ≤ r.e m
  regular : (∀ m, 0 < r.M m) ∧ 0 < r.M' ∧ 0 < r.p
  centres : 0 < r.Cc ∧ 0 < r.ac ∧ ∀ m, 0 < r.Ader m
  margin : r.L^2 ≤ r.s₀ ∧ 1000*(r.j+r.L+2) ≤ r.s₀
  chords : 8 < r.a₂ ∧ 3*r.a₂ ≤ r.a₃

/-- The rules with other constants of the moves. -/
def ClockRules.withMoves (r : ClockRules d) (radius : ℕ) (C : ℝ) (P : ℕ) (cDrop cPath : ℝ) :
    ClockRules d :=
  { r with radius := radius, Cmove := C, Pmove := P, cDrop := cDrop, cPath := cPath }

/-- A property of (radius, C, P, cDrop, cPath) which holds for all large constants and all small
drops of the moves. -/
def ForMoves (Q : ℕ → ℝ → ℕ → ℝ → ℝ → Prop) : Prop :=
  ∃ (radius₀ : ℕ) (C₀ : ℝ) (P₀ : ℕ) (c₀ : ℝ), 1 ≤ C₀ ∧ 0 < c₀ ∧
  ∀ radius ≥ radius₀, ∀ C ≥ C₀, ∀ P ≥ P₀, ∀ cDrop cPath : ℝ,
    0 < cDrop → cDrop ≤ c₀ → 0 < cPath → cPath ≤ c₀ → Q radius C P cDrop cPath

/-- A property of the rules which holds when the tests and the centres are chosen in the order
of the paper, each small (or large) in terms of the earlier ones. The data of the energies and
kernels in the rules (F, h, CL, A, E, α, T, e) are arbitrary. P2:L980–988, L2345–2350. -/
def ForLocalTests (d : ℕ) (φ : ℝ → ℝ) (Q : ClockRules d → Prop) : Prop :=
  ∀ (pen cut : PassProfile 1 2) (a₂ : ℝ), 8 < a₂ →
  ∀ c B aPred cK csp η : ℝ, 0 < c → 0 < B → 0 < aPred → 0 < cK → 0 < csp → 0 < η →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∃ L₀ : ℕ, 1000000 < L₀ ∧ ∀ L ≥ L₀, IsDyadic L → 8 ≤ L*min cK (min csp η) →
  ∀ (M : ℕ → ℝ) (M' p Cc ac : ℝ), (∀ m, 0 < M m) → 0 < M' → 0 < p → 0 < Cc → 0 < ac →
  ∃ h₀ k₀ : ℝ, 0 < h₀ ∧ 0 < k₀ ∧ ∀ h kpen : ℝ, h₀ ≤ h → 0 < kpen → kpen ≤ k₀ →
  ∃ ζ₀ τ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ ζ₀ → 0 < τ → τ ≤ τ₀ →
  ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₁ →
  ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ →
  ∃ ω₁ : ℝ, 0 < ω₁ ∧ ω₁ < 1 ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₁ →
  ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₁ →
  ∃ (r₁ : ℕ) (u₁ : ℝ), 0 < u₁ ∧ ∀ (rcut : ℕ) (u : ℝ), r₁ ≤ rcut → 0 < u → u ≤ u₁ →
  ∀ a₃ : ℝ, 3*a₂ ≤ a₃ → ∃ m₁ : ℕ, ∀ mesh ≥ m₁,
  ∀ S : ℝ, 0 < S → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
  ∀ r : ClockRules d, r.φ = φ → r.t.Valid →
    r.t.penProfile = pen → r.cut = cut → r.a₂ = a₂ → r.a₃ = a₃ →
    r.c = c → r.B = B → r.aPred = aPred → r.cK = cK → r.csp = csp → r.η = η →
    r.ε = ε → r.L = L → r.M = M → r.M' = M' → r.p = p → r.Cc = Cc → r.ac = ac →
    r.t.h = h → r.t.kpen = kpen → r.t.ζ = ζ → r.t.τ = τ → r.t.ν₀ = ν → r.t.T = T →
    r.t.rate = ω → r.t.σ = σ → r.t.rcut = rcut → r.t.ε = u → r.t.mesh = mesh → r.t.δ = δ →
    (r.s₀ : ℝ) ≤ S*(1+|Real.log δ|) → r.Sizes → Q r

theorem ForLocalTests.mono {φ : ℝ → ℝ} {Q Q' : ClockRules d → Prop} (h : ∀ r, Q r → Q' r)
    (H : ForLocalTests d φ Q) : ForLocalTests d φ Q' := by
  intro pen cut a₂ ha₂ c B aPred cK csp η h1 h2 h3 h4 h5 h6
  obtain ⟨ε₀, hε₀, H⟩ := H pen cut a₂ ha₂ c B aPred cK csp η h1 h2 h3 h4 h5 h6
  refine ⟨ε₀, hε₀, fun ε hε hε' => ?_⟩
  obtain ⟨L₀, hL₀, H⟩ := H ε hε hε'
  refine ⟨L₀, hL₀, fun L hL hL1 hL2 M M' p Cc ac m1 m2 m3 m4 m5 => ?_⟩
  obtain ⟨h₀, k₀, hh₀, hk₀, H⟩ := H L hL hL1 hL2 M M' p Cc ac m1 m2 m3 m4 m5
  refine ⟨h₀, k₀, hh₀, hk₀, fun hh k n1 n2 n3 => ?_⟩
  obtain ⟨ζ₀, τ₀, z1, z2, z3, z4, H⟩ := H hh k n1 n2 n3
  refine ⟨ζ₀, τ₀, z1, z2, z3, z4, fun ζ τ y1 y2 y3 y4 => ?_⟩
  obtain ⟨ν₁, hν, H⟩ := H ζ τ y1 y2 y3 y4
  refine ⟨ν₁, hν, fun ν x1 x2 => ?_⟩
  obtain ⟨T₁, hT, H⟩ := H ν x1 x2
  refine ⟨T₁, hT, fun T w1 w2 => ?_⟩
  obtain ⟨ω₁, hω, hω1, H⟩ := H T w1 w2
  refine ⟨ω₁, hω, hω1, fun ω v1 v2 => ?_⟩
  obtain ⟨σ₁, hσ, H⟩ := H ω v1 v2
  refine ⟨σ₁, hσ, fun σ s1 s2 => ?_⟩
  obtain ⟨r₁, u₁, hu, H⟩ := H σ s1 s2
  refine ⟨r₁, u₁, hu, fun rc u q1 q2 q3 a₃ ha₃ => ?_⟩
  obtain ⟨m₁, H⟩ := H rc u q1 q2 q3 a₃ ha₃
  refine ⟨m₁, fun mesh hm S hS => ?_⟩
  obtain ⟨δ₁, hδ, H⟩ := H mesh hm S hS
  refine ⟨δ₁, hδ, fun δ d1 d2 r => ?_⟩
  intros
  exact h r (by apply H δ d1 d2 r <;> assumption)

/-- Two properties which hold in this order hold together. -/
theorem ForLocalTests.and {φ : ℝ → ℝ} {Q Q' : ClockRules d → Prop}
    (H : ForLocalTests d φ Q) (H' : ForLocalTests d φ Q') :
    ForLocalTests d φ (fun r => Q r ∧ Q' r) := by
  intro pen cut a₂ ha₂ c B aPred cK csp η h1 h2 h3 h4 h5 h6
  obtain ⟨ε₀, hε₀, H⟩ := H pen cut a₂ ha₂ c B aPred cK csp η h1 h2 h3 h4 h5 h6
  obtain ⟨ε₀', hε₀', H'⟩ := H' pen cut a₂ ha₂ c B aPred cK csp η h1 h2 h3 h4 h5 h6
  refine ⟨min ε₀ ε₀', lt_min hε₀ hε₀', fun ε hε hε' => ?_⟩
  obtain ⟨L₀, hL₀, H⟩ := H ε hε (hε'.trans (min_le_left _ _))
  obtain ⟨L₀', hL₀', H'⟩ := H' ε hε (hε'.trans (min_le_right _ _))
  refine ⟨max L₀ L₀', lt_max_of_lt_left hL₀,
    fun L hL hL1 hL2 M M' p Cc ac m1 m2 m3 m4 m5 => ?_⟩
  obtain ⟨h₀, k₀, hh₀, hk₀, H⟩ :=
    H L ((le_max_left _ _).trans hL) hL1 hL2 M M' p Cc ac m1 m2 m3 m4 m5
  obtain ⟨h₀', k₀', hh₀', hk₀', H'⟩ :=
    H' L ((le_max_right _ _).trans hL) hL1 hL2 M M' p Cc ac m1 m2 m3 m4 m5
  refine ⟨max h₀ h₀', min k₀ k₀', lt_max_of_lt_left hh₀, lt_min hk₀ hk₀', fun hh k n1 n2 n3 => ?_⟩
  obtain ⟨ζ₀, τ₀, z1, z2, z3, z4, H⟩ :=
    H hh k ((le_max_left _ _).trans n1) n2 (n3.trans (min_le_left _ _))
  obtain ⟨ζ₀', τ₀', z1', z2', z3', z4', H'⟩ :=
    H' hh k ((le_max_right _ _).trans n1) n2 (n3.trans (min_le_right _ _))
  refine ⟨min ζ₀ ζ₀', min τ₀ τ₀', lt_min z1 z1', (min_le_left _ _).trans z2, lt_min z3 z3',
    (min_le_left _ _).trans_lt z4, fun ζ τ y1 y2 y3 y4 => ?_⟩
  obtain ⟨ν₁, hν, H⟩ := H ζ τ y1 (y2.trans (min_le_left _ _)) y3 (y4.trans (min_le_left _ _))
  obtain ⟨ν₁', hν', H'⟩ :=
    H' ζ τ y1 (y2.trans (min_le_right _ _)) y3 (y4.trans (min_le_right _ _))
  refine ⟨min ν₁ ν₁', lt_min hν hν', fun ν x1 x2 => ?_⟩
  obtain ⟨T₁, hT, H⟩ := H ν x1 (x2.trans (min_le_left _ _))
  obtain ⟨T₁', hT', H'⟩ := H' ν x1 (x2.trans (min_le_right _ _))
  refine ⟨min T₁ T₁', lt_min hT hT', fun T w1 w2 => ?_⟩
  obtain ⟨ω₁, hω, hω1, H⟩ := H T w1 (w2.trans (min_le_left _ _))
  obtain ⟨ω₁', hω', hω1', H'⟩ := H' T w1 (w2.trans (min_le_right _ _))
  refine ⟨min ω₁ ω₁', lt_min hω hω', (min_le_left _ _).trans_lt hω1, fun ω v1 v2 => ?_⟩
  obtain ⟨σ₁, hσ, H⟩ := H ω v1 (v2.trans (min_le_left _ _))
  obtain ⟨σ₁', hσ', H'⟩ := H' ω v1 (v2.trans (min_le_right _ _))
  refine ⟨min σ₁ σ₁', lt_min hσ hσ', fun σ s1 s2 => ?_⟩
  obtain ⟨r₁, u₁, hu, H⟩ := H σ s1 (s2.trans (min_le_left _ _))
  obtain ⟨r₁', u₁', hu', H'⟩ := H' σ s1 (s2.trans (min_le_right _ _))
  refine ⟨max r₁ r₁', min u₁ u₁', lt_min hu hu', fun rc u q1 q2 q3 a₃ ha₃ => ?_⟩
  obtain ⟨m₁, H⟩ := H rc u ((le_max_left _ _).trans q1) q2 (q3.trans (min_le_left _ _)) a₃ ha₃
  obtain ⟨m₁', H'⟩ :=
    H' rc u ((le_max_right _ _).trans q1) q2 (q3.trans (min_le_right _ _)) a₃ ha₃
  refine ⟨max m₁ m₁', fun mesh hm S hS => ?_⟩
  obtain ⟨δ₁, hδ, H⟩ := H mesh ((le_max_left _ _).trans hm) S hS
  obtain ⟨δ₁', hδ', H'⟩ := H' mesh ((le_max_right _ _).trans hm) S hS
  refine ⟨min δ₁ δ₁', lt_min hδ hδ', fun δ d1 d2 r => ?_⟩
  intros
  exact ⟨by apply H δ d1 (d2.trans (min_le_left _ _)) r <;> assumption,
    by apply H' δ d1 (d2.trans (min_le_right _ _)) r <;> assumption⟩

theorem ForMoves.mono {Q Q' : ℕ → ℝ → ℕ → ℝ → ℝ → Prop}
    (h : ∀ radius C P cDrop cPath, 1 ≤ C → 0 < cDrop → 0 < cPath →
      Q radius C P cDrop cPath → Q' radius C P cDrop cPath)
    (H : ForMoves Q) : ForMoves Q' := by
  obtain ⟨ra, C, P, c, h1, h2, H⟩ := H
  exact ⟨ra, C, P, c, h1, h2, fun ra' hra C' hC P' hP cD cP e1 e2 e3 e4 =>
    h _ _ _ _ _ (h1.trans hC) e1 e3 (H ra' hra C' hC P' hP cD cP e1 e2 e3 e4)⟩

theorem ForMoves.and {Q Q' : ℕ → ℝ → ℕ → ℝ → ℝ → Prop} (H : ForMoves Q) (H' : ForMoves Q') :
    ForMoves (fun radius C P cDrop cPath =>
      Q radius C P cDrop cPath ∧ Q' radius C P cDrop cPath) := by
  obtain ⟨ra, C, P, c, h1, h2, H⟩ := H
  obtain ⟨ra', C', P', c', h1', h2', H'⟩ := H'
  refine ⟨max ra ra', max C C', max P P', min c c', h1.trans (le_max_left _ _), lt_min h2 h2',
    fun x hx y hy z hz cD cP e1 e2 e3 e4 => ⟨?_, ?_⟩⟩
  · exact H x ((le_max_left _ _).trans hx) y ((le_max_left _ _).trans hy) z
      ((le_max_left _ _).trans hz) cD cP e1 (e2.trans (min_le_left _ _)) e3
      (e4.trans (min_le_left _ _))
  · exact H' x ((le_max_right _ _).trans hx) y ((le_max_right _ _).trans hy) z
      ((le_max_right _ _).trans hz) cD cP e1 (e2.trans (min_le_right _ _)) e3
      (e4.trans (min_le_right _ _))

end
end SigmaModel.Stiff
