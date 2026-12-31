module

public import SigmaModel.Defs.Gap.Actual
public import SigmaModel.Defs.Del.Chain

/-!
# x.gap.final-mean, P2:L6181–6205, x.gap.normal-cost P2:L6256–6270.
Use the actual Del and Grad projected tests and cost carriers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Gap

open Compact Hist Grad Stiff Del

noncomputable section

variable {s : Schedule} {hs : s.Valid}

def levelVar (D : Chain s hs) (t : Tests) (K : ReverseKernels s hs false)
    (f : Config (s.LevelSite false 0) s.n → ℂ) (i : Fin (s.J+1)) : ℝ :=
  varL2 ((D.laws false).LevelLaw t D.b i) (projected K f i)

def finalMean (D : Chain s hs) (K : ReverseKernels s hs false)
    (f : Config (s.LevelSite false 0) s.n → ℂ)
    (q : Config (s.LevelSite false (Fin.last s.J)) s.n) : ℂ :=
  letI := s.levelNeZero hs false (Fin.last s.J)
  letI := (D.terminal false).order
  historyMean (D.terminal false).data (projected K f (Fin.last s.J)) (spinState q)

def finalLaw (D : Chain s hs) (t : Tests) (a₂ : ℝ) (cut : PassProfile 1 2)
    (B : Finset (Bond (s.sideAt false s.J))) :
    Measure (Config (s.LevelSite false (Fin.last s.J)) s.n) :=
  letI := s.levelNeZero hs false (Fin.last s.J)
  terminalLaw t (D.b s.J) ((D.laws false).U (Fin.last s.J))
    (D.laws false).Zterminal (fun e q => terminalPass t.mesh 8 a₂ cut q e) B

/-- Count the full interior including the internal sides of four incident faces. -/
def incidentInterior {R K : ℕ} (z : Site (R/K) (R/K)) : Finset (Site R R) :=
  Cal.incident (R := R) (K := K) z \ boundary (Cal.incident (R := R) (K := K) z)

def incidentBonds {R K : ℕ} [NeZero R] (z : Site (R/K) (R/K)) : Finset (Bond R) :=
  Finset.univ.filter fun e => e.1 ∈ incidentInterior (R := R) (K := K) z ∨
    e.tip ∈ incidentInterior (R := R) (K := K) z

/-- The very same clock and marked rules, viewed by the Cal experiment. -/
def calRules {n L : ℕ} (r : Del.Rules n L) (a : ℝ) : Cal.Rules where
  n := n
  L := L
  φ := r.φ
  F := r.F
  κ₀ := r.κ₀
  h := r.h
  CL := r.CL
  csp := r.csp
  η := r.η
  α := r.α
  A := r.A
  E := r.E
  cK := r.cK
  M := r.M
  M' := r.M'
  p := r.power
  c := r.c
  B := r.B
  aPred := r.aPred
  Cc := r.Cc
  ac := r.ac
  C₁ := r.C₁
  cρ := r.cρ
  ρ := r.ρ
  t := r.t
  a₂ := r.a₂
  cut := r.cut
  a := a
  j := r.j
  s₀ := r.s₀
  Ader := r.Ader
  Cmove := r.Cmove
  Pmove := r.Pmove
  cDrop := r.cDrop
  cPath := r.cPath

end
end SigmaModel.Gap
