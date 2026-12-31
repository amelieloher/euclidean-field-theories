module

public import SigmaModel.Statements.Del.Balls

/-!
# Assembly of l.del.balls (P2:L3915–3944)
-/

@[expose] public section

namespace SigmaModel

open Compact Grad Del Hist MeasureTheory
open scoped ENNReal ContDiff

theorem delProductBalls_of (red : DelSliceReduction.Stmt) (ball₁ : DelSliceBalls.Stmt) :
    DelProductBalls.Stmt := by
  intro t ht C rate hC hr ψ hψ D s hD hs frame hf eps δ length N radius he hd hl
  obtain ⟨B, hB, est⟩ :=
    ball₁ t ht C rate hC hr ψ hψ D s hD hs frame hf eps δ length N radius he hd hl
  refine ⟨B, hB, ?_⟩
  intro R hR _ hside b U hb hU hZ hprob o faces hfaces pair μ P h₁ h₂ hS f hfm hfb hfs
  obtain ⟨S, hSm, hSae, hSpath⟩ := hS
  have hag : ∀ᵐ z ∂pair, agreesOff P z.1 z.2 := by
    filter_upwards [hSae] with z hz
    obtain ⟨m, _, v, len, _, hlast, _, _, hv, _⟩ := hSpath z hz
    have h := (hv (Fin.last m)).1
    rwa [hlast] at h
  have key := red t ht C rate hC hr ψ hψ D s hD hs frame hf R hR hside b U hb hU hZ hprob
    P faces hfaces pair h₁ h₂ hag S hSm hSae f hfm hfb hfs
    (ENNReal.ofReal (B*Real.exp (7*eps*b)))
    (ENNReal.ofReal (B*Real.exp (7*eps*b)) * ENNReal.ofReal (Real.exp (-4*Real.pi*b))) ?_
  · rw [mul_add, ← mul_assoc]
    exact key
  intro e ν hν₁ hν₂ hν
  have h := est R hR hside b U hb hU hZ hprob o faces hfaces e ν hν₁ hν₂
    (hν.mono fun _ h => h.2) (hν.mono fun z h => hSpath z h.1) f hfm hfb hfs
  rwa [mul_add, ← mul_assoc] at h

end SigmaModel
