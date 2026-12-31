module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# The fixed point as the limit of the critical field with `g = 1`

Paper `paper/phi44eps.tex`, lines 3358 and 4273: "The critical law is in the weak region at every length `R ≥ R_*` … So the bounds (e.flow.weak) hold in the limit." For small `ε` the critical field with `g = 1`, seen at
the lengths `N_k = k`, satisfies the hypotheses of Proposition 10.1, and the bounds of the weak region hold at these lengths with one constant.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CutoffData

/-- What the proofs of Section 12.1 read from the critical field with `g = 1` at the lengths `N_k = k`. -/
structure CriticalLimits (Cw ε lam : ℝ) : Prop where
  param : IsFlowParam ε 1 lam
  chi_lt_top : ∀ R : ℝ, 0 < R → cutSusceptibility ε 1 lam R < ⊤
  bounds : ∀ᶠ k : ℕ in atTop, WeakBounds Cw ε 1 lam k
  prob : IsProbabilityMeasure (fixedProfile ε)
  profile : ConvergesPolynomially (fun k : ℕ => runningProfile ε 1 lam k) (fixedProfile ε)
  shape : ∀ n : ℕ, 1 ≤ n → ConvergesPolynomially (fun k : ℕ => runningShape ε 1 lam k n) (fixedShape ε n)

theorem exists_criticalLimits (h : FixedPointUniqueness.partShapes.Stmt) :
    ∃ Cw ε₀ : ℝ, 0 ≤ Cw ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → CriticalLimits Cw ε (criticalMass ε 1) := by
  obtain ⟨Cw, ⟨h1, C, h2⟩, hCw⟩ := ((h.and criticalMassFlowCritical).and (eventually_ge_atTop 0)).exists
  obtain ⟨K, hK0, ⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, -, -, hK⟩ :=
    ((h1.and h2).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  refine ⟨Cw, min (min ε₁ ε₂) (1 / 10), hCw, by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hlt
  obtain ⟨hwd, -, hw, -, -⟩ := h2 ε h0.le e2 1 one_pos
  have hN : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlate : IsLateSequence K ε (fun _ => 1) (fun _ => criticalMass ε 1) (fun _ => ⊤) fun k : ℕ => (k : ℝ) :=
    { param := fun _ => ⟨one_pos, fun h => by simp at h⟩
      weak := fun _ => hw.mono fun _ hR => hR.1
      late := hN.atTop_div_const (mul_pos (one_pos.trans_le hK) (Real.exp_pos _))
      before := by
        simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
        exact tendsto_const_nhds }
  obtain ⟨p1, p2, p3⟩ := h1 ε h0 e1 _ _ _ _ hlate
  exact ⟨⟨h0.le, e3.le, one_pos, fun h => by simp at h⟩, hwd.cutSusceptibility_lt_top,
    (hN.eventually_ge_atTop K.Rstar).mono fun k hk => hK0 ▸ (hw _ hk).bounds, p1, p2, p3⟩

instance instIsFiniteMeasureFixedShape (ε : ℝ) (n : ℕ) : IsFiniteMeasure (fixedShape ε n) := by unfold fixedShape; infer_instance

instance instIsFiniteMeasureFixedProfile (ε : ℝ) : IsFiniteMeasure (fixedProfile ε) := by unfold fixedProfile; infer_instance

end Phi44Eps.Proofs.CutoffData
