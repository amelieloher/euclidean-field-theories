module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Proofs.S10.Stationary.Growth
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# The critical law converges as the length tends to infinity

Paper `paper/phi44eps.tex`, lines 3341–3356 and 3542. The critical law with `g = 1` is weak on `[R_*,∞)` by Proposition 8.3, so Proposition 10.1 applies to it along every sequence of lengths that tends to infinity.
This gives the convergence of `y_R`, `P_R` and `μ_{n,R}` as `R → ∞`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedStationary

/-- The facts on the law with `g = 1` and the mass `lam` that give the stationary equations. -/
structure Converges (ε lam : ℝ) : Prop where
  param : IsFlowParam ε 1 lam
  finite : ∀ᶠ R : ℝ in atTop, cutSusceptibility ε 1 lam R < ⊤
  mass : Tendsto (runningMass ε 1 lam) atTop (𝓝 (fixedMass ε))
  profile : PolyConv atTop (runningProfile ε 1 lam) (fixedProfile ε)
  shape : ∀ n : ℕ, 1 ≤ n → PolyConv atTop (fun R => runningShape ε 1 lam R n) (fixedShape ε n)

/-- Convergence along all sequences. -/
private theorem polyConv_of_seq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : ℝ → Measure E} {ν : Measure E}
    (h : ∀ N : ℕ → ℝ, Tendsto N atTop atTop → ConvergesPolynomially (fun k => μ (N k)) ν) : PolyConv atTop μ ν := fun F hF hg =>
  ⟨(h _ tendsto_natCast_atTop_atTop F hF hg).1, eventually_iff_seq_eventually.2 fun N hN => (h N hN F hF hg).2.1,
    tendsto_of_seq_tendsto fun N hN => (h N hN F hF hg).2.2⟩

/-- **The convergence of the critical law** for small `ε`. -/
theorem exists_converges (h1 : FixedPointUniqueness.partFunctional.Stmt) (h2 : FixedPointUniqueness.partShapes.Stmt) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → Converges ε (criticalMass ε 1) := by
  obtain ⟨Cw, ⟨h1, h2⟩, C, h3⟩ := ((h1.and h2).and criticalMassFlowCritical).exists
  obtain ⟨K, -, ⟨⟨⟨e1, he1, h1⟩, e2, he2, h2⟩, e3, he3, h3⟩, -, -, hR⟩ :=
    (((h1.and h2).and h3).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  have hR0 : 0 < K.Rstar := one_pos.trans_le hR
  refine ⟨min (min e1 e2) (min e3 (1 / 10)), by positivity, fun ε hε hlt => ?_⟩
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ : (ε < e1 ∧ ε < e2) ∧ ε < e3 ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hlt
  obtain ⟨-, hp, hw, -⟩ := h3 ε hε.le l3 1 one_pos
  have hlen : 0 < lateLength K.Rstar ε 1 := mul_pos hR0 (Real.exp_pos _)
  have hseq (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) : IsLateSequence K ε (fun _ => 1) (fun _ => criticalMass ε 1) (fun _ => ⊤) N :=
    { param := fun _ => hp
      weak := fun _ R hR => hw R hR.1
      late := hN.atTop_div_const hlen
      before := tendsto_const_nhds.congr fun k => (ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top).symm }
  exact
    { param := ⟨hε.le, l4.le, hp⟩
      finite := (eventually_ge_atTop K.Rstar).mono fun R hR => (hw R hR).chi_lt_top
      mass := tendsto_of_seq_tendsto fun N hN => (h1 ε hε l1 _ _ _ N (hseq N hN)).2.2.1
      profile := polyConv_of_seq fun N hN => (h2 ε hε l2 _ _ _ N (hseq N hN)).2.1
      shape := fun n hn => polyConv_of_seq fun N hN => (h2 ε hε l2 _ _ _ N (hseq N hN)).2.2 n hn }

end Phi44Eps.Proofs.FixedStationary
