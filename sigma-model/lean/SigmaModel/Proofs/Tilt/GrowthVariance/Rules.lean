module

public import SigmaModel.Statements.Tilt.Growth
public import SigmaModel.Proofs.Tilt.GrowthVariance.Test
public import SigmaModel.Proofs.Tilt.MeansStep
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Facts of the rules and the chain used by TiltGrowthVariance, P2:L5508–5511

The equalities and signs that the proof of the variance bound reads off the rules, and the
facts about one step of the chain.
-/

public section

namespace SigmaModel.TiltGrowthVariance

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt MeasureTheory

/-- The signs of the constants of valid rules that the variance bound uses. -/
theorem valid_constants {r : Rules} (hv : r.Valid) :
    r.t.Valid ∧ 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath ∧ 0 < r.M' ∧ 0 < r.p ∧ 0 < r.Cc ∧
      0 < r.ac := by
  have htv : r.t.Valid := hv.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hM', hp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCc,
    hac, -, -, -, -, h, h', h'', -⟩ := hv
  exact ⟨htv, h, h', h'', hM', hp, hCc, hac⟩

/-- Rules over a starred core agree with it in the constants chosen before the period. -/
theorem starred_eq {k core : RuleCore} (h : core.starred = k.starred) {r : Rules}
    (hr : r.toRuleCore = core) :
    r.n = k.n ∧ r.φ = k.φ ∧ r.csp = k.csp ∧ r.α = k.α ∧ r.c = k.c ∧ r.B = k.B ∧
      r.aPred = k.aPred := by
  subst hr
  simp only [RuleCore.starred, Prod.mk.injEq] at h
  obtain ⟨hn, hφ, -, -, hcsp, -, hα, -, -, -, hc, hB, haP⟩ := h
  exact ⟨hn, hφ, hcsp, hα, hc, hB, haP⟩

/-- The conditional input does not depend on the cut-off profiles of the datum. -/
theorem input_of_profiles {g : Grid} {d : ℕ} (W : ConditionalData g d) {φ : ℝ → ℝ} {t : Tests}
    {b : ℝ} {I : Incoming g (d+1)} {S : Config g.Y (d+1) → Config g.X (d+1)}
    {Z : Config g.X (d+1) × Config g.Y (d+1) → ℝ} (hφ : W.φ = φ) (ht : W.tests = t)
    (hb : W.b = b) (hI : W.incoming = I) (hS : W.centres = S) (hZ : W.Z = Z)
    {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (h : W.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2 * t.σ ^ 2) (4 * t.σ ^ 2)) (wallCut : PassProfile 1 2) :
    (⟨φ, t, b, I, S, Z, trunc, radial, penCut, wallCut⟩ : ConditionalData g d).Input
      c B a csp M' p Cc ac Ch ch vh M Ader j := by
  subst hφ ht hb hI hS hZ
  exact h

/-- The precision matrix is symmetric when the incoming matrix is. -/
theorem transpose_precision (g : Grid) (φ : ℝ → ℝ) {K : Matrix g.X g.X ℝ}
    (hK : K.transpose = K) : (g.A φ K).transpose = g.A φ K := by
  rw [Grid.A, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hK]

/-- The compact fine law is carried by the chart. -/
theorem ae_mem_chart_conditionalFine {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n) :
    ∀ᵐ q ∂g.conditionalFine φ t b U S Z V, q ∈ chart t.τ := by
  have h : ∀ᵐ q ∂(productUnif g.X n).restrict (chart t.τ), q ∈ chart t.τ :=
    ae_restrict_mem (CompactLocalCentres.isOpen_chart _).measurableSet
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- On the support of a level every block mean is at least one half. -/
theorem half_le_ambMean_of_mem_support (r : Rules) {s : Schedule} {hs : s.Valid}
    {D : Chain s hs} (hD : r.ChainInput D) (i : Fin s.J) (v : Level s true i.castSucc)
    (hv : v ∈ levelSupport D r.t true i.castSucc) (y : (s.grid hs true i).Y) :
    1 / 2 ≤ ‖ambMean (s.grid hs true i) r.φ y (fun z => (v z : Amb s.n))‖ :=
  StepAsm.half_le_mean r hD i v hv y

end SigmaModel.TiltGrowthVariance
