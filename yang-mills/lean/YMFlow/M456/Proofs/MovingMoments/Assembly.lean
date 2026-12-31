module

public import YMFlow.M456.Proofs.MovingMoments.AtLevel
public import YMFlow.M456.Proofs.MovingMoments.Lin
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.SUChart.SUChart01

/-!
# l.movingmoments: the assembly (13:254-298)

The statement from its inputs and three facts which are proved elsewhere
(not yet in the library): `SmoothFact` (`H_m` is smooth, CubeProblem `isSmooth_energyAt`), `Step1Fact`
(Step 1, 13:257: p.local with `q = 1` for `ρ(U(p))` and M1 `formGauss_two`, `isCk_wil`), `WickFact` (Wick's
formula for the coordinates of a Gaussian field, GaussianEnergy `coord_mul4_field`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456

variable {N : ℕ} {ε : ℝ}

/-- `H_m` is smooth at every defined level. -/
def SmoothFact (K : Construction N ε) : Prop :=
  ∀ (Fl : Flow K) (m : ℕ) (hm : Fl.Def m), HS.IsSmooth (Fl.energyAt m hm)

/-- **Step 1** (13:257): `E_m[(Z_p·ξ)²] ≤ ⟨f_{p,ξ}, C_m f_{p,ξ}⟩ + V₁/α` at the levels of c.exit, when the
covariance matrices of `C_m` are positive semidefinite (as for the Gaussian field of the statement). -/
def Step1Fact (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → ∀ Cx : ℝ, 0 < Cx → ∃ V₁ : ℝ, 0 ≤ V₁ ∧ ∀ βss : ℝ,
    ExitLevels K θ Cx βss fun Fl m hm => 1 ≤ Fl.βs m →
      (∀ (l : ℕ) (es : Fin l → Link ℤ), (covMat (N := N) (Cm K.params m) es).PosSemidef) →
      ∀ (z : Pt (Torus (Fl.side m))) (r : ℕ), 1 ≤ r → 4 * r < ((Fl.side m : ℕ+) : ℕ) →
        ∀ q : Plaq ℤ, PlaqWithin (InCube 0 r) q → ∀ a : LieIdx N,
          ∫ U, Zq (Fl.βs m) z r q a U ^ 2 ∂(Fl.law m hm) ≤
            lieInner (testField q (lieBasis N a)) ((Cm K.params m).act (testField q (lieBasis N a))) +
              V₁ * (Fl.βs m)⁻¹

/-- Wick's formula for the coordinates of every centred Gaussian field. -/
def WickFact (N : ℕ) : Prop :=
  ∀ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (A : Ω₀ → Field ℤ (Lie N))
    (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ), IsProbabilityMeasure P →
    IsCentredGaussianField P A Γ → Wick4 P A Γ

/-- The facts of a level as `LevelHyp`. -/
theorem levelHyp_of {K : Construction N ε} {Fl : Flow K} {m : ℕ} (hm : Fl.Def m) (hN : 0 < N)
    (hT : Sixth.TreeClaims N) {C₆ : ℝ} (hC₆ : 0 < C₆) (hB : Sixth.Bounds Fl m hm C₆) {Cr : ℝ} (hCr : 0 < Cr)
    (hRC : ∀ (z : Pt (Torus (Fl.side m))) (r : ℕ), 1 ≤ r → 20 * r < ((Fl.side m : ℕ+) : ℕ) →
        (∀ e : Link ℤ, InBox r e →
          LpLe (Fl.law m hm) 3
            (fun U => ‖rootedLink (Fl.βs m) z r U (linkAt z e) -
              ((rootDecomp z e.1 e.2).map fun s => (s.2 : ℝ) • rootedPlaq (Fl.βs m) z r U s.1).sum‖)
            (Cr * (r : ℝ) ^ 2 * Fl.βs m ^ (-(1 / 2 : ℝ)))) ∧
        (∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox r e' → PlaqWithin (InCube 0 r) q →
          LpLe (Fl.law m hm) 3
            (fun U => ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U) (linkAt z e') -
              curlTest q e' • lieBasis N a‖)
            (Cr * (1 + r) * Fl.βs m ^ (-(1 / 2 : ℝ)))) ∧
        ∀ e e' : Link ℤ, InBox r e → InBox r e' →
          LpLe (Fl.law m hm) 2
            (fun U => matOpNorm (blockOf ((Fl.βs m)⁻¹ • formMat (Fl.cgm m hm (rootedField z r U)))
                (linkAt z e) (linkAt z e') - Kseq K.params m e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)))
            (Cr * (1 + r) * Fl.βs m ^ (-(1 / 2 : ℝ))))
    {V₁ : ℝ} (hS1 : ∀ (z : Pt (Torus (Fl.side m))) (r : ℕ), 1 ≤ r → 4 * r < ((Fl.side m : ℕ+) : ℕ) →
        ∀ q : Plaq ℤ, PlaqWithin (InCube 0 r) q → ∀ a : LieIdx N,
          ∫ U, Zq (Fl.βs m) z r q a U ^ 2 ∂(Fl.law m hm) ≤
            lieInner (testField q (lieBasis N a)) ((Cm K.params m).act (testField q (lieBasis N a))) +
              V₁ * (Fl.βs m)⁻¹)
    (hα : 1 ≤ Fl.βs m) (hSm : HS.IsSmooth (Fl.energyAt m hm)) (hG : GaugeInv (Fl.energyAt m hm))
    (hCo : ∀ V B, Fl.cgm m hm V B = vHess (Fl.energyAt m hm) V B) :
    LevelHyp (Fl.law m hm) (Fl.energyAt m hm) (Fl.cgm m hm) (Fl.βs m) (Cm K.params m) (Kseq K.params m)
      C₆ Cr V₁ where
  hN := hN
  hprob := YMFlow.Lib.Misc.isProbabilityMeasure_law Fl m hm
  hH := hSm
  hG := hG
  hμ := (YMFlow.Lib.Misc.isEnergy_energyAt Fl m hm).2
  hM := hCo
  hT := hT
  hα := hα
  hB := hC₆.le
  hCr := hCr.le
  hZ := fun z r hr hL q hq => (hB.2 z r hr hL).2 q hq
  hDd := fun z r hr hL e' q a he hq => (hRC z r hr hL).2.1 e' q a he hq
  hDb := fun z r hr hL e e' he he' => (hRC z r hr hL).2.2 e e' he he'
  hZe := fun z r hr hL e he => ((hB.2 z r hr hL).1 e he).2
  hrc := fun z r hr hL e he => (hRC z r hr hL).1 e he
  hvar := hS1

theorem kappa_pos (hN : 0 < N) : 0 < kappa N := by
  unfold kappa
  have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

/-- (e.side) (13:262): `L/ℓ_m > 80 s` when `α = β_m` is large. -/
theorem floor_lt_side {K : Construction N ε} (hSide : Side.Stmt N ε K) (hN : 0 < N) {Fl : Flow K} {m : ℕ}
    (hm : Fl.Def m) (h1 : 1 ≤ Fl.βs m) (ha : 4 * |K.βstar + kappa N * Real.log K.b| ≤ Fl.βs m)
    (hk : 2560 * kappa N ^ 2 < Fl.βs m) : 80 * ⌊Fl.βs m ^ theta0⌋₊ < ((Fl.side m : ℕ+) : ℕ) := by
  obtain ⟨-, h2, h3⟩ := hSide Fl m hm
  have hL : Real.exp ((Fl.βs m / 2 - (K.βstar + kappa N * Real.log K.b)) / kappa N) ≤
      (((Fl.side m : ℕ+) : ℕ) : ℝ) := by
    rw [sub_add_eq_sub_sub]
    exact h3.trans h2
  have h80 := side_large (kappa_pos hN) h1 ha hk hL
  have hs := floor_le_rpow h1
  have hθ := rpow_theta0_le h1
  have : ((80 * ⌊Fl.βs m ^ theta0⌋₊ : ℕ) : ℝ) < (((Fl.side m : ℕ+) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

theorem lieIdx_isEmpty (hN : N = 0) : IsEmpty (LieIdx N) := by
  subst hN
  rw [LieIdx, YMFlow.Lib.SUChart.finrank_lie]
  exact Fin.isEmpty'

end YMFlow.M456.Proofs.MovingMoments
