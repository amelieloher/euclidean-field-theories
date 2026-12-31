module

public import SigmaModel.Statements.FieldLimit.Drift
public import SigmaModel.Statements.FieldLimit.LiftLocal
public import SigmaModel.Statements.FieldLimit.Scale

/-! # p.field.drift (L7971–L7975, L7978–L8083) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace SigmaModel

/-- p.field.drift (L7971–L7975, L8036–L8082), the conditional bound on the
comparison period. Use `FieldLiftLocal.Stmt`, `FieldScoreTransport.Stmt` and
`FieldScorePairing.Stmt` for the weighted score, and `FieldKineticScore.Stmt`,
`FieldKineticWeight.Stmt`, `FieldObservedAverage.Stmt` and
`FieldObservedSymmetry.Stmt` for its comparison with the tested Laplacian.
`LiftProductError.Stmt` sets the action accuracy and auxiliary moment.
`PointDual.Stmt` gives the measurable norm. The generator source is smooth
in finitely many spins with localized, integrable profile weights. -/
def FieldDyadicDrift.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P Dlog M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (d : ℕ → ℕ) (c₁ C₁ : ℝ), 0 < c₁ → c₁ ≤ C₁ →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ) (ζ h : E2 → ℝ),
      IsMobMollifier ρ → IsFieldCutoff ζ → IsAnchorWeight h →
    ∀ p : ℝ, 2 < p → ∃ (Mscore : ℝ) (q : ℝ≥0) (Jmin : ℕ), 0 < Mscore ∧ 1 ≤ q ∧
    ∀ Jorder ≥ Jmin, ∀ (Cjet : ℕ → ℝ) (Cs : ℝ), 0 < Cs →
    ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β r B : ℝ) (b S : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J : ℕ) (T : ℕ → ℕ) [∀ j, NeZero (T j)],
    let s : StepScales n := ⟨L, H, P, Dlog, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b S Y κ Cf O ε →
    IsRemaining n β r B → B₀ ≤ B →
    let k := fieldLevel L r B
    let m := fieldSide L r B
    let X := rectChain T T
    LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b S Y T T J k →
    ∀ D : ℕ → LiftStepData n L,
      LiftProductFamily D K φ Ag F σ A d c₁ C₁ Jorder k Cjet b κ Cf →
      (∀ i < k, SpinScoreLe K X β b i (D i).localAction q (Cs * (b i) ^ (-Mscore))) →
    ∀ (o : Lattice) (a : Site (T 0) (T 0)) (j : ℕ), B₀ ≤ S j →
      LocMarginAt L s.N k j (T 0) (T 0) (S k) Pper →
    let pad : ℕ := L ^ k * (20 + ⌈C * Real.log (2 + S k) ^ 18⌉₊)
    (∀ z : Lattice, Bg.latticeRadius z ≤ 4 * m ^ 2 →
      square (fieldCorner (T 0) (T 0) (L ^ k) (o + z)) (L ^ k) ⊆
        square (a + ((pad : ZMod (T 0)), (pad : ZMod (T 0)))) (L ^ j - 2 * pad)) →
    ∀ (V : (Site (T 0) (T 0) → Amb n) → ℝ), ContDiff ℝ ∞ V →
      (∀ q, V (ambient q) = torusEnergy β q) →
    ∀ f : E2 → ℝ, ContDiff ℝ 4 f → fieldJet 4 f < (⊤ : ℝ≥0∞) →
      let Q := square a (L ^ j)
      let shift := fieldCorner (T 0) (T 0) (L ^ k) o
      let Y := fun f q =>
        fieldSmoothAmbient (n := n) (L := L) ρ c S k m ζ h f (fun x => q (shift + x))
      let U := fieldDriftSource β r V Y f
      eLpNorm (pointDual β r Q U) (ENNReal.ofReal p) (torusLaw β (T 0) (T 0) n) ≤
        ENNReal.ofReal (C / m) * fieldJet 4 f

/-- p.field.drift (L7906–L7911, L8077–L8082), realize the same
conditional norm as a Borel test on a planar square containing the box and
its exterior neighbours. Choose the regular comparison by
`RegularSetupExists.Stmt`, `FieldPatch.Stmt`, `LocPrefixExtension.Stmt` and
`LiftFamilyExists.Stmt`. Apply `FieldDyadicDrift.Stmt` at moment eight.
`PointDualLocality.Stmt` and `PointDualTransport.Stmt` give the common test.
The smooth cylinder source is bounded on the spins and its generator
representative follows by integration by parts. -/
def FieldDriftPatch.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ a : ℝ, 0 < a → ∃ β₀ c₀ : ℝ, 0 < β₀ ∧ 0 < c₀ ∧
    ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ) (ζ h : E2 → ℝ),
      IsMobMollifier ρ → IsFieldCutoff ζ → IsAnchorWeight h →
    ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (S : ℕ → ℝ), (∀ i ≤ fieldLevel L r B, IsRemaining n β ((L : ℝ) ^ i) (S i)) →
    let k := fieldLevel L r B
    let m := fieldSide L r B
    let T := pointTime β r
    let μ := torusLaw β R R n
    let Y := fieldSmooth (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    ∀ f : E2 → ℝ, ContDiff ℝ 4 f → fieldJet 4 f < (⊤ : ℝ≥0∞) →
      ∃ (y g d : Fin n → FunL2 μ) (Q : Finset (Site R R))
        (U : Config (Site R R) n → EuclideanSpace ℂ (Fin n)),
        (∀ i, (y i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => (Y f q i : ℂ)) ∧
        (∀ i, Bg.Spectrum.IsGenerator (gradGraph μ) (y i) (g i)) ∧
        (∀ i, (d i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => (Y (fieldLap f) q i : ℂ)) ∧
        Measurable U ∧ MemLp U 2 μ ∧
        (∀ i, (T • g i - d i : FunL2 μ) =ᵐ[μ] fun q => U q i) ∧
        Measurable (pointDual β r Q U) ∧
        ∃ (P : ℕ) (_hP : NeZero P), 3 ≤ P ∧ IsDyadic P ∧
          (R : ℝ) / Real.sqrt 2 ≤ P ∧ (P : ℝ) ≤ Real.sqrt 2 * R ∧
        ∃ (o : Site 0 0) (s : ℕ) (F : Config (square o s) n → ℝ),
          4 * s ≤ R ∧ Measurable F ∧
          (∀ q, ‖pointDual β r Q U q‖ₑ = ‖massRead Subtype.val F q‖ₑ) ∧
          eLpNorm (massRead (t := P) (w := P) Subtype.val F) 8 (torusLaw β P P n) ≤
            ENNReal.ofReal (C / m) * fieldJet 4 f

/-- p.field.drift (L7971–L7975, L8082–L8083). Transfer the common conditional test
from moment eight to two and apply the global dual comparison. -/
theorem fieldDrift_of_patch (patch : FieldDriftPatch.Stmt) (transfer : FieldTransfer.Stmt)
    (global : FieldDriftGlobal.Stmt) : FieldDrift.Stmt := by
  intro n hn
  obtain ⟨L₀, hL₀, patch⟩ := patch n hn
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL hdy a ha
  obtain ⟨β₁, c₀, hβ₁, hc₀, patch⟩ := patch L hL hdy a ha
  obtain ⟨β₂, D, hβ₂, hD, transfer⟩ := transfer n hn a ha
  refine ⟨max β₁ β₂, c₀, hβ₁.trans_le (le_max_left _ _), hc₀, ?_⟩
  intro c hc ρ ζ h hρ hζ hh
  obtain ⟨C, M, hC, hM, patch⟩ := patch c hc ρ ζ h hρ hζ hh
  refine ⟨D * C, M, mul_pos hD hC, hM, ?_⟩
  intro β R _ r B hr S hS k m T μ Y P hP f hf hjet
  have h₁ := (le_max_left β₁ β₂).trans hr.1
  have h₂ := (le_max_right β₁ β₂).trans hr.1
  have hr' : IsFieldRange n a β₁ M β R r B := ⟨h₁, hr.2⟩
  obtain ⟨y, g, d, Q, U, hy, hg, hd, hUm, hU₂, hU, hDual,
    R', hR'inst, hR', hdy', hlo, hhi, o, s, F, hsize, hF, hnorm, hbound⟩ :=
    patch β R r B hr' S hS f hf hjet
  let _ : NeZero R' := hR'inst
  refine ⟨y, g, d, hy, hg, hd, ?_⟩
  have hlocal := global n R hn hr.2.1 β r (hβ₂.trans_le h₂)
    (zero_lt_one.trans_le (hM.trans hr.2.2.2.1)) Q U hUm hU₂ P hP
    (fun i => T • g i - d i) hU
  have hchange := transfer β h₂ R R' hr.2.1 hR' hr.2.2.1 hdy' hlo hhi o s hsize F 2 hF
    (by norm_num)
  have heq : eLpNorm (pointDual β r Q U) 2 μ =
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) 2 μ :=
    eLpNorm_congr_enorm_ae hDual.aestronglyMeasurable
      (measurable_massRead Subtype.val hF).aestronglyMeasurable
      (Filter.Eventually.of_forall hnorm)
  rw [heq] at hlocal
  have hchange' : eLpNorm (massRead (t := R) (w := R) Subtype.val F) 2 μ ≤
      ENNReal.ofReal D *
        eLpNorm (massRead (t := R') (w := R') Subtype.val F) 8 (torusLaw β R' R' n) := by
    simpa only [show (4 * (2 : ℝ)) = 8 by norm_num, ENNReal.ofReal_ofNat] using hchange
  have hprod : ENNReal.ofReal D *
      eLpNorm (massRead (t := R') (w := R') Subtype.val F) 8 (torusLaw β R' R' n) ≤
        ENNReal.ofReal D * (ENNReal.ofReal (C / m) * fieldJet 4 f) := by
    gcongr
  refine hlocal.trans (hchange'.trans (hprod.trans_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le, mul_div_assoc]

end SigmaModel
