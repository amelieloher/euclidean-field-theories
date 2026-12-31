module

public import SigmaModel.Proofs.Step.RestoreExponent.Counter
public import SigmaModel.Proofs.Step.RestoreExponent.TorusEnergy
public import SigmaModel.Proofs.Step.RestoreExponent.Polynomial
public import SigmaModel.Proofs.Step.RestoreExponent.Support
public import SigmaModel.Proofs.Step.RestoreExponent.Gather
public import SigmaModel.Proofs.Step.FoldSums.Polynomial
public import SigmaModel.Proofs.Step.FoldSums.Energy
public import Mathlib.Tactic.LinearCombination

/-! The finite-period exponent identity from the bulk sums (L2116–L2137). -/

public section

namespace SigmaModel.RestoreExponentProof

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

/-- The data needed for the exact restoration identity at every output. -/
structure ExponentData where
  covariant : (⟨0, R.raw, 0⟩ : BulkPart 𝕜 n).IsCovariant R.sym
  symmetry : R.sym = Finset.univ ∨ R.sym = turnCodes
  rawAnchor : ∀ Y P E, Y ∉ P → R.raw Y P E = 0
  energyAnchor : ∀ Y P E, Y ∉ P → R.energyRaw Y P E = 0
  tests : R.RawTestsSummable
  energySlopes : ∀ Y μ, HasSum (fun p : Key => R.testSlope μ Y (R.energyRaw Y p.1 p.2)) 1
  rows : EnergyRows R
  coefficients : ∃ σ C, CoefBound R.poly σ C
  roots : ∃ (ε : ℕ → EdgeCoef) (c d r : ℝ),
    R.geom = StepGeometry.ofRoots c d r ε ∧ (ε R.lvl).IsTurnInvariant ∧
      (R.sym = Finset.univ → (ε R.lvl).swap = ε R.lvl)

variable {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)

private noncomputable def polyExponent (sym : Finset (Bool × Bool × Bool)) (b : 𝕜)
    (u : ℝ) (a : PolyCoef) (V : Config G n) : 𝕜 :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
    ((∑ o : G, ∑' r : Fin p.2 → Site 0 0 × Site 0 0, a p.1 p.2 r *
      if IsShort u (polyGraphOn sym r (toPlane (T.lift o))) (T.extend V) then
        polyTermOn sym r (toPlane (T.lift o)) (T.extend V) else 0 : ℝ) : 𝕜)

private noncomputable def maskedSum (u : ℝ) (F : TermFamily 𝕜 n G)
    (V : Config G n) : 𝕜 :=
  ∑ Y, ∑ P, ∑ E, T.short u E V * F Y P E V

private theorem poly_total (V : Config G n) {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (hC : CoefBound R.poly σ C) :
    (∑ Y : G, ∑' p : PolyKey, Periods.plane.short R.u p.2 (fun x => V (T.proj x)) *
      R.polyRaw R.strength (T.lift Y) p.1 p.2 (fun x => V (T.proj x))) =
        polyExponent T R.sym R.strength R.u R.poly V := by
  simp_rw [polyRaw_masked_sum R R.strength _ _ hC]
  unfold polyExponent
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum, ← RCLike.ofReal_sum]
  rfl

private theorem counter_fold_total (hR : ExponentData R) (V : Config G n) :
    maskedSum T R.u (T.foldTerms R.counter) V +
      (∑ Y, ∑ P, T.foldChanges R.restChange Y P V) =
      R.scalar * Fintype.card G + R.shift * (T.energy R.geom R.lvl R.u V : 𝕜) +
        polyExponent T R.sym R.strength R.u R.poly V := by
  obtain ⟨σ,C,hC⟩ := hR.coefficients
  obtain ⟨ε,c,d,r,hgeom,hQ,hS⟩ := hR.roots
  let W : Config Lattice n := fun x => V (T.proj x)
  have hE (Y : Lattice) := FoldSums.energyRaw_summable R Y W hR.rows.B
    hR.rows.nonneg hR.rows.rows hR.rows.bound
  have hP (Y : Lattice) := FoldSums.polyRaw_summable R hC R.strength Y W
  have hD (Y : Lattice) := FoldSums.energyChange_summable R Y W hR.rows.B
    hR.rows.nonneg hR.rows.rows hR.rows.bound
  have hsl (Y : Lattice) := FoldSums.slopeRest_summable R Y hR.tests
    (fun μ => (hR.energySlopes Y μ).summable.norm)
  have hfold (Y : G) :
      (∑ P, ∑ E, T.short R.u E V * T.foldTerms R.counter Y P E V) +
        (∑ P, T.foldChanges R.restChange Y P V) =
        R.scalar + R.shift * ((∑' p : Key, Periods.plane.short R.u p.2 W *
          R.energyRaw (T.lift Y) p.1 p.2 W) + ∑' P, R.energyChange (T.lift Y) P W) +
          ∑' p : Key, Periods.plane.short R.u p.2 W *
            R.polyRaw R.strength (T.lift Y) p.1 p.2 W := by
    rw [T.foldTerms_masked_sum _ _ _ _
      (FoldSums.counter_summable R (T.lift Y) W hR.tests (hsl _) (hE _) (hP _)),
      T.foldChanges_sum _ _ _ (FoldSums.restChange_summable R (T.lift Y) W hR.tests
        (hsl _) (hD _))]
    exact counter_rest_sum R (T.lift Y) W hR.covariant hR.symmetry hR.tests
      (hR.energySlopes _) (hE _) (hP _) (hD _)
  unfold maskedSum
  rw [← Finset.sum_add_distrib]
  simp only [hfold]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, energy_total R T V hR.rows hgeom hR.symmetry hQ hS,
    poly_total R T V hC, Finset.card_univ]
  ring

private theorem gathered_masked_sum (F : TermFamily 𝕜 n G) (V : Config G n) :
    maskedSum T R.u (R.smoothOn T F) V -
      (maskedSum T R.u F V - maskedSum T R.u (T.foldTerms R.counter) V) =
        ∑ Y, ∑ P, (F - T.foldTerms R.counter).gatherChange T R.M R.u Y P V := by
  have hf : maskedSum T R.u (F - T.foldTerms R.counter) V =
      maskedSum T R.u F V - maskedSum T R.u (T.foldTerms R.counter) V := by
    simp [maskedSum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← hf, maskedSum, maskedSum, Restoration.smoothOn, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  exact TermFamily.gather_masked_sum T R.M R.u (F - T.foldTerms R.counter) Y V

private theorem masked_sum_identity (hR : ExponentData R) (F : TermFamily 𝕜 n G)
    (V : Config G n) :
    maskedSum T R.u (R.smoothOn T F) V +
      (R.scalar * Fintype.card G + R.shift * (T.energy R.geom R.lvl R.u V : 𝕜) +
        polyExponent T R.sym R.strength R.u R.poly V) =
      maskedSum T R.u F V + ∑ P, R.changeOn T F P V := by
  have h₁ := counter_fold_total R T hR V
  have h₂ := gathered_masked_sum R T F V
  rw [full_change_sum R T F V (fun Y P W h =>
    restChange_off_anchor R Y P W (fun E => hR.rawAnchor Y P E h)
      (fun E => hR.energyAnchor Y P E h) h)]
  rw [Finset.sum_add_distrib]
  linear_combination h₂ - h₁

private theorem strengthForm_exp (S : StepGeometry) (i : ℕ)
    (sym : Finset (Bool × Bool × Bool)) (b : 𝕜) (u : ℝ) (a : PolyCoef)
    (vol : 𝕜) (F : TermFamily 𝕜 n G) (K : WeightFamily 𝕜 n G) (V : Config G n) :
    T.strengthForm S i sym b u a vol F K V =
      NormedSpace.exp (-b * (T.energy S i u V : 𝕜) - polyExponent T sym b u a V +
        vol * Fintype.card G - maskedSum T u F V) * T.coverSum K u V := by
  unfold Periods.strengthForm polyExponent maskedSum
  congr 2
  congr 1
  apply Finset.sum_congr rfl
  intro Y _
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro E _
  by_cases he : T.Short u E V <;> simp [Periods.short, he]

theorem strengthForm_restore (hR : ExponentData R)
    (vol : 𝕜) (F : TermFamily 𝕜 n G) (K : WeightFamily 𝕜 n G) (V : Config G n) :
    T.strengthForm R.geom R.lvl R.sym (R.b : 𝕜) R.u 0 vol F K V =
      T.strengthForm R.geom R.lvl R.sym R.strength R.u R.poly (vol - R.scalar)
        (R.smoothOn T F) K V * NormedSpace.exp (∑ P, R.changeOn T F P V) := by
  rw [strengthForm_exp, strengthForm_exp]
  have hz : polyExponent T R.sym (R.b : 𝕜) R.u 0 V = 0 := by
    simp [polyExponent]
  rw [hz, sub_zero, mul_right_comm _ (T.coverSum K R.u V), ← NormedSpace.exp_add]
  congr 2
  have h := masked_sum_identity R T hR F V
  unfold Restoration.strength at h ⊢
  linear_combination h

end SigmaModel.RestoreExponentProof
