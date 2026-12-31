module

public import SigmaModel.Proofs.Exp.FarPrediction.SmoothPrediction
public import SigmaModel.Proofs.Exp.FarPrediction.SeriesJets

/-! Testing the full predictor along polynomial rotation fields (L1395–L1402). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (o : G') (x : G)

theorem polynomial_jets {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (hx : x ∈ X.free s.B s.m)
    (hsmall : ‖X.mu s x‖ < 1) (hu : 0 ≤ X.u')
    (hmom : ∀ d : ℕ, Summable fun Y =>
      |X.ker.pred x Y| * (1 + (X.T'.graphDist Y o : ℝ)) ^ d)
    {B : ℝ} (hquant : ∀ m ≤ 8, ∀ A : Fin m → G' → Skew n,
      (∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 * ‖v‖) →
      PointJets 8 0 B (fun z => (X.predicted {s with V := rotateSpins A z s.V} x : Amb n) -
        ∑' Y, X.ker.pred x Y • (rotateSpins A z s.V Y : Amb n))) :
    PolynomialJetAt X.T' o 8 X.u'
      (fun V => (X.predicted {s with V := V} x : Amb n) -
        ∑' Y, X.ker.pred x Y • (V Y : Amb n)) s.V B := by
  classical
  have hanch (m : ℕ) (hm : m ≤ 8) (A : Fin m → G' → Skew n)
      (hA : ∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 * ‖v‖) :
      ‖iteratedFDeriv ℝ m (fun z => (X.predicted {s with V := rotateSpins A z s.V} x : Amb n) -
        ∑' Y, X.ker.pred x Y • (rotateSpins A z s.V Y : Amb n)) 0
          (fun j => Pi.single j 1)‖ ≤ B := by
    have h := hquant m hm A hA
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
    exact h.bound m hm
  refine ⟨?_, ?_, hanch⟩
  · intro m A hA
    obtain ⟨C, d, hA⟩ := hA
    let w (Y : G') := max 1 C * (1 + (X.T'.graphDist Y o : ℝ)) ^ d
    have hw (Y : G') : 0 ≤ w Y := by dsimp [w]; positivity
    have hsum (k : ℕ) : Summable fun Y => |X.ker.pred x Y| * w Y ^ k := by
      have h := (hmom (d*k)).mul_left ((max 1 C)^k)
      convert h using 1
      ext Y
      dsimp [w]
      rw [mul_pow, ← pow_mul]
      ring
    have hgen (Y : G') (j : Fin m) (v : Amb n) :
        ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w Y * ‖v‖ :=
      (hA j Y v).trans (by
        dsimp [w]
        gcongr
        exact le_max_right _ _)
    exact (predicted_smooth X s hg hc hx hsmall A).sub
      (predictor_smooth (r := 8) hw hsum A s.V hgen).contDiffAt
  · intro m hm A hA
    apply hanch m hm A
    intro j Y v
    refine (hA j Y v).trans ?_
    have hp : 1 ≤ (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (X.T'.graphDist Y o)])
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hu hp) (norm_nonneg _)

end SigmaModel.FarPrediction
