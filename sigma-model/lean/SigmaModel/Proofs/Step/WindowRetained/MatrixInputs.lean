module

public import SigmaModel.Proofs.Step.WindowRetained.LinkPath
public import SigmaModel.Proofs.Step.WindowRetained.MatrixPath

/-! Short-kernel support and link jets for the ordinary matrix exponents,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical ExpMatrixTerms LiftFlatScore
open scoped Matrix

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

/-- Finite-range covariance and precision imply that every matrix link has finite range. -/
theorem retained_links_zero (hA : ∀ a b, X.range < X.T.dist a b → X.prec a b = 0)
    (hC : ∀ a b, X.range < X.T.dist a b → X.covK s.B s.m a b = 0)
    (hSym : ∀ a b, X.T.dist a b = X.T.dist b a) (j : ℕ) (z : G → Amb n)
    (a b : G) (hab : X.range < X.T.dist a b) :
    (∀ i, traceLinks X s j i a b = 0) ∧
      (∀ i, tangentLinks X s z j i a b = 0) := by
  have hN : chordLinks X s a b = 0 := by
    simp [chordLinks, chordMat, precisionLinks, hA a b hab]
  refine ⟨fun i => pairedLinks_zero _ _ _ _ (hC a b hab) hN _ i, ?_⟩
  intro i
  let E := endpointLink (precisionLinks X) (X.parent s.V) z
  have he : E a b = 0 := by simp [E, endpointLink, precisionLinks, hA a b hab]
  have he' : Eᵀ a b = 0 := by
    have hba : X.range < X.T.dist b a := (hSym a b) ▸ hab
    simp [E, endpointLink, precisionLinks, Matrix.transpose_apply, hA b a hba]
  unfold tangentLinks
  refine Fin.cases ?_ ?_ i
  · exact he
  · intro l
    apply finalLinks_zero
    · exact hC a b hab
    · simp [hN]
    · exact he'

variable (V : D → Config G' n) (q : D → Config G n) (x : D) (P : Finset G')
  (K R : ℝ)

local notation "st" => (fun t => StepState.mk s.B s.m (V t) (q t))

/-- Ordinary links are bounded by one common polynomial in the kernel and field budgets. -/
theorem retained_links_path_jet (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hA : ∀ a ∈ X.freeIn s P, ∀ b ∈ X.freeIn s P, |X.prec a b| ≤ K)
    (hC : ∀ a ∈ X.freeIn s P, ∀ b ∈ X.freeIn s P, |X.covK s.B s.m a b| ≤ K)
    (hp : ∀ a ∈ X.freeIn s P, LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) a : Amb n)) x R)
    (z : D → G → Amb n) (hz : ∀ a ∈ X.freeIn s P, LiftFlatScore.JetAt 8 (fun t => z t a) x R)
    (j : ℕ) (a : G) (ha : a ∈ X.freeIn s P) (b : G) (hb : b ∈ X.freeIn s P) :
    let S := (2 ^ 8 * (1 + 2 ^ 16)) * K * R ^ 4;
    (∀ i, LiftFlatScore.JetAt 8 (fun t => traceLinks X (st t) j i a b) x S) ∧
      (∀ i, LiftFlatScore.JetAt 8 (fun t => tangentLinks X (st t) (z t) j i a b) x S) := by
  intro S
  have hC' : LiftFlatScore.JetAt 8 (fun t => covarianceLinks X (st t) a b) x S := by
    apply (LiftFlatScore.JetAt.const 8 (X.covK s.B s.m a b) x).mono
    rw [Real.norm_eq_abs]
    refine (hC a ha b hb).trans ?_
    dsimp [S]
    calc
      K ≤ K * R ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
      _ ≤ _ := by
        rw [mul_assoc (2 ^ 8 * (1 + 2 ^ 16)) K]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hN : LiftFlatScore.JetAt 8 (fun t => chordLinks X (st t) a b) x S := by
    have he : (fun t => chordLinks X (st t) a b) =
        fun t => -(X.prec a b / 2) * ‖(X.parent (V t) a : Amb n) - X.parent (V t) b‖ ^ 2 := by
      funext t
      simp [chordLinks, chordMat, precisionLinks, neg_div]
    rw [he]
    apply (radial_path_jet _ _ _ K hK hR (hA a ha b hb) (hp a ha) (hp b hb)).mono
    dsimp [S]
    gcongr
    norm_num
  have hN' : LiftFlatScore.JetAt 8 (fun t => (-chordLinks X (st t)) a b) x S := by
    simpa only [Matrix.neg_apply, neg_one_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
      using hN.smul (-1)
  have hE : LiftFlatScore.JetAt 8 (fun t => endpointLink (precisionLinks X) (X.parent (V t)) (z
      t) a b)
      x S :=
    endpoint_path_jet _ _ _ _ K hK hR (hA a ha b hb) (hp a ha) (hp b hb) (hz a ha)
  have hE' : LiftFlatScore.JetAt 8 (fun t =>
      (endpointLink (precisionLinks X) (X.parent (V t)) (z t))ᵀ a b) x S :=
    endpoint_path_jet _ _ _ _ K hK hR (hA b hb a ha) (hp b hb) (hp a ha) (hz b hb)
  refine ⟨fun i => paired_path_jet _ _ _ _ hC' hN _ i, ?_⟩
  intro i
  unfold tangentLinks
  refine Fin.cases ?_ ?_ i
  · exact hE
  · intro l
    exact final_path_jet _ _ _ _ _ hC' hN' hE' _ l

end SigmaModel.WindowRetained
