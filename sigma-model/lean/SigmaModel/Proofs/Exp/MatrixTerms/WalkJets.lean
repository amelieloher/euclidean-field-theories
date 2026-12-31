module

public import SigmaModel.Proofs.Exp.MatrixTerms.Localization
public import SigmaModel.Proofs.Exp.MatrixTerms.Jets
public import SigmaModel.Proofs.Exp.MatrixTerms.Counts
import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-!
# Jet budgets for localized matrix words (L1608–L1614)

The product estimate is applied before the absolute sum. A zero geometric link
kills the entire word, leaving the common walk count constructed from the
lattice geometry.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem free_count_le (k : ℕ) (o : G') (P : Finset G') :
    (∑ v : Fin (k + 1) → X.freeIn s P,
      if WalkEligible X o P (fun i => v i) then 1 else 0) ≤ walkCount X k o P := by
  classical
  let e : X.freeIn s P ↪ X.sites P :=
    ⟨fun x => ⟨x, (Finset.mem_inter.mp x.property).2⟩,
      fun x y h => Subtype.ext (congrArg (fun z : X.sites P => (z : G)) h)⟩
  let F : (Fin (k + 1) → X.freeIn s P) ↪ (Fin (k + 1) → X.sites P) :=
    ⟨fun v i => e (v i), fun v w h => funext fun i => e.injective (congrFun h i)⟩
  let g : (Fin (k + 1) → X.sites P) → ℝ := fun v =>
    if WalkEligible X o P (fun i => v i) then 1 else 0
  have hg (v : Fin (k + 1) → X.sites P) : 0 ≤ g v := by
    dsimp [g]
    split <;> norm_num
  calc
    _ = ∑ v ∈ Finset.univ.image F, g v := by
      rw [Finset.sum_image F.injective.injOn]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hg v)

/-- A finite word has its jet bounded by its common walk count times its product of link budgets. -/
theorem localized_word_jet (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (k : ℕ) (K : Config G' n → Fin k → Matrix G G ℝ) (a : G → G → ℝ)
    (o : G') (P : Finset G') (A : ℝ) (B : Fin k → ℝ) (hA : 0 ≤ A)
    (ha : ∀ x y, |a x y| ≤ A) (hB : ∀ i, 0 ≤ B i)
    (hz : ∀ W i x y, X.range < X.T.dist x y → K W i x y = 0)
    (hK : ∀ (v : Fin (k + 1) → X.freeIn s P), WalkEligible X o P (fun i => v i) →
      ∀ i, JetAt 8 X.u' (fun W => K W i (v i.castSucc) (v i.succ)) s.V (B i)) :
    JetAt 8 X.u'
      (fun W => X.walkSum {s with V := W} (wordAt X {s with V := W} k (K W) a) o P)
      s.V (A * jetProductConstant ^ k * (∏ i, B i) * walkCount X k o P) := by
  classical
  let Vtx := Fin (k + 1) → X.freeIn s P
  let f (v : Vtx) (W : Config G' n) :=
    if visitedBlocks X (fun i => v i) = P ∧ X.T.blockOf X.g X.T' (v 0) = o then
      a (v 0) (v (Fin.last k)) * walkWeight (K W) (fun i => v i) else 0
  let c := A * jetProductConstant ^ k * ∏ i, B i
  have hc₀ : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (mul_nonneg hA (pow_nonneg jetProductConstant_pos.le _))
      (Finset.prod_nonneg fun i _ => hB i)
  let b (v : Vtx) := if WalkEligible X o P (fun i => v i) then c else 0
  have hf (v : Vtx) : JetAt 8 X.u' (f v) s.V (b v) := by
    by_cases hv : WalkEligible X o P (fun i => v i)
    · have h := jet_prod Finset.univ (fun i W => K W i (v i.castSucc) (v i.succ)) B
        (fun i _ => hB i) (fun i _ => hK v hv i)
      have hs := SquareNormal.jet_smul h (a (v 0) (v (Fin.last k)))
      have hp : 0 ≤ jetProductConstant ^ k * ∏ i, B i :=
        mul_nonneg (pow_nonneg jetProductConstant_pos.le _) (Finset.prod_nonneg fun i _ => hB i)
      apply SquareNormal.jet_mono
        (B := |a (v 0) (v (Fin.last k))| * (jetProductConstant ^ k * ∏ i, B i))
      · simpa [f, hv.1, hv.2.1, walkWeight, smul_eq_mul] using hs
      · simp only [b, ite_eq_left hv, c, mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha _ _) hp
    · have he : f v = fun _ => 0 := by
        funext W
        unfold f
        split
        · rename_i h
          have hshort : ¬ ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ X.range :=
            fun hshort => hv ⟨h.2, h.1, hshort⟩
          obtain ⟨i, hi⟩ := not_forall.mp hshort
          have hzero := hz W i (v i.castSucc) (v i.succ) (lt_of_not_ge hi)
          unfold walkWeight
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
        · rfl
      rw [he]
      simpa [b, hv] using
        SquareNormal.jet_const (G := G') (r := 8) (u := X.u') (V := s.V) (0 : ℝ)
  have he : (fun W => X.walkSum {s with V := W}
      (wordAt X {s with V := W} k (K W) a) o P) = fun W => ∑ v : Vtx, f v W := by
    funext W
    exact walkSum_word X {s with V := W} hg hc k (K W) a o P
  rw [he]
  apply SquareNormal.jet_mono (SquareNormal.jet_sum Finset.univ f b (fun v _ => hf v))
  calc
    _ = c * ∑ v : Vtx, if WalkEligible X o P (fun i => v i) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : WalkEligible X o P (fun i => v i) <;> simp [b, hv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (free_count_le X s k o P) hc₀

end SigmaModel.ExpMatrixTerms
