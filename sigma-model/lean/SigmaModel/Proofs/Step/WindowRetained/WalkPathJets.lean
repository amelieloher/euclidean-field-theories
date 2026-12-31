module

public import SigmaModel.Proofs.Exp.MatrixTerms.WalkJets
public import SigmaModel.Proofs.Tools.Jet.Products

/-! Ordinary parameter jets of localized matrix walks, L2028–L2034.
The proof adapts Exp/MatrixTerms/WalkJets.lean of this project to paths on which both
the input and output spins vary. -/

public section

namespace SigmaModel.WindowRetained

open Classical ExpMatrixTerms LiftFlatScore
open scoped Matrix

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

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

/-- A fixed number of matrix links has a derivative majorant proportional to its common
geometric walk count. Both spin fields can vary in the parameter. -/
theorem localized_word_path_jet (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (V : D → Config G' n) (q : D → Config G n) (x : D)
    (k : ℕ) (K : D → Fin k → Matrix G G ℝ) (a : G → G → ℝ)
    (o : G') (P : Finset G') (A : ℝ) (B : Fin k → ℝ) (hA : 0 ≤ A)
    (ha : ∀ x y, |a x y| ≤ A) (hB : ∀ i, 0 ≤ B i)
    (hz : ∀ t i x y, X.range < X.T.dist x y → K t i x y = 0)
    (hK : ∀ (v : Fin (k + 1) → X.freeIn s P), WalkEligible X o P (fun i => v i) →
      ∀ i, LiftFlatScore.JetAt 8 (fun t => K t i (v i.castSucc) (v i.succ)) x (B i)) :
    LiftFlatScore.JetAt 8
      (fun t => X.walkSum ⟨s.B, s.m, V t, q t⟩
        (wordAt X ⟨s.B, s.m, V t, q t⟩ k (K t) a) o P)
      x (A * (max 1 (k : ℝ)) ^ 8 * (∏ i, B i) * walkCount X k o P) := by
  classical
  let Vtx := Fin (k + 1) → X.freeIn s P
  let f (v : Vtx) (t : D) :=
    if visitedBlocks X (fun i => v i) = P ∧ X.T.blockOf X.g X.T' (v 0) = o then
      a (v 0) (v (Fin.last k)) * walkWeight (K t) (fun i => v i) else 0
  let c := A * (max 1 (k : ℝ)) ^ 8 * ∏ i, B i
  have hc₀ : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (mul_nonneg hA (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
      (Finset.prod_nonneg fun i _ => hB i)
  let b (v : Vtx) := if WalkEligible X o P (fun i => v i) then c else 0
  have hf (v : Vtx) : LiftFlatScore.JetAt 8 (f v) x (b v) := by
    by_cases hv : WalkEligible X o P (fun i => v i)
    · have h := Tools.jetAt_finset_prod (Finset.univ : Finset (Fin k))
        (fun i _ => hK v hv i)
      have hs := h.smul (a (v 0) (v (Fin.last k)))
      have hs' : LiftFlatScore.JetAt 8 (f v) x
          (|a (v 0) (v (Fin.last k))| * ((max 1 (k : ℝ)) ^ 8 * ∏ i, B i)) := by
        simpa only [f, hv.1, hv.2.1, and_self, ite_true, walkWeight, Finset.card_univ,
          Fintype.card_fin, Real.norm_eq_abs, smul_eq_mul] using hs
      apply hs'.mono
      simp only [b, ite_eq_left hv, c, mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha _ _)
        (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
          (Finset.prod_nonneg fun i _ => hB i))
    · have he : f v = fun _ => 0 := by
        funext t
        unfold f
        split
        · rename_i h
          have hshort : ¬ ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ X.range :=
            fun hshort => hv ⟨h.2, h.1, hshort⟩
          obtain ⟨i, hi⟩ := not_forall.mp hshort
          have hzero := hz t i (v i.castSucc) (v i.succ) (lt_of_not_ge hi)
          unfold walkWeight
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
        · rfl
      rw [he]
      simpa [b, hv] using (LiftFlatScore.JetAt.const 8 (0 : ℝ) x)
  have he : (fun t => X.walkSum ⟨s.B, s.m, V t, q t⟩
      (wordAt X ⟨s.B, s.m, V t, q t⟩ k (K t) a) o P) = fun t => ∑ v : Vtx, f v t := by
    funext t
    exact walkSum_word X ⟨s.B, s.m, V t, q t⟩ hg hc k (K t) a o P
  rw [he]
  apply LiftFlatScore.JetAt.mono (LiftFlatScore.JetAt.sum Finset.univ (fun v _ => hf v))
  calc
    _ = c * ∑ v : Vtx, if WalkEligible X o P (fun i => v i) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : WalkEligible X o P (fun i => v i) <;> simp [b, hv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (free_count_le X s k o P) hc₀

end SigmaModel.WindowRetained
