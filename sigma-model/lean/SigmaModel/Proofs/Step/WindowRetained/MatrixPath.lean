module

public import SigmaModel.Proofs.Step.WindowRetained.WalkPathJets
public import SigmaModel.Proofs.Exp.MatrixTerms.Degree

/-! Matrix exponent path bounds with active input and output spins, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical ExpMatrixTerms LiftFlatScore
open scoped Matrix

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem walkSum_add (f g : (R : Finset G') → X.freeIn s R → ℝ)
    (o : G') (P : Finset G') :
    X.walkSum s (fun R x => f R x + g R x) o P =
      X.walkSum s f o P + X.walkSum s g o P := by
  have he (R : Finset G') (x : X.freeIn s R) :
      (if X.T.blockOf X.g X.T' x = o then f R x + g R x else 0) =
       (if X.T.blockOf X.g X.T' x = o then f R x else 0) +
       (if X.T.blockOf X.g X.T' x = o then g R x else 0) := by split <;> simp_all
  unfold StepOn.walkSum
  simp_rw [he, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_add_distrib]

private theorem walkSum_sub (f g : (R : Finset G') → X.freeIn s R → ℝ)
    (o : G') (P : Finset G') :
    X.walkSum s (fun R x => f R x - g R x) o P =
      X.walkSum s f o P - X.walkSum s g o P := by
  have he (R : Finset G') (x : X.freeIn s R) :
      (if X.T.blockOf X.g X.T' x = o then f R x - g R x else 0) =
       (if X.T.blockOf X.g X.T' x = o then f R x else 0) -
       (if X.T.blockOf X.g X.T' x = o then g R x else 0) := by split <;> simp_all
  unfold StepOn.walkSum
  simp_rw [he, Finset.sum_sub_distrib, mul_sub]
  rw [Finset.sum_sub_distrib]

/-- A matrix degree decomposes into three finite localized words. -/
theorem matDegree_words (j : ℕ) (o : G') (P : Finset G') :
    matDegree X s j o P =
      X.walkSum s (wordAt X s (2 * (j + 1)) (traceLinks X s j)
        (traceEndpoints j)) o P +
      (X.walkSum s (wordAt X s (2 * j + 3)
          (tangentLinks X s (X.coord s.V s.q) j) (fun _ _ => -(X.b / 2))) o P -
        X.walkSum s (wordAt X s (2 * j + 3)
          (tangentLinks X s (X.mu s) j) (fun _ _ => -(X.b / 2))) o P) := by
  unfold matDegree
  simp_rw [matAt_words, walkSum_add, walkSum_sub]

omit [AddCommGroup G] in
private theorem traceEndpoints_bound (j : ℕ) (x y : G) :
    |traceEndpoints j x y| ≤ 1 := by
  unfold traceEndpoints
  split
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · norm_num

/-- A common bound for all links controls all three retained words, without any
exponential dependence on the number of blocks of the label. -/
theorem matrix_degree_path_jet (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (V : D → Config G' n) (q : D → Config G n) (x : D)
    (j : ℕ) (o : G') (P : Finset G') (R : ℝ) (hR : 0 ≤ R)
    (hzero : ∀ t a b, X.range < X.T.dist a b →
      (∀ i, traceLinks X ⟨s.B,s.m,V t,q t⟩ j i a b = 0) ∧
      (∀ i, tangentLinks X ⟨s.B,s.m,V t,q t⟩ (X.coord (V t) (q t)) j i a b = 0) ∧
      (∀ i, tangentLinks X ⟨s.B,s.m,V t,q t⟩ (X.mu ⟨s.B,s.m,V t,q t⟩) j i a b = 0))
    (htrace : ∀ a ∈ X.freeIn s P, ∀ b ∈ X.freeIn s P, ∀ i,
      LiftFlatScore.JetAt 8 (fun t => traceLinks X ⟨s.B,s.m,V t,q t⟩ j i a b) x R)
    (htan : ∀ a ∈ X.freeIn s P, ∀ b ∈ X.freeIn s P, ∀ i,
      LiftFlatScore.JetAt 8 (fun t =>
        tangentLinks X ⟨s.B,s.m,V t,q t⟩ (X.coord (V t) (q t)) j i a b) x R ∧
      LiftFlatScore.JetAt 8 (fun t =>
        tangentLinks X ⟨s.B,s.m,V t,q t⟩ (X.mu ⟨s.B,s.m,V t,q t⟩) j i a b) x R) :
    LiftFlatScore.JetAt 8 (fun t => matDegree X ⟨s.B,s.m,V t,q t⟩ j o P) x
      ((max 1 (2 * (j + 1) : ℕ) : ℝ) ^ 8 * R ^ (2 * (j + 1)) *
        walkCount X (2 * (j + 1)) o P +
        2 * |X.b / 2| * (max 1 (2 * j + 3 : ℕ) : ℝ) ^ 8 * R ^ (2 * j + 3) *
          walkCount X (2 * j + 3) o P) := by
  let st : D → StepState n G G' := fun t => ⟨s.B,s.m,V t,q t⟩
  have ht := localized_word_path_jet X s hg hc V q x (2 * (j + 1))
    (fun t => traceLinks X (st t) j) (traceEndpoints j) o P 1 (fun _ => R)
    zero_le_one (traceEndpoints_bound (G := G) j) (fun _ => hR)
    (fun t i a b hab => (hzero t a b hab).1 i)
    (fun v _ i => htrace _ (v i.castSucc).2 _ (v i.succ).2 i)
  have h₁ := localized_word_path_jet X s hg hc V q x (2 * j + 3)
    (fun t => tangentLinks X (st t) (X.coord (V t) (q t)) j)
    (fun _ _ => -(X.b / 2)) o P |X.b / 2| (fun _ => R)
    (abs_nonneg _) (fun _ _ => by simp) (fun _ => hR)
    (fun t i a b hab => (hzero t a b hab).2.1 i)
    (fun v _ i => (htan _ (v i.castSucc).2 _ (v i.succ).2 i).1)
  have h₂ := localized_word_path_jet X s hg hc V q x (2 * j + 3)
    (fun t => tangentLinks X (st t) (X.mu (st t)) j)
    (fun _ _ => -(X.b / 2)) o P |X.b / 2| (fun _ => R)
    (abs_nonneg _) (fun _ _ => by simp) (fun _ => hR)
    (fun t i a b hab => (hzero t a b hab).2.2 i)
    (fun v _ i => (htan _ (v i.castSucc).2 _ (v i.succ).2 i).2)
  simp_rw [matDegree_words]
  apply (ht.add (h₁.sub h₂)).mono
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul,
    Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring_nf
  rfl

end SigmaModel.WindowRetained

