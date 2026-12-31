module

public import SigmaModel.Proofs.Step.Away.LabelGeometry
public import SigmaModel.Proofs.Exp.MatrixTerms.Localization

/-! Vanishing ordinary matrix exponents on long keys (LowAway, L2010). -/

public section

namespace SigmaModel.Away

open Classical ExpMatrixTerms
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem walk_count_pos {s : StepState n G G'} {k : ℕ} {o : G'} {P : Finset G'}
    (v : Fin (k+1) → X.freeIn s P) (hv : WalkEligible X o P (fun i => v i)) :
    0 < walkCount X k o P := by
  let w (i : Fin (k+1)) : X.sites P := ⟨v i, (Finset.mem_inter.mp (v i).property).2⟩
  unfold walkCount
  apply lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num)
  refine le_trans ?_ (Finset.single_le_sum (f := fun a : Fin (k+1) → X.sites P =>
    if WalkEligible X o P (fun i => a i) then (1 : ℝ) else 0)
    (fun a _ => by split <;> norm_num) (Finset.mem_univ w))
  rw [ite_eq_left (show WalkEligible X o P (fun i => w i) from hv)]

private theorem word_zero (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (k : ℕ) (K : Fin k → Matrix G G ℝ) (a : G → G → ℝ)
    (o : G') (P : Finset G') (hzero : walkCount X k o P = 0)
    (hlink : ∀ i x y, X.range < X.T.dist x y → K i x y = 0) :
    X.walkSum s (wordAt X s k K a) o P = 0 := by
  rw [walkSum_word X s hg hc]
  apply Finset.sum_eq_zero
  intro v _
  split
  next h =>
    have hn : ¬ ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ X.range := by
      intro hv
      have hp := walk_count_pos X v ⟨h.2,h.1,hv⟩
      linarith
    obtain ⟨i,hi⟩ := not_forall.mp hn
    unfold walkWeight
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hlink i _ _ (lt_of_not_ge hi)), mul_zero]
  next => rfl

private theorem trace_link_zero (s : StepState n G G') (j : ℕ)
    (hprec : ∀ x y, X.range < X.T.dist x y → X.prec x y = 0)
    (i : Fin (2*(j+1))) (x y : G) (hxy : X.range < X.T.dist x y) :
    traceLinks X s j i x y = 0 := by
  unfold traceLinks
  apply pairedLinks_zero
  · exact CentreChords.covK_far X s hxy
  · simp [chordLinks, chordMat, precisionLinks, hprec x y hxy]

private theorem tangent_link_zero (s : StepState n G G') (z : G → Amb n) (j : ℕ)
    (hprec : ∀ x y, X.range < X.T.dist x y → X.prec x y = 0)
    (hsym : ∀ x y, X.T.dist x y = X.T.dist y x)
    (i : Fin (2*j+3)) (x y : G) (hxy : X.range < X.T.dist x y) :
    tangentLinks X s z j i x y = 0 := by
  let B := endpointLink (precisionLinks X) (X.parent s.V) z
  have hB (a b : G) (h : X.range < X.T.dist a b) : B a b = 0 := by
    simp [B, endpointLink, precisionLinks, hprec a b h]
  unfold tangentLinks
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hB x y hxy
  · simp only [Fin.cons_succ]
    apply finalLinks_zero
    · exact CentreChords.covK_far X s hxy
    · simp [chordLinks, chordMat, precisionLinks, hprec x y hxy]
    · exact hB y x (by rwa [← hsym x y])

theorem mat_long_zero (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hside : (2000 : ℝ) ≤ X.g.side) (hM : (200 : ℝ) ≤ X.M')
    (hMM : (X.M : ℝ) ≤ 2*X.M') (hprec : ∀ x y, X.range < X.T.dist x y → X.prec x y = 0)
    (hsym : ∀ x y, X.T.dist x y = X.T.dist y x)
    (s : StepState n G G') (j : Fin 3) (hj : j.val < 2) (o : G') (P : Finset G')
    (hlong : longLabel X (.term (.mat j) o P 0)) :
    X.matExp s j o P = 0 := by
  have ht : walkCount X (2*(j.val+1)) o P = 0 := by
    by_contra hn
    exact walk_short X hg hc hside hM hMM (by omega) j 0 hn hlong
  have hn : walkCount X (2*j.val+3) o P = 0 := by
    by_contra hn
    exact walk_short X hg hc hside hM hMM (by omega) j 0 hn hlong
  unfold StepOn.matExp
  have hj' : j ≠ 2 := fun h => by subst j; omega
  simp only [ite_eq_right hj', matAt_words]
  have he :
      X.walkSum s (fun R x =>
        wordAt X s (2*(j.val+1)) (traceLinks X s j) (traceEndpoints j) R x +
        (wordAt X s (2*j.val+3) (tangentLinks X s (X.coord s.V s.q) j)
          (fun _ _ => -(X.b/2)) R x -
         wordAt X s (2*j.val+3) (tangentLinks X s (X.mu s) j)
          (fun _ _ => -(X.b/2)) R x)) o P =
      X.walkSum s (wordAt X s (2*(j.val+1)) (traceLinks X s j)
        (traceEndpoints j)) o P +
      (X.walkSum s (wordAt X s (2*j.val+3) (tangentLinks X s (X.coord s.V s.q) j)
        (fun _ _ => -(X.b/2))) o P -
       X.walkSum s (wordAt X s (2*j.val+3) (tangentLinks X s (X.mu s) j)
        (fun _ _ => -(X.b/2))) o P) := by
    unfold StepOn.walkSum
    have h (R : Finset G') (x : X.freeIn s R) (a b c : ℝ) :
        (if X.T.blockOf X.g X.T' x = o then a + (b-c) else 0) =
          (if X.T.blockOf X.g X.T' x = o then a else 0) +
          ((if X.T.blockOf X.g X.T' x = o then b else 0) -
           (if X.T.blockOf X.g X.T' x = o then c else 0)) := by
      split_ifs <;> ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [he, word_zero X hg hc s _ _ _ o P ht (trace_link_zero X s j hprec),
    word_zero X hg hc s _ _ _ o P hn (tangent_link_zero X s _ j hprec hsym),
    word_zero X hg hc s _ _ _ o P hn (tangent_link_zero X s _ j hprec hsym)]
  ring

end SigmaModel.Away
