module

public import SigmaModel.Statements.Bg.Lp.TwistedMoments
import Mathlib.Tactic.Ring

/-!
# Twisted moments

`TwistedMoments.proof` formalizes the normalization in L4111–L4117 and
the expansion in L4129–L4132. The normalization argument follows the sigma-model
survey.
-/

public section

namespace SigmaModel.Bg.TwistedMoments

private theorem normalization : Normalization := by
  intro A B _ _ _ _ X Y Z E h1 h p
  have intertwine : ∀ k, E ((fun g => X g - Z * g)^[k] 1) = (fun f => Y f)^[k] 1 := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]
  rw [intertwine, Function.iterate_succ_apply, show Y 1 = 0 from Y.map_one_eq_zero]
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply, map_zero]
    exact ih


/-- Increment one derivative order for each summand in the Leibniz rule. -/
private def incrementOrders : List ℕ → List (List ℕ)
  | [] => []
  | h :: hs => ((h + 1) :: hs) :: (incrementOrders hs).map (h :: ·)

private def weight (orders : List ℕ) : ℕ := (orders.map (· + 1)).sum

private theorem incrementOrders_weight {orders raised : List ℕ}
    (hm : raised ∈ incrementOrders orders) :
    weight raised = weight orders + 1 ∧ ∃ h ∈ raised, 0 < h := by
  induction orders generalizing raised with
  | nil => simp [incrementOrders] at hm
  | cons h hs ih =>
    simp only [incrementOrders, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨rs, hrs, rfl⟩
    · constructor
      · simp only [weight, List.map_cons, List.sum_cons]
        omega
      · exact ⟨h + 1, List.mem_cons_self, Nat.succ_pos _⟩
    · obtain ⟨hw, k, hk, hkpos⟩ := ih hrs
      refine ⟨?_, k, List.mem_cons_of_mem _ hk, hkpos⟩
      simpa [weight, Nat.add_assoc] using congrArg ((h + 1) + ·) hw

private def evalFactors {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (orders : List ℕ) : A :=
  (orders.map fun h => ((fun g => X g)^[h]) Z).prod

private theorem eval_incrementOrders {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (orders : List ℕ) :
    ((incrementOrders orders).map (evalFactors X Z)).sum = X (evalFactors X Z orders) := by
  induction orders with
  | nil => simp [incrementOrders, evalFactors, X.map_one_eq_zero]
  | cons h hs ih =>
    simp only [incrementOrders, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    change evalFactors X Z ((h + 1) :: hs) +
      ((incrementOrders hs).map fun rs => ((fun g => X g)^[h]) Z * evalFactors X Z rs).sum =
      X (((fun g => X g)^[h]) Z * evalFactors X Z hs)
    rw [List.sum_map_mul_left, ih, X.leibniz]
    change ((fun g => X g)^[h + 1]) Z * evalFactors X Z hs +
      ((fun g => X g)^[h]) Z * X (evalFactors X Z hs) = _
    rw [Function.iterate_succ_apply', smul_eq_mul, smul_eq_mul]
    ring

private abbrev Term := ℤ × List ℕ

private def differentiateTerm (term : Term) : List Term :=
  (incrementOrders term.2).map (term.1, ·)

private def multiplyByScore (term : Term) : Term := (-term.1, 0 :: term.2)

private def leadingTerm (p : ℕ) : Term := ((-1) ^ p, List.replicate p 0)

private def evalTerm {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (term : Term) : A :=
  (term.1 : A) * evalFactors X Z term.2

private def evalTerms {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (terms : List Term) : A :=
  (terms.map (evalTerm X Z)).sum

private theorem eval_differentiateTerm {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (term : Term) :
    evalTerms X Z (differentiateTerm term) = X (evalTerm X Z term) := by
  simp only [evalTerms, differentiateTerm, List.map_map, Function.comp_def, evalTerm,
    List.sum_map_mul_left, eval_incrementOrders, X.leibniz, X.map_intCast, smul_eq_mul,
    mul_zero, add_zero]

private theorem eval_differentiateTerms {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (terms : List Term) :
    evalTerms X Z (terms.flatMap differentiateTerm) = X (evalTerms X Z terms) := by
  induction terms with
  | nil => simp [evalTerms]
  | cons t ts ih =>
    rw [List.flatMap_cons]
    change evalTerms X Z (differentiateTerm t ++ ts.flatMap differentiateTerm) =
      X (evalTerm X Z t + evalTerms X Z ts)
    simp only [evalTerms, List.map_append, List.sum_append]
    change evalTerms X Z (differentiateTerm t) + evalTerms X Z (ts.flatMap differentiateTerm) =
      X (evalTerm X Z t + evalTerms X Z ts)
    rw [eval_differentiateTerm, ih, map_add]

private theorem eval_multiplyByScore {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (terms : List Term) :
    evalTerms X Z (terms.map multiplyByScore) = -Z * evalTerms X Z terms := by
  unfold evalTerms
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply congrArg (fun f => terms.map f)
  funext term
  change ((-term.1 : ℤ) : A) * (Z * evalFactors X Z term.2) =
    -Z * ((term.1 : A) * evalFactors X Z term.2)
  rw [Int.cast_neg]
  ring

private theorem eval_leadingTerm {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (p : ℕ) :
    evalTerm X Z (leadingTerm p) = (-Z) ^ p := by
  simp [evalTerm, evalFactors, leadingTerm, ← mul_pow]

private def nextCorrections (p : ℕ) (terms : List Term) : List Term :=
  differentiateTerm (leadingTerm p) ++
    (terms.flatMap differentiateTerm ++ terms.map multiplyByScore)

private theorem eval_nextCorrections {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (Z : A) (p : ℕ) (terms : List Term) :
    evalTerms X Z (nextCorrections p terms) =
      X ((-Z) ^ p) + (X (evalTerms X Z terms) + -Z * evalTerms X Z terms) := by
  have append (ts us : List Term) :
      evalTerms X Z (ts ++ us) = evalTerms X Z ts + evalTerms X Z us := by
    simp only [evalTerms, List.map_append, List.sum_append]
  simp only [nextCorrections, append, eval_differentiateTerm, eval_differentiateTerms,
    eval_multiplyByScore, eval_leadingTerm]

private theorem differentiateTerm_weight {term raised : Term}
    (hr : raised ∈ differentiateTerm term) :
    weight raised.2 = weight term.2 + 1 ∧ ∃ h ∈ raised.2, 0 < h := by
  obtain ⟨orders, hm, rfl⟩ := List.mem_map.mp hr
  exact incrementOrders_weight hm

private theorem nextCorrections_weight (p : ℕ) (terms : List Term)
    (hw : ∀ term ∈ terms, weight term.2 = p ∧ ∃ h ∈ term.2, 0 < h)
    (term : Term) (ht : term ∈ nextCorrections p terms) :
    weight term.2 = p + 1 ∧ ∃ h ∈ term.2, 0 < h := by
  simp only [nextCorrections, List.mem_append, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ht | ⟨t, hm, ht⟩ | ⟨t, hm, rfl⟩
  · simpa [weight, leadingTerm, List.sum_replicate] using differentiateTerm_weight ht
  · simpa only [(hw t hm).1] using differentiateTerm_weight ht
  · obtain ⟨hw', h, hh, hpos⟩ := hw t hm
    refine ⟨?_, h, List.mem_cons_of_mem _ hh, hpos⟩
    change 1 + weight t.2 = p + 1
    rw [hw', Nat.add_comm]

private theorem expansion : Expansion := by
  intro p
  induction p with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    intros
    simp
  | succ p ih =>
    obtain ⟨terms, hw, heval⟩ := ih
    refine ⟨nextCorrections p terms, nextCorrections_weight p terms hw, ?_⟩
    intro A _ _ X Z
    change (fun g => X g - Z * g)^[p + 1] 1 = (-Z) ^ (p + 1) +
      evalTerms X Z (nextCorrections p terms)
    have prev : (fun g => X g - Z * g)^[p] 1 = (-Z) ^ p + evalTerms X Z terms :=
      heval A X Z
    rw [Function.iterate_succ_apply', prev, eval_nextCorrections, map_add, pow_succ']
    ring

end SigmaModel.Bg.TwistedMoments

namespace SigmaModel.Bg

theorem TwistedMoments.proof : TwistedMoments.Stmt :=
  ⟨TwistedMoments.normalization, TwistedMoments.expansion⟩

end SigmaModel.Bg
