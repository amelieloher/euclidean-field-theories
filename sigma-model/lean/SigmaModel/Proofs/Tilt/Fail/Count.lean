module

public import SigmaModel.Statements.Tilt.Failures
public import SigmaModel.Proofs.Entropy.Windows.EventCount
public import SigmaModel.Proofs.Prob.Graph.Color

/-!
# TiltFailureCount: prescribed translates at small entropy cost (P2:L5565–5574)

The anchors are coloured greedily in the collision graph of their prescriptions.
Within one colour the prescriptions are disjoint, so the reference bound holds for
every subfamily with the exponents added, and `EntropyEventCount` applies.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

namespace TiltFailureCount

/-- The bound of `EntropyEventCount` for a family of anchors whose prescriptions
are pairwise disjoint at every level (P2:L5565–5570). -/
private theorem sum_disjoint_le {Ω I A : Type} [MeasurableSpace Ω] [Fintype I] [Fintype A]
    [DecidableEq A] {J : I → Type} [∀ l, DecidableEq (J l)]
    (P T : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure T]
    (F : ∀ l, Ω → Finset (J l)) (b : I → ℝ) (c : ℝ) (hc : 0 ≤ c) (hb : ∀ l, 0 ≤ b l)
    (hKL : klDiv T P ≠ ∞)
    (hF : ∀ l (S : Finset (J l)), MeasurableSet {z | S ⊆ F l z})
    (href : ∀ S : ∀ l, Finset (J l),
      P {z | ∀ l, S l ⊆ F l z} ≤
        ENNReal.ofReal (Real.exp (-c * ∑ l, b l * (S l).card)))
    (prescr : A → ∀ l, Finset (J l)) (N : I → ℕ) (hN : ∀ x l, (prescr x l).card = N l)
    (hdisj : ∀ x y, x ≠ y → ∀ l, Disjoint (prescr x l) (prescr y l)) :
    ∑ x, T.real {z | ∀ l, prescr x l ⊆ F l z} ≤
      (klDiv T P).toReal +
        Fintype.card A * (Real.exp 1 - 1) * Real.exp (-c * ∑ l, b l * N l) := by
  have hsum : 0 ≤ ∑ l, b l * (N l : ℝ) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hb l) (Nat.cast_nonneg _)
  have hmeas : ∀ x, MeasurableSet {z | ∀ l, prescr x l ⊆ F l z} := by
    intro x
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => hF l _
  refine EntropyEventCount.proof Ω A T P (fun x => {z | ∀ l, prescr x l ⊆ F l z})
    (Real.exp (-c * ∑ l, b l * N l)) (Real.exp_pos _).le ?_ hmeas hKL ?_
  · rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg hc hsum
  · intro K
    have hset : (⋂ x ∈ K, {z | ∀ l, prescr x l ⊆ F l z}) =
        {z | ∀ l, K.biUnion (fun x => prescr x l) ⊆ F l z} := by
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.biUnion_subset]
      exact ⟨fun h l x hx => h x hx l, fun h x hx l => h l x hx⟩
    have hcard : ∀ l, (K.biUnion fun x => prescr x l).card = K.card * N l := by
      intro l
      rw [Finset.card_biUnion fun x _ y _ hxy => hdisj x y hxy l]
      simp [hN]
    rw [hset]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((href _).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 2
    have hs : ∑ l, b l * ((K.biUnion fun x => prescr x l).card : ℝ) =
        K.card * ∑ l, b l * (N l : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hcard]
      push_cast
      ring
    rw [hs]
    ring

end TiltFailureCount

theorem TiltFailureCount.proof : TiltFailureCount.Stmt := by
  intro Ω I A _ _ _ _ J _ _ P T _ _ F b c hc hb hA hKL hF href prescr N d hN hdeg
  classical
  let G : SimpleGraph A :=
    { Adj := fun x y => x ≠ y ∧ ∃ l, (prescr x l ∩ prescr y l).Nonempty
      symm := ⟨fun x y h => ⟨h.1.symm, by
        obtain ⟨l, hl⟩ := h.2
        exact ⟨l, by rwa [Finset.inter_comm]⟩⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hdegree : ∀ x, G.degree x ≤ d := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    exact le_of_eq_of_le (by congr) (hdeg x)
  obtain ⟨col⟩ := ProbGraphColor.proof A G d hdegree
  have hclass : ∀ k : Fin (d + 1),
      ∑ x : {x // col x = k}, T.real {z | ∀ l, prescr x.1 l ⊆ F l z} ≤
        (klDiv T P).toReal + Fintype.card {x // col x = k} * (Real.exp 1 - 1) *
          Real.exp (-c * ∑ l, b l * N l) := by
    intro k
    refine TiltFailureCount.sum_disjoint_le P T F b c hc.le (fun l => (hb l).le) hKL hF href
      (fun x : {x // col x = k} => prescr x.1) N (fun x => hN x.1) ?_
    intro x y hxy l
    by_contra h
    rw [Finset.disjoint_iff_inter_eq_empty, ← ne_eq, ← Finset.nonempty_iff_ne_empty] at h
    exact col.valid (show G.Adj x.1 y.1 from ⟨fun e => hxy (Subtype.ext e), l, h⟩)
      (x.2.trans y.2.symm)
  have hcards : ∑ k : Fin (d + 1), (Fintype.card {x // col x = k} : ℝ) = Fintype.card A := by
    have h := Fintype.sum_fiberwise (fun x => col x) (fun _ : A => (1 : ℝ))
    simpa using h
  have htotal : ∑ x, T.real {z | ∀ l, prescr x l ⊆ F l z} ≤
      (1 + (d : ℝ)) * (klDiv T P).toReal + Fintype.card A * (Real.exp 1 - 1) *
        Real.exp (-c * ∑ l, b l * N l) := by
    rw [← Fintype.sum_fiberwise (fun x => col x)]
    refine (Finset.sum_le_sum fun k _ => hclass k).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hcards]
    simp [add_comm]
  have hA' : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  rw [div_le_iff₀ hA']
  refine htotal.trans_eq ?_
  field_simp
  ring

end SigmaModel
