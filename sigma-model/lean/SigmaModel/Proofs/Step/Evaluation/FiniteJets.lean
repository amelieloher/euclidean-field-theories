module

public import SigmaModel.Proofs.Step.Evaluation.DegreeBounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! StepEvaluation, common jet majorants for a finite set of active monomials (L2036–L2060). -/

public section

namespace SigmaModel.StepEvaluation

open Classical

private theorem monomial_finite {α : Type} (S : Finset α) (d : ℕ) :
    {m : α →₀ ℕ | m.support ⊆ S ∧ ∀ a, m a ≤ d}.Finite := by
  classical
  let T := {m : α →₀ ℕ | m.support ⊆ S ∧ ∀ a, m a ≤ d}
  let f (m : T) (a : S) : Fin (d + 1) :=
    ⟨m.val a, Nat.lt_succ_of_le (m.property.2 a)⟩
  have hf : Function.Injective f := by
    intro m m' he
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ S
    · exact congrArg Fin.val (congrFun he ⟨a, ha⟩)
    · have hm : a ∉ m.val.support := fun h => ha (m.property.1 h)
      have hm' : a ∉ m'.val.support := fun h => ha (m'.property.1 h)
      rw [Finsupp.notMem_support_iff.mp hm, Finsupp.notMem_support_iff.mp hm']
  let : Finite T := Finite.of_injective f hf
  exact Set.toFinite T

private theorem exponent_le_degree {α : Type} (m : α →₀ ℕ) (a : α) :
    m a ≤ m.sum (fun _ k => k) := by
  classical
  by_cases ha : a ∈ m.support
  · exact Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) ha
  · rw [Finsupp.notMem_support_iff.mp ha]
    exact Nat.zero_le _

private theorem zero_summand {X X' : Type} {n d : ℕ}
    {F : Gram X X'} (hF : LetterDegree d F) (S : Finset (Sym2 (Leg X X')))
    (φ : Leg X X' → Amb n) (hφ : ∀ s ∉ S, letterEval φ s = 0)
    (m : Sym2 (Leg X X') →₀ ℕ)
    (hm : ¬(m.support ⊆ S ∧ ∀ a, m a ≤ d)) : F.evalSummand φ m = 0 := by
  by_cases hc : MvPowerSeries.coeff m F = 0
  · simp [Gram.evalSummand, hc]
  have hd : m.sum (fun _ k => k) ≤ d := le_of_not_gt fun h => hc (hF m h)
  have hexp (a : Sym2 (Leg X X')) := (exponent_le_degree m a).trans hd
  have hsupport : ¬ m.support ⊆ S := fun h => hm ⟨h, hexp⟩
  obtain ⟨s, hs, hs'⟩ := Finset.not_subset.mp hsupport
  have hz : m.prod (fun a k => letterEval φ a ^ k) = 0 := by
    unfold Finsupp.prod
    apply Finset.prod_eq_zero hs
    change letterEval φ s ^ m s = 0
    rw [hφ s hs', zero_pow (Finsupp.mem_support_iff.mp hs)]
  simp [Gram.evalSummand, hz]

private theorem letter_smooth {X X' E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (φ : E → Leg X X' → Amb n)
    (hφ : ∀ a, ContDiff ℝ r (fun z => φ z a)) (s : Sym2 (Leg X X')) :
    ContDiff ℝ r (fun z => letterEval (φ z) s) := by
  induction s using Sym2.inductionOn with
  | _ a b => exact (hφ a).inner ℝ (hφ b)

private theorem summand_smooth {X X' E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (F : Gram X X') (φ : E → Leg X X' → Amb n)
    (hφ : ∀ a, ContDiff ℝ r (fun z => φ z a)) (m : Sym2 (Leg X X') →₀ ℕ) :
    ContDiff ℝ r (fun z => F.evalSummand (φ z) m) := by
  unfold Gram.evalSummand Finsupp.prod
  apply contDiff_const.mul
  apply contDiff_prod
  intro s hs
  exact (letter_smooth φ hφ s).pow _

private theorem smooth_ball_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} (f : E → ℝ) (hf : ContDiff ℝ r f) :
    ∃ C : ℝ, ∀ k ≤ r, ∀ z : E, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ k f z‖ ≤ C := by
  have hb (k : Fin (r + 1)) : ∃ C : ℝ, ∀ z : E, ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ (k : ℕ) f z‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := (k : ℕ))
        (by exact_mod_cast Nat.le_of_lt_succ k.isLt)).continuousOn
    exact ⟨C, fun z hz => hC z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)⟩
  choose C hC using hb
  obtain ⟨M, hM⟩ := Finite.exists_le C
  exact ⟨M, fun k hk z hz => (hC ⟨k, by omega⟩ z hz).trans (hM _)⟩

/-- Degree and finitely many nonzero letters suffice for the literal evaluation witness. -/
theorem hasEvalJets_of_finite_letters {X X' G : Type} [AddCommGroup G]
    {n r d : ℕ} {F : Gram X X'} (hF : LetterDegree d F)
    (φ : Config G n → Leg X X' → Amb n) (V : Config G n)
    (S : Finset (Sym2 (Leg X X')))
    (hzero : ∀ s ∉ S, ∀ V', letterEval (φ V') s = 0)
    (hsmooth : ∀ (j : ℕ) (A : Fin j → G → Skew n) a,
      ContDiff ℝ r (fun z : Fin j → ℝ => φ (rotateSpins A z V) a)) :
    F.HasEvalJets φ r V := by
  classical
  let T := (monomial_finite S d).toFinset
  have hz (m : Sym2 (Leg X X') →₀ ℕ) (hm : m ∉ T) (V' : Config G n) :
      F.evalSummand (φ V') m = 0 := by
    apply zero_summand hF S (φ V') (fun s hs => hzero s hs V')
    simpa [T] using hm
  refine ⟨summable_of_ne_finset_zero (s := T) (fun m hm => by simp [hz m hm V]), ?_⟩
  intro j A
  let f (m : Sym2 (Leg X X') →₀ ℕ) (z : Fin j → ℝ) :=
    F.evalSummand (φ (rotateSpins A z V)) m
  have hf (m : Sym2 (Leg X X') →₀ ℕ) : ContDiff ℝ r (f m) :=
    summand_smooth F _ (hsmooth j A) m
  have hb := fun m => smooth_ball_bound (f m) (hf m)
  choose C hC using hb
  let N (m : Sym2 (Leg X X') →₀ ℕ) := if m ∈ T then C m else 0
  refine ⟨1, one_pos, N, summable_of_ne_finset_zero (s := T) (fun m hm => by simp [N, hm]), ?_⟩
  intro m z hz'
  refine ⟨(hf m).contDiffAt, fun k hk => ?_⟩
  by_cases hm : m ∈ T
  · simpa [N, hm] using hC m k hk z hz'.le
  · have he : f m = fun _ => 0 := funext fun t => hz m hm (rotateSpins A t V)
    change ‖iteratedFDeriv ℝ k (f m) z‖ ≤ N m
    rw [he]
    simp [N, hm]

end SigmaModel.StepEvaluation
