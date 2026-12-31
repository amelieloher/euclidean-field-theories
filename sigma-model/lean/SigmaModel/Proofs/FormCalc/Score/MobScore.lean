module

public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence
public import SigmaModel.Proofs.FormCalc.Score.ComplexScore
public import SigmaModel.Proofs.FormCalc.Score.ComplexPair
public import SigmaModel.Proofs.FormCalc.Score.RealScore
public import SigmaModel.Proofs.FormCalc.Score.ScoreBound

/-!
# The score of a rotation in a conditional box

Proof of `FormCalc.MobScore` at L5416–L5425, using form (S) at L5742–L5768
at the constant speed `h / √β`.
-/

public section

open MeasureTheory

namespace SigmaModel

open FormCalc Bg

namespace FormCalc.MobScoreAux

private theorem exterior_zero_interior {n t w : ℕ} (Q : Finset (Site t w))
    (η : Config (Site t w) n) (x : Q) (hx : (x : Site t w) ∉ screenInnerBoundary Q) :
    exteriorField Q η x = 0 := by
  classical
  have hmem : ∀ i : Fin 2, (x : Site t w) + step t w i ∈ Q ∧
      (x : Site t w) - step t w i ∈ Q := by
    intro i
    constructor
    · by_contra h
      exact hx ⟨x.property, i, Or.inl h⟩
    · by_contra h
      exact hx ⟨x.property, i, Or.inr h⟩
  simp only [exteriorField, (hmem _).1, (hmem _).2, ite_true, add_zero, Finset.sum_const_zero]

private theorem conditional_score_data {n t w : ℕ} {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (Q : Finset (Site t w)) (η : Config (Site t w) n) (k : ℝ) (f : Q → ℝ)
    (hf : ∀ x : Q, (x : Site t w) ∈ screenInnerBoundary Q → f x = 0) :
    IsScoreData β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η)
      (fun _ => k) ∅ f (fun _ => h) := by
  classical
  refine ⟨hβ, ?_, ?_, contDiff_const, ?_, ?_, ?_, ?_, fun _ => hh⟩
  · intro x y
    simp only [bondCount, add_comm]
  · intro x y
    unfold bondCount
    positivity
  · intros
    rfl
  · intros
    rfl
  · intro x hx
    apply hf
    by_contra hx'
    exact hx (exterior_zero_interior Q η x hx')
  · simp

private theorem box_divergence {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    (β k : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (f : Q → 𝕜) :
    let c := bondCount (Subtype.val : Q → Site t w)
    let ν := scoreLaw β c (exteriorField Q η) (fun _ => k)
    let S := fun q => rotScore β c (exteriorField Q η) f A (ambient q)
    IsClass (funCls ν S) (fun q => funArr (S q)) ∧
      GraphAdjoint (extGraph 𝕜 ν (fun _ => 1) 0) (cls ν (rotArr f fun _ => A)) (funCls ν S) := by
  intro c ν S
  have hc : ∀ x y, c x y = c y x := fun x y => by simp only [c, bondCount, add_comm]
  have hd := RotationDivergence.proof 𝕜 Q n β c (exteriorField Q η) (fun _ => k)
    ∅ f (fun _ => 1) A hc contDiff_const (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (by simp) (fun _ => one_ne_zero) hA
  simpa only [RCLike.ofReal_one, div_one] using hd.2

private theorem score_pair_norm (hC : FormComplexify.Stmt) {n t w : ℕ}
    (β k : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (f : Q → ℂ)
    (v : Q → ℝ) [IsFiniteMeasure
      (scoreLaw β (bondCount (Subtype.val : Q → Site t w)) (exteriorField Q η) (fun _ => k))] :
    let c := bondCount (Subtype.val : Q → Site t w)
    let ν := scoreLaw β c (exteriorField Q η) (fun _ => k)
    let S := funCls ν fun q => rotScore β c (exteriorField Q η) f A (ambient q)
    let R := funCls ν fun q => rotScore β c (exteriorField Q η) (fun x => (f x).re) A (ambient q)
    let I := funCls ν fun q => rotScore β c (exteriorField Q η) (fun x => (f x).im) A (ambient q)
    ‖minPair (extGraph ℂ ν v 0) S‖ ^ 2 =
      ‖minPair (extGraph ℝ ν v 0) R‖ ^ 2 + ‖minPair (extGraph ℝ ν v 0) I‖ ^ 2 := by
  intro c ν S R I
  have hS := (box_divergence β k Q η A hA f).1
  have hR := (box_divergence β k Q η A hA (fun x => (f x).re)).1
  have hI := (box_divergence β k Q η A hA (fun x => (f x).im)).1
  refine minPair_complex_sq hC v S R I ?_
  filter_upwards [hS, hR, hI] with q hq hqr hqi
  intro J
  rw [show S.val q = _ from hq, show R.val q = _ from hqr, show I.val q = _ from hqi]
  simp only [arr, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one,
    RCLike.ofReal_one, one_mul, WithLp.ofLp_toLp, funArr]
  rw [← rotScore_re, ← rotScore_im]
  simpa only [mul_comm Complex.I] using (Complex.re_add_im
    (rotScore β c (exteriorField Q η) f A (ambient q))).symm

private theorem mobScore (hS : ScoreBound.Stmt) (hC : FormComplexify.Stmt) : MobScore.Stmt := by
  intro n t w hn β h hβ hh Q η A hA f hf
  classical
  let c := bondCount (Subtype.val : Q → Site t w)
  let g := exteriorField Q η
  obtain ⟨k, hk⟩ := (LawInstances.proof n t w (by omega) β).1 Q η
  have hν : condLaw β Q η = scoreLaw β c g (fun _ => k) := by
    simpa [c, g, scoreLaw, withDensity_one] using hk (fun _ => 0) continuous_const
  let ν := scoreLaw β c g (fun _ => k)
  have : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (scoreLaw β c g (fun _ => k))
    rw [← hν]
    exact isProbabilityMeasure_condLaw (by omega) β Q η
  let v : Q → ℝ := fun _ => h / √β
  let F := fun q : Config Q n => rotScore β c g f A (ambient q)
  let energy (μ : Measure (Config Q n)) :=
    labelCost v (cls μ (rotArr (𝕜 := ℝ) (fun _ : Q => 1) fun _ => A))
  let result (μ : Measure (Config Q n)) : Prop :=
    GraphAdjoint (extGraph ℂ μ (fun _ => 1) 0) (cls μ (rotArr f fun _ => A)) (funCls μ F) ∧
    ‖minPair (extGraph ℂ μ v 0) (funCls μ F)‖ ^ 2 ≤
      β * ((∑ x, ∑ y, c x y * ‖f x - f y‖ ^ 2 *
        ((energy μ x + energy μ y) / 2)) / 2)
  change result (condLaw β Q η)
  rw [hν]
  refine ⟨(box_divergence β k Q η A hA f).2, ?_⟩
  let e := energy ν
  change ‖minPair (extGraph ℂ ν v 0) (funCls ν F)‖ ^ 2 ≤
    β * ((∑ x, ∑ y, c x y * ‖f x - f y‖ ^ 2 * ((e x + e y) / 2)) / 2)
  have hr := real_score_bound hS hn hh
    (conditional_score_data hβ hh Q η k (fun x => (f x).re)
      (fun x hx => by simp [hf x hx])) A hA
  have hi := real_score_bound hS hn hh
    (conditional_score_data hβ hh Q η k (fun x => (f x).im)
      (fun x hx => by simp [hf x hx])) A hA
  have he := score_pair_norm hC β k Q η A hA f v
  change ‖minPair (extGraph ℂ ν v 0) (funCls ν F)‖ ^ 2 = _ at he
  rw [he]
  refine (add_le_add hr hi).trans (le_of_eq ?_)
  change β * ((∑ x, ∑ y, c x y * ((f x).re - (f y).re) ^ 2 * ((e x + e y) / 2)) / 2) +
    β * ((∑ x, ∑ y, c x y * ((f x).im - (f y).im) ^ 2 * ((e x + e y) / 2)) / 2) = _
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

end FormCalc.MobScoreAux

theorem FormCalc.MobScore.proof_of (hComplex : Bg.FormComplexify.Stmt) : FormCalc.MobScore.Stmt :=
  FormCalc.MobScoreAux.mobScore FormCalc.ScoreBound.proof hComplex

end SigmaModel
